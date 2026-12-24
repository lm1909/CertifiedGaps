"""
    Spin1LevelSeed

Data and evidence for the Lean theorem `Leaderboard.SpinOneLevelSeed.gap_fiftysix_of_levels`:
the seed at (n₀, β) = (56, 667/32) of the spin-1 Heisenberg record `partial_spectra` (gap above
0.1501 for even L ≥ 56) follows in Lean from

* `ShortTables`: the 27 shifted traces at β = 2, 3, 4 on the rings of 4, 6, 8 sites within 10⁻⁸
  of tabulated centers,
* `LevelCounts`: every listed eigenvalue window of the 18 twisted rings of 4, …, 14 sites holds
  at least its listed number of eigenvalues, and
* `Trial`: one eigenvalue of the ring of 112 sites below −112κ.

The seed data are those of `data/models/blbq_lifted_seed/certificate_theta_0.json`. This module
(1) turns the verified levels behind that certificate into integer windows, (2) builds the chain
of trace bounds (`chain`), (3) checks every rational condition with `Rules`, the exact mirror of
the Lean definitions, (4) writes the Lean data file, and (5) certifies the three hypotheses in
interval arithmetic. Step (5) is not a Lean proof.
"""
module Spin1LevelSeed

using IntervalArithmetic, LinearAlgebra
using CertifiedGaps
using CertifiedGaps.ExactArithmetic: parse_rational
using CertifiedGaps.Results
using SHA: sha256

const MODEL = dirname(@__DIR__)
const RESULTS = joinpath(MODEL, "results")
const REPO = normpath(joinpath(MODEL, "..", "..", ".."))
"The exact rules and the filter proposals are shared with `spin1_short_table`."
const SHORT = joinpath(MODEL, "..", "spin1_short_table", "src")
"The levels, the trial state and the seed are those of `blbq_lifted_seed` at ϑ = 0."
const LIFTED = joinpath(MODEL, "..", "blbq_lifted_seed", "src")

include(joinpath(SHORT, "Spin1ShortTable.jl"))
include(joinpath(LIFTED, "BLBQLiftedSeed.jl"))
using .Spin1ShortTable.Rules, .Spin1ShortTable.Design
const Short = Spin1ShortTable
const Lifted = BLBQLiftedSeed

# ---------------------------------------------------------------------------------- parameters
const POINT_ID = "theta_0"
const POINT = Lifted.POINTS[POINT_ID]
const KAPPA = POINT.κ
const BETA0 = POINT.β₀
"Energies are integers in units 10⁻¹³."
const SCALE = big(10)^13
const FULL_RINGS = [4, 6, 8]
const RINGS = [4, 6, 8, 10, 12, 14]
"The inverse temperature β′ of the bound U of each ring with a partial spectrum."
const TAIL_BETA = Dict(n => b for (n, b) in zip(Lifted.partial_rings(POINT), POINT.tails))
const SHORT_BETAS = [2, 3, 4]
"Hypothesis `ShortTables`: |trace − center| ≤ `SHORT_ERROR`."
const SHORT_ERROR = Q(1, 10^8)
"The error that the Lean tables accept, so that the hypothesis holds strictly."
const SHORT_ACCEPTED = Q(2, 10^8)
"Widening of every table row derived from an enclosure."
const MARGIN = Q(1, 10^9)
"Padding of a window beyond the stored enclosure: this fraction of the radius, plus `PAD_MIN`."
const PAD_REL = Q(1, 4)
const PAD_MIN = Q(5, big(10)^12)
const LEAN_DIR = joinpath(REPO, "code", "leaderboard", "Leaderboard")
const LEAN_DATA = joinpath(LEAN_DIR, "SpinOneLevelSeedData.lean")
const CERTIFICATE = joinpath(RESULTS, "certificate.json")

shift(n) = numerator(KAPPA * n * SCALE)

# -------------------------------------------------------------------------------------- levels
"""
    load_levels(; full = false) -> Dict n => (levels of g = 1, 2, 3)

Verified levels of the twisted rings: complete spectra for 4, 6, 8 sites (computed here), and
for 10, 12, 14 sites the enclosed low levels stored by `blbq_lifted_seed` (hash-pinned by its
certificate) or, with `full`, computed afresh.
"""
function load_levels(; full = false)
    out = Dict{Int,Any}()
    for n in FULL_RINGS
        out[n] = ntuple(g -> Short.ring_levels(n, g), 3)
    end
    for n in keys(TAIL_BETA)
        out[n] = ntuple(3) do g
            full ? Lifted.compute_levels(POINT.angle, n, g; progress = false) :
            Lifted.read_levels(Lifted.level_path(POINT_ID, n, g), POINT.angle, n, g)
        end
    end
    return out
end

"""
    intervals(levels) -> sorted Vector of (lo, hi, multiplicity)

All enclosed levels with exact rational endpoints, each enclosure padded by `PAD_REL` of its
radius plus `PAD_MIN`. The padding is why a replay passes: enclosures computed afresh (other
Lanczos vectors, another BLAS) differ from the stored ones, by up to 1% of the radius between
two runs on one machine.
"""
function intervals(levels)
    out = Tuple{Q,Q,Int}[]
    for l in levels, E in l.center
        r = l.radius * (1 + PAD_REL) + PAD_MIN
        push!(out, (Q(E) - r, Q(E) + r, l.multiplicity))
    end
    return sort!(out; by = first)
end

"""
    windows(levels; gap = 1000) -> Vector{Window}

Integer windows in units 1/`SCALE`: enclosures closer than `gap` units are merged, and every
window reaches one unit beyond its enclosures, so that each enclosure lies strictly inside.
"""
function windows(levels; gap = 1000)
    iv = intervals(levels)
    out = Window[]
    i = 1
    while i <= length(iv)
        lo, hi, m = iv[i]
        j = i
        while j < length(iv) && (iv[j+1][1] - hi) * SCALE < gap
            j += 1
            hi = max(hi, iv[j][2])
            m += iv[j][3]
        end
        push!(out, Window(floor(BigInt, lo * SCALE) - 1, ceil(BigInt, hi * SCALE) + 1, m))
        i = j + 1
    end
    return out
end

"""
    verified_count(levels, w::Window) -> Int

A rigorous lower bound on the number of eigenvalues in the open window (lo, hi)/`SCALE`: the
enclosed eigenvalue indices whose whole enclosure lies inside. Blocks are orthogonal invariant
subspaces, so their counts add.
"""
function verified_count(levels, w::Window)
    lo, hi = w.lo // SCALE, w.hi // SCALE
    return sum(levels; init = 0) do l
        l.multiplicity * count(E -> lo < Q(E) - l.radius && Q(E) + l.radius < hi, l.center)
    end
end

# --------------------------------------------------------------------------------------- chain
"Smallest T on a grid of six significant digits with D^p ≤ T^q."
function tail_bound(D::Q, p, q)
    D >= 0 || error("the bound U lies below the listed weight")
    D == 0 && return Q(0)
    Tf = BigFloat(D)^(BigFloat(p) / q)
    d = 6 - floor(Int, log10(Tf))
    T = round_up(Q(Tf), d)
    while D^p > T^q
        T += Q(1, big(10)^d)
    end
    return T
end
round_down(x::Q, d) = -round_up(-x, d)

"""
    enclose(wins, n, β, β′, U; lo, hi) -> FixedEnclosure

The enclosure of the ring of n sites at β from the bound U at β′. Without `lo`, `hi` the
interval is the computed one, rounded outward to 12 digits.
"""
function enclose(wins, n, β::Q, β′::Q, U::Q; lo = nothing, hi = nothing)
    r = β // β′
    bn, bd = Int(numerator(β)), Int(denominator(β))
    bn′, bd′ = Int(numerator(β′)), Int(denominator(β′))
    p, q = Int(numerator(r)), Int(denominator(r))
    draft = FixedEnclosure(wins, SCALE, shift(n), bn, bd, bn′, bd′, p, q, U, Q(0), Q(0), Q(0))
    T = tail_bound(U - listed_lo_n(draft, bn′, bd′) // WSCALE, p, q)
    lo === nothing && (lo = round_down(listed_lo_n(draft, bn, bd) // WSCALE, 12))
    hi === nothing && (hi = round_up(listed_hi_n(draft, bn, bd) // WSCALE + T, 12))
    return FixedEnclosure(wins, SCALE, shift(n), bn, bd, bn′, bd′, p, q, U, T, lo, hi)
end

"The table row of a ring bounded by enclosures (`enclosureRow` in Lean)."
row(e) = ntuple(g -> (e[g].lo - MARGIN, e[g].hi + MARGIN), 3)
"The table row of a complete ring (`shortRow` in Lean)."
short_row(c) = ntuple(g -> (c[g] - SHORT_ACCEPTED, c[g] + SHORT_ACCEPTED), 3)
table(rows) = Dict((g, n) => r[g] for (n, r) in rows for g in 1:3)

"The stored table of `blbq_lifted_seed` at β₀: (lo, hi) per ring and twist."
stored_table() = Lifted.decode_bounds(read_exact_json(Lifted.certificate_path(POINT_ID))["traces"])

"""
    chain(wins, short; stored = stored_table()) -> NamedTuple

The chain of trace bounds from the windows `wins[(g, n)]` and the centers `short[(b, n)][g]` of
the complete rings at β = b:

1. β = 2: the table of 4, 6, 8 sites bounds the ring of 10 sites (`next[10]`, `upper[10]`);
   its windows then enclose its traces at β = 3 and 4;
2. β = 3: the table of 4, …, 10 sites bounds the ring of 12 sites; its windows enclose its
   trace at β = 4;
3. β = 4: the table of 4, …, 12 sites bounds the ring of 14 sites;
4. β₀ = 29/2: every ring is enclosed from its bound at β′ (β′ = 4 for the complete rings,
   which use only their lowest windows), inside the stored table of the seed.
"""
function chain(wins, short; stored = stored_table())
    tables, next, upper = Dict{Int,Any}(), Dict{Int,Any}(), Dict{Int,Any}()
    mid = Dict{Tuple{Int,Int},Any}()            # (ring, β) => enclosures of the three twists
    rows = Dict(b => Dict{Int,Any}(n => short_row(short[(b, n)]) for n in FULL_RINGS)
                for b in SHORT_BETAS)
    for (n, b) in sort!(collect(TAIL_BETA))
        b′ = Int(b)
        lengths = collect(4:2:n-2)
        tables[n] = table(Dict(m => rows[b′][m] for m in lengths))
        next[n] = propose_next(tables[n], lengths, n)
        valid(next[n]) || error("the caps of the ring of $n sites fail")
        upper[n] = ntuple(g -> round_up(trace_hi(next[n], g), 12), 3)
        for b in SHORT_BETAS
            b > b′ || continue
            mid[(n, b)] = ntuple(g -> enclose(wins[(g, n)], n, Q(b), Q(b′), upper[n][g]), 3)
            rows[b][n] = row(mid[(n, b)])
        end
    end
    final = Dict{Int,Any}()
    for n in RINGS
        final[n] = ntuple(3) do g
            lo, hi = stored[n][g] .+ (MARGIN, -MARGIN)
            if haskey(TAIL_BETA, n)
                enclose(wins[(g, n)], n, BETA0, TAIL_BETA[n], upper[n][g]; lo, hi)
            else
                U = short[(4, n)][g] + SHORT_ERROR
                lowest(wins[(g, n)], K -> enclose(wins[(g, n)][1:K], n, BETA0, Q(4), U; lo, hi))
            end
        end
    end
    return (; short, tables, next, upper, mid, final)
end

"The enclosure with the fewest low windows that is valid."
function lowest(wins, build)
    K = 1
    while true
        C = build(K)
        (valid(C) || K == length(wins)) && return C
        K = min(length(wins), max(K + 1, round(Int, 1.25K)))
    end
end

"Centers of the shifted traces of the complete rings at β = 2, 3, 4, and their bounds."
function short_tables(levels)
    centers, bounds = Dict{Tuple{Int,Int},NTuple{3,Q}}(), Dict{Tuple{Int,Int},Any}()
    for b in SHORT_BETAS, n in FULL_RINGS
        z = Short.TraceTable.trace_bounds(Short.RingData(n, levels[n]), Q(b), KAPPA)
        bounds[(b, n)] = z
        centers[(b, n)] = ntuple(g -> round_to(BigFloat(z[g][1] + z[g][2]) / 2, 9), 3)
    end
    return centers, bounds
end

"""
    design(levels) -> NamedTuple

All rational and integer data of the Lean theorem, from verified levels.
"""
function design(levels)
    wins = Dict((g, n) => windows(levels[n][g]) for n in RINGS for g in 1:3)
    centers, _ = short_tables(levels)
    d = chain(wins, centers)
    # The complete rings keep only the windows that their enclosure at β₀ uses.
    used = Dict((g, n) => haskey(TAIL_BETA, n) ? wins[(g, n)] : d.final[n][g].windows
                for n in RINGS for g in 1:3)
    return (; d..., windows = used)
end

include("Verify.jl")
include("LeanData.jl")
include("Certificate.jl")

end
