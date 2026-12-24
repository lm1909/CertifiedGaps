"""
    Spin1ShortTable

Data and evidence for the Lean reduction `Leaderboard.SpinOneShortTable.traceTable60_of_short`:
the spin-1 trace table at β = 21/2 on rings of 6, 8, 10 sites follows from

* `TraceTable3`: the nine shifted traces at β′ = 3 on rings of 4, 6, 8 sites within 10⁻⁵ of
  tabulated centers, and
* `LevelCounts`: every listed eigenvalue window of the nine rings at 6, 8, 10 sites holds at
  least its listed number of eigenvalues.

This module (1) proposes the rational data, (2) checks them with `Rules`, the exact mirror of
the Lean definitions, (3) writes the Lean data file, and (4) certifies both hypotheses from
verified spectra of the twisted rings (`TwistedRings` of `code/models/blbq_lifted_seed`, at
ϑ = 0). Step (4) is interval arithmetic in Julia; it is not a Lean proof.
"""
module Spin1ShortTable

using IntervalArithmetic, KrylovKit, LinearAlgebra, Random, SparseArrays
using CertifiedGaps
using CertifiedGaps.ExactArithmetic: parse_rational
using CertifiedGaps.Results
using CertifiedGaps.VerifiedSpectra: _gamma
using SHA: sha256

const MODEL = dirname(@__DIR__)
const RESULTS = joinpath(MODEL, "results")
const REPO = normpath(joinpath(MODEL, "..", "..", ".."))
"The twisted-ring spectra are shared with the bilinear–biquadratic model (ϑ = 0 here)."
const BORROWED = joinpath(MODEL, "..", "blbq_lifted_seed", "src")
const BORROWED_FILES = ("TwistedRings.jl", "TraceTable.jl")

include(joinpath(BORROWED, "TwistedRings.jl"))
include(joinpath(BORROWED, "TraceTable.jl"))
include("Rules.jl")
include("Design.jl")
using .TwistedRings, .Rules, .Design
using .TraceTable: RingData, trace_bounds

# ---------------------------------------------------------------------------------- parameters
"The energy shift per site of OpenAI's tables."
const KAPPA = Q(700741, 500000)
const BETA = Q(21, 2)
const BETA_SHORT = Q(3)
"β/β′ = 7/2."
const RATIO = (7, 2)
const SHORT_RINGS = [4, 6, 8]
const TABLE_RINGS = [6, 8, 10]
"Hypothesis `TraceTable3`: |trace − center| ≤ `TABLE_ERROR`."
const TABLE_ERROR = Q(1, 10^5)
"The error that the Lean table accepts, so that the hypothesis holds strictly."
const TABLE_ACCEPTED = Q(101, 10^7)
"`table60Rows` of `CertifiedGaps/Heisenberg/Seed60.lean`: rows n = 6, 8, 10 in units 10⁻⁶."
const TABLE60 = Dict(6 => (8945303, 346734, 939987), 8 => (3741281, 567167, 984108),
    10 => (2327547, 721090, 1002613))
const LEAN_DATA = joinpath(REPO, "code", "leaderboard", "Leaderboard", "SpinOneShortTableData.lean")
const CERTIFICATE = joinpath(RESULTS, "certificate.json")
"Lowest levels per momentum block with S^z = 0, 1, 2, 3 on the ring of ten sites."
const LOW_LEVELS = (8, 8, 6, 4)

center60(g, n) = Q(TABLE60[n][g], 10^6)

# ---------------------------------------------------------------------------- verified spectra
const HEISENBERG = Couplings(0 // 1)

"""
    low_levels(n, g) -> Vector{Levels}

Enclosures of `LOW_LEVELS` low eigenvalues in every momentum block with S^z ≤ 3 of the ring of
n sites with twist column g. Lanczos vectors are untrusted; `enclose_levels` bounds the
distance of distinct eigenvalue indices to the Ritz values. Blocks with S^z = −M repeat the
spectrum of S^z = M and enter through the multiplicity.
"""
function low_levels(n, g)
    t, ε = RingTable(n), TwistedRings.matrix_error(HEISENBERG, n)
    ρ = n * HEISENBERG.absnorm * (1 + _gamma(128))
    return map(block_list(n, g; Mmax = length(LOW_LEVELS) - 1)) do (M, m, mult)
        A = block(t, HEISENBERG, g, M, m)
        N = size(A, 1)
        k = min(LOW_LEVELS[M+1], N ÷ 4)
        x0 = randn(MersenneTwister(1000M + m), ComplexF64, N)
        vals, vecs, _ = eigsolve(x -> A' * x, x0, k, :SR; ishermitian = true,
            krylovdim = 4k + 40, tol = 1e-13, maxiter = 200, verbosity = 0)
        k = min(k, length(vecs))
        V, Λ = reduce(hcat, vecs[1:k]), Float64.(real.(vals[1:k]))
        Levels(Λ, TwistedRings.enclose_levels(A, V, Λ, ε, ρ), mult, M, m, false)
    end
end

"Verified levels of one ring: complete spectra up to eight sites, low levels at ten."
ring_levels(n, g) = n <= 8 ? full_levels(n, HEISENBERG, g) : low_levels(n, g)

"All listed centers with multiplicity, sorted (floating point, for the design only)."
energies(levels) = sort!(reduce(vcat, [repeat(l.center, l.multiplicity) for l in levels]))

"""
    verified_count(levels, w::Level) -> Int

A rigorous lower bound on the number of eigenvalues in the open window (c − ρ, c + ρ): the
enclosed eigenvalue indices whose whole enclosure lies inside. Blocks are orthogonal invariant
subspaces, so their counts add.
"""
function verified_count(levels, w::Level)
    return sum(levels; init = 0) do l
        l.multiplicity * count(E -> abs(Q(E) - w.c) + l.radius < w.ρ, l.center)
    end
end

# ------------------------------------------------------------------------------------- design
"Rigorous bounds on the nine shifted traces at β′ = 3 on the complete rings."
function short_traces(levels; β′ = BETA_SHORT)
    return Dict((g, n) => trace_bounds(RingData(n, levels[n]), β′, KAPPA)[g]
                for n in SHORT_RINGS for g in 1:3)
end

"The bound U on the shifted trace at β′: the table for 6, 8 sites, the shorter rings for 10."
bound_short(center, upper10, g, n) = n == 10 ? upper10[g] : center[(g, n)] + TABLE_ERROR

"""
    design(levels; β′ = BETA_SHORT, ratio = RATIO, most = 200)

Propose all rational data from verified levels `levels[n][g]`. The certificate uses the default
β′ = 3; `scripts/scan.jl` varies it (`ratio` = β/β′ as a pair of integers).
"""
function design(levels; β′ = BETA_SHORT, ratio = RATIO, most = 200)
    traces = short_traces(levels; β′)
    center = Dict(k => round_to(Float64((lo + hi) / 2), 6) for (k, (lo, hi)) in traces)
    next = propose_next(centered_table(center, TABLE_ACCEPTED), SHORT_RINGS, 10)
    upper10 = ntuple(g -> round_up(trace_hi(next, g), 9), 3)
    enclosures = Dict((g, n) => propose_enclosure(energies(levels[n][g]), BETA, β′, ratio...,
        KAPPA * n, bound_short(center, upper10, g, n), center60(g, n) - TABLE_ERROR,
        center60(g, n) + TABLE_ERROR; most) for n in TABLE_RINGS for g in 1:3)
    return (; center, next, upper10, enclosures)
end

# ------------------------------------------------------------------------------- verification
"Every rational condition that the Lean kernel checks; throws on failure."
function verify_rules(d)
    valid(d.next) || error("the caps of the ring of ten sites fail")
    for g in 1:3
        hi = trace_hi(d.next, g)
        hi !== nothing && hi <= d.upper10[g] || error("upper10 fails for twist $g")
    end
    for n in TABLE_RINGS, g in 1:3
        C = d.enclosures[(g, n)]
        C.β == BETA && C.β′ == BETA_SHORT && (C.p, C.q) == RATIO && C.shift == KAPPA * n ||
            error("enclosure ($g, $n): wrong parameters")
        C.U == bound_short(d.center, d.upper10, g, n) || error("enclosure ($g, $n): wrong U")
        C.lo == center60(g, n) - TABLE_ERROR && C.hi == center60(g, n) + TABLE_ERROR ||
            error("enclosure ($g, $n): not the interval of TraceTable60")
        valid(C) || error("enclosure ($g, $n) is not valid")
    end
    return true
end

"Hypothesis `TraceTable3` from verified complete spectra; returns the trace bounds."
function verify_short_table(d, levels)
    traces = short_traces(levels)
    for n in SHORT_RINGS, g in 1:3
        lo, hi = traces[(g, n)]
        c = d.center[(g, n)]
        c - TABLE_ERROR <= lo && hi <= c + TABLE_ERROR ||
            error("the trace ($g, $n) at β′ is not within $(TABLE_ERROR) of its center")
    end
    return traces
end

"""
Consistency of these rings with OpenAI's table: on the complete rings of 6 and 8 sites the
verified traces at β = 21/2 lie within 10⁻⁵ of `TABLE60`. (The ring of ten sites has no
complete spectrum here; its entry is what the reduction is for.)
"""
function verify_table60(levels)
    for n in (6, 8), g in 1:3
        lo, hi = trace_bounds(RingData(n, levels[n]), BETA, KAPPA)[g]
        center60(g, n) - TABLE_ERROR <= lo && hi <= center60(g, n) + TABLE_ERROR ||
            error("the trace ($g, $n) at β = 21/2 is not within 10⁻⁵ of OpenAI's center")
    end
    return true
end

"Hypothesis `LevelCounts` on the ring of n sites; returns the verified counts."
function verify_counts(d, levels, n)
    return map(1:3) do g
        map(d.enclosures[(g, n)].levels) do w
            k = verified_count(levels[g], w)
            k >= w.m || error("window $(Float64(w.c)) of ($g, $n): $k < $(w.m) eigenvalues")
            k
        end
    end
end

include("LeanData.jl")
include("Certificate.jl")

end
