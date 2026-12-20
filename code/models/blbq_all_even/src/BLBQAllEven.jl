"""
    BLBQAllEven

All-even-length (L₀ = 2) certified spectral gaps for the Haldane phase of the spin-1
bilinear–biquadratic ring,

    H_L = ∑_{j=1}^L [cos(θ) S_j·S_{j+1} + sin(θ) (S_j·S_{j+1})²],

at θ = 0 (spin-1 Heisenberg chain, Δ_L ≥ 0.150148), θ = -1/20 (Δ_L ≥ 0.103210), and
θ = -1/10 (Δ_L ≥ 0.049541).

Each certificate reuses the verified lifted-seed asymptotic bound of `code/models/blbq_lifted_seed`
for every even L ≥ n₀ (n₀ = 56 at θ = 0; n₀ = 84 at θ = -1/20, -1/10) and bridges every shorter
even ring L ∈ {2, 4, …, n₀ - 2} via:

1. complete verified spectra (`TwistedRings.full_levels`) for L ∈ {2, 4, 6, 8};
2. direct trace-and-trial bounds for every even L ∈ {10, 12, …, n₀ - 2}, combining:
   - exact rational upper bounds Z_L⁺ ≥ Tr exp(-β₀ (H_L + κ L)) (from the verified trace table
     for L ∈ {10, 12, 14}, and via exact rational fractional capped-mass lifting from q = 14 for
     L ≥ 16, matching `CertifiedGaps.sum_rpow_le_of_sum_le` / `sum_rpow_le_capped`), and
   - rigorous Frobenius-ball MPS trial ground-energy upper bounds E_trial(L) ≥ E₀(L) from the
     stored χ = 40 MPS tensor (`TrialEnergy`),
   - yielding Δ_L ≥ -log(exp(β₀ (E_trial(L) + κ L)) Z_L⁺ - 1) / β₀ in outward-rounded interval
     arithmetic (formalized in `Leaderboard.FiniteBridge.gapGT_of_shifted_trace_and_trial`).
"""
module BLBQAllEven

using IntervalArithmetic, LinearAlgebra
using CertifiedGaps: certified_gap_bound
using CertifiedGaps.ExactArithmetic: RationalBig, parse_rational
using CertifiedGaps.Recurrence: rational_gap_chain, to_interval
using CertifiedGaps.Results
using CertifiedGaps.VerifiedSpectra: _gamma, _fnorm, TINY

const MODEL_DIR = dirname(@__DIR__)
const RESULTS_DIR = joinpath(MODEL_DIR, "results")
const LIFTED_DIR = joinpath(dirname(MODEL_DIR), "blbq_lifted_seed")
const LIFTED_RESULTS = joinpath(LIFTED_DIR, "results")

include(joinpath(LIFTED_DIR, "src", "BLBQLiftedSeed.jl"))
using .BLBQLiftedSeed
using .BLBQLiftedSeed: POINTS, read_trial, decode_bounds, decode_seed, sector_table,
    n₀, β, verify_rp
using .BLBQLiftedSeed.TwistedRings: Couplings, full_levels
using .BLBQLiftedSeed.TraceTable: Q, MULTIPLICITY, round_up_to, round_down_to
using .BLBQLiftedSeed.TrialEnergy: Ball, kron_sum, trace_product, energy_upper
using .BLBQLiftedSeed.LiftedSeed: check_seed, root_above

export POINT_IDS, MODEL_DIR, RESULTS_DIR, certificate_path,
    PreparedTrial, prepare_trial, energy_upper_fast,
    short_ring_gap, lifted_trace_upper, verify_lifted_trace_upper, direct_gap_lower,
    certify_point, check_point

const POINT_IDS = ("theta_0", "theta_m1_20", "theta_m1_10")
const SHORT_RINGS = (2, 4, 6, 8)
const LIFT_Q = 14
const GRID = 12

certificate_path(id; dir = RESULTS_DIR) = joinpath(dir, "certificate_$(id).json")
lifted_cert_path(id) = BLBQLiftedSeed.certificate_path(id; dir = LIFTED_RESULTS)
lifted_trial_path(id) = BLBQLiftedSeed.trial_path(id; dir = LIFTED_RESULTS)

# ------------------------------------------------------------------ fast precomputed MPS trial
"""
    PreparedTrial

Precomputed transfer-matrix ball `E`, bond-energy ball `Eh`, binary powers `E^{2^k}`, and
couplings `c` for fast exact-ball evaluation of `TrialEnergy.energy_upper` across many ring
lengths `L` using the identical multiplication order as `TrialEnergy.power`.
"""
struct PreparedTrial
    E::Ball
    Eh::Ball
    pows::Vector{Ball}
    c::Couplings
end

function prepare_trial(A::Array{Float64,3}, c::Couplings; max_exp::Int = 64)
    χ = size(A, 1)
    site = [A[:, s, :] for s in 1:3]
    E = kron_sum(site, site)
    pairs = [site[s] * site[t] for s in 1:3 for t in 1:3]
    a = sum(x -> _fnorm(x)^2, site)
    δ = _gamma(χ + 2) * a + 9χ^3 * TINY
    weighted = [sum(c.h[i, j] * pairs[j] for j in 1:9) for i in 1:9]
    K = kron_sum(pairs, weighted)
    P = a + δ
    extra = c.absnorm * (2P * δ + δ^2) + _gamma(11) * c.absnorm * P^2 + 81χ^4 * TINY
    Eh = Ball(K.center, K.radius + extra)
    pows = Ball[E]
    while (1 << length(pows)) <= max_exp
        push!(pows, pows[end] * pows[end])
    end
    return PreparedTrial(E, Eh, pows, c)
end

function power_fast(pows::Vector{Ball}, k::Integer)
    k >= 1 || error("exponent k must be positive, got $k")
    factors = Ball[]
    idx = 1
    m = k
    while m > 0
        isodd(m) && push!(factors, pows[idx])
        m ÷= 2
        idx += 1
    end
    return reduce(*, reverse(factors))
end

"""
    energy_upper_fast(prep::PreparedTrial, L::Integer) -> RationalBig

Exact rational upper bound on `⟨ψ|H_L|ψ⟩ / ⟨ψ|ψ⟩ ≥ E₀(L)` for even `L ≥ 4`, bit-for-bit
identical to `TrialEnergy.energy_upper(A, c, L)`.
"""
function energy_upper_fast(prep::PreparedTrial, L::Integer)
    iseven(L) && L >= 4 || error("energy_upper_fast requires even L ≥ 4, got $L")
    half = power_fast(prep.pows, L ÷ 2 - 1)
    middle = half * half
    he = half * prep.E
    norm_lo, norm_hi = trace_product(he, he)
    norm_lo > 0 || error("L=$L: trial norm is not certified positive")
    _, energy_hi = trace_product(prep.Eh, middle)
    energy_hi < 0 || error("L=$L: trial energy is not certified negative")
    return L * (energy_hi / norm_hi + prep.c.bond_error)
end

# ------------------------------------------------------------------ complete verified L = 2,4,6,8
"""
    short_ring_gap(c::Couplings, L::Int) -> NamedTuple

Compute the complete verified untwisted spectrum of the periodic ring of `L` spin-1 sites, check
that total multiplicity equals `3^L` and that the ground state is unique, and return exact
rational enclosures `(E0_hi, E1_lo, gap_lo)` with `E₀(L) ≤ E0_hi < E1_lo ≤ E₁(L)`.
"""
function short_ring_gap(c::Couplings, L::Int)
    lvls = full_levels(L, c, 1)
    total_dim = sum(l -> l.multiplicity * length(l.center), lvls)
    total_dim == 3^L || error("L=$L: spectrum dimension $total_dim != 3^$L")
    entries = NamedTuple{(:lo, :hi, :mult),Tuple{Q,Q,Int}}[]
    for l in lvls
        for e in l.center
            push!(entries, (lo = Q(e) - l.radius, hi = Q(e) + l.radius, mult = l.multiplicity))
        end
    end
    idx0 = argmin([x.hi for x in entries])
    g0 = entries[idx0]
    g0.mult == 1 || error("L=$L: ground block has multiplicity $(g0.mult) != 1")
    e1_lo = minimum(entries[i].lo for i in eachindex(entries) if i != idx0)
    e1_lo > g0.hi || error("L=$L: ground and first excited enclosures overlap")
    gap_exact = e1_lo - g0.hi
    margin = Q(1, big(10)^9)
    E0_hi = round_up_to(g0.hi + margin, GRID)
    E1_lo = round_down_to(e1_lo - margin, GRID)
    E1_lo > E0_hi || error("L=$L: padded short-ring bounds overlap")
    return (;
        L,
        E0_hi,
        E1_lo,
        gap_lo = round_down_to(E1_lo - E0_hi, GRID),
    )
end

# ------------------------------------------------------------------ exact rational capped-mass lift
"""
    lifted_trace_upper(mass, cap, q::Int, L::Int) -> NamedTuple

Given verified sector moment upper bounds `mass[1..3]` at even length `q = 2p` and spectral caps
`cap[1..3]` satisfying `0 ≤ mass[s] ≤ 2 * cap[s]^q`, return exact rational upper bounds `B[1..3]`
(and remainder roots `C[1..3]`) on the sector moments at even length `L = 2m ≥ q` via fractional
capped-mass lifting (`CertifiedGaps.sum_rpow_le_of_sum_le` / `sum_rpow_le_capped`) at `r = m / p`,
together with `Z_upper = B[1] + 3 B[2] + 8 B[3]`.
"""
function lifted_trace_upper(mass, cap, q::Int, L::Int)
    iseven(q) && iseven(L) && L >= q || error("need even L=$L ≥ even q=$q")
    p, m = q ÷ 2, L ÷ 2
    B = Vector{Q}(undef, 3)
    C = Vector{Q}(undef, 3)
    for s in 1:3
        full = cap[s]^q
        0 <= mass[s] <= 2 * full || error("sector $s: mass $(mass[s]) outside [0, 2 cap^q]")
        if mass[s] <= full
            b = root_above(mass[s]^m, p)
            B[s] = b
            C[s] = Q(0)
        else
            rem = mass[s] - full
            c = root_above(rem^m, p)
            B[s] = cap[s]^L + c
            C[s] = c
        end
    end
    Z_upper = sum(MULTIPLICITY[s] * B[s] for s in 1:3)
    return (; q, B, C, Z_upper)
end

"""
    verify_lifted_trace_upper(mass, cap, q::Int, L::Int, B, C, Z_upper) -> Bool

Verify every exact rational inequality of `lifted_trace_upper` purely over `RationalBig`.
"""
function verify_lifted_trace_upper(mass, cap, q::Int, L::Int, B, C, Z_upper)
    iseven(q) && iseven(L) && L >= q || error("L=$L, q=$q: invalid parity/order")
    p, m = q ÷ 2, L ÷ 2
    for s in 1:3
        full = cap[s]^q
        0 <= mass[s] <= 2 * full || error("L=$L, sector $s: one-bar condition failed")
        if mass[s] <= full
            B[s] >= 0 && B[s]^p >= mass[s]^m ||
                error("L=$L, sector $s: rational power bound B^p >= mass^m failed")
        else
            rem = mass[s] - full
            C[s] >= 0 && C[s]^p >= rem^m ||
                error("L=$L, sector $s: rational remainder bound C^p >= (mass - full)^m failed")
            B[s] >= cap[s]^L + C[s] ||
                error("L=$L, sector $s: B < cap^L + C")
        end
    end
    Z_upper >= sum(MULTIPLICITY[s] * B[s] for s in 1:3) ||
        error("L=$L: Z_upper < sum(mult * B)")
    return true
end

# ------------------------------------------------------------------ direct trace-and-trial gap
"""
    direct_gap_lower(β₀::Q, κ::Q, L::Int, E_hi::Q, Z_hi::Q) -> NamedTuple

Outward-rounded interval bound implementing
`Leaderboard.FiniteBridge.gapGT_of_shifted_trace_and_trial`: given `E₀(L) ≤ E_hi` and
`Z_L^{shift}(β₀) ≤ Z_hi`, computes `δ_hi = sup(exp(β₀(E_hi + Lκ)) Z_hi - 1)` and
`gap_lo = inf(-log(δ_hi) / β₀) ≤ Δ_L`, failing unless `0 < δ_hi < 1`.
"""
function direct_gap_lower(β₀::Q, κ::Q, L::Int, E_hi::Q, Z_hi::Q)
    Iβ = to_interval(β₀)
    Ishift = to_interval(E_hi + L * κ)
    IZ = to_interval(Z_hi)
    Iprod = exp(Iβ * Ishift) * IZ
    δ_hi = sup(Iprod - interval(1.0))
    0.0 < δ_hi < 1.0 || error("L=$L: invalid δ_hi = $δ_hi (must lie in (0, 1))")
    Igap = -log(to_interval(Q(δ_hi))) / Iβ
    gap_lo = inf(Igap)
    gap_lo > 0.0 || error("L=$L: nonpositive gap_lo = $gap_lo")
    return (; δ_hi = round_up_to(Q(δ_hi), GRID), gap_lo)
end

# ------------------------------------------------------------------ certify & check
"Generate the all-even (L₀ = 2) certificate for one point `id ∈ POINT_IDS`."
function certify_point(id::String; dir = RESULTS_DIR)
    p = POINTS[id]
    lcert = read_result(lifted_cert_path(id), Dict{String,Any})
    verify_rp(p.angle)
    traces = decode_bounds(lcert["traces"])
    table = sector_table(traces)
    seed_d = lcert["seed"]
    εs, εt = parse_rational(seed_d["eps_s"]), parse_rational(seed_d["eps_t"])
    S = decode_seed(lcert["lifted_seed"], εs, εt)
    failed = check_seed(table, S)
    isempty(failed) || error("$id: lifted seed failed: $(join(failed, ", "))")
    L_seed = n₀(p)
    β_seed = β(p)
    ib = certified_gap_bound(εs, εt, β_seed)
    ib.bound !== nothing || error("$id: interval_bound failed")
    target_interval = Float64(lcert["interval_bound_decimal"])
    abs(ib.bound - target_interval) <= 1e-12 ||
        error("$id: interval bound mismatch: $(ib.bound) vs $target_interval")

    c = Couplings(p.angle)
    short = [short_ring_gap(c, L) for L in SHORT_RINGS]
    for s in short
        Float64(s.gap_lo) > target_interval ||
            error("$id: short ring L=$(s.L) gap $(Float64(s.gap_lo)) <= $target_interval")
    end

    A = read_trial(id; dir = LIFTED_RESULTS)
    prep = prepare_trial(A, c; max_exp = L_seed ÷ 2)
    bridge = Dict{String,Any}[]
    min_bridge_gap = Inf
    min_bridge_L = 0
    for L in 10:2:(L_seed - 2)
        E_hi = round_up_to(energy_upper_fast(prep, L) + Q(1, big(10)^9), GRID)
        if L <= LIFT_Q && haskey(traces, L)
            Z_hi = traces[L][1][2]
            dg = direct_gap_lower(p.β₀, p.κ, L, E_hi, Z_hi)
            dg.gap_lo > target_interval ||
                error("$id: bridge ring L=$L gap $(dg.gap_lo) <= $target_interval")
            if dg.gap_lo < min_bridge_gap
                min_bridge_gap = dg.gap_lo; min_bridge_L = L
            end
            push!(bridge, Dict{String,Any}(
                "L" => L,
                "trace_source" => "direct_table",
                "E_upper" => string(E_hi),
                "Z_upper" => string(Z_hi),
                "delta_upper" => string(dg.δ_hi),
                "gap_lower_decimal" => dg.gap_lo,
            ))
        else
            lt = lifted_trace_upper(S.mass, S.cap, LIFT_Q, L)
            verify_lifted_trace_upper(S.mass, S.cap, LIFT_Q, L, lt.B, lt.C, lt.Z_upper)
            dg = direct_gap_lower(p.β₀, p.κ, L, E_hi, lt.Z_upper)
            dg.gap_lo > target_interval ||
                error("$id: bridge ring L=$L gap $(dg.gap_lo) <= $target_interval")
            if dg.gap_lo < min_bridge_gap
                min_bridge_gap = dg.gap_lo; min_bridge_L = L
            end
            push!(bridge, Dict{String,Any}(
                "L" => L,
                "trace_source" => "fractional_capped_mass",
                "q" => LIFT_Q,
                "B" => string.(lt.B),
                "C" => string.(lt.C),
                "E_upper" => string(E_hi),
                "Z_upper" => string(lt.Z_upper),
                "delta_upper" => string(dg.δ_hi),
                "gap_lower_decimal" => dg.gap_lo,
            ))
        end
    end

    min_short_gap = minimum(Float64(s.gap_lo) for s in short)
    cert = Dict{String,Any}(
        "format" => "CertifiedGaps ring gap certificate v1 (all-even trace-and-trial bridge)",
        "model" => lcert["model"],
        "params" => lcert["params"],
        "rp" => lcert["rp"],
        "lengths" => Dict("L0" => 2, "parity" => "even", "boundary" => "periodic"),
        "seed" => lcert["seed"],
        "gap_lower_bound" => lcert["gap_lower_bound"],
        "interval_bound_decimal" => target_interval,
        "table_beta" => lcert["table_beta"],
        "shift" => lcert["shift"],
        "source_inputs" => Dict(
            "lifted_certificate" => "data/models/blbq_lifted_seed/certificate_$(id).json",
            "lifted_certificate_sha256" => sha256_file(lifted_cert_path(id)),
            "trial_tensor" => "data/models/blbq_lifted_seed/trial_$(id).json",
            "trial_tensor_sha256" => sha256_file(lifted_trial_path(id)),
        ),
        "short_rings" => [Dict(
            "L" => s.L,
            "E0_upper" => string(s.E0_hi),
            "E1_lower" => string(s.E1_lo),
            "gap_lower" => string(s.gap_lo),
        ) for s in short],
        "bridge_summary" => Dict(
            "short_min_gap" => min_short_gap,
            "bridge_range" => [10, L_seed - 2],
            "bridge_count" => length(bridge),
            "bridge_min_gap" => min_bridge_gap,
            "bridge_min_L" => min_bridge_L,
            "asymptotic_L0" => L_seed,
        ),
        "bridge_rings" => bridge,
        "metadata" => model_metadata(MODEL_DIR, "all-even bridge $id";
            packages = (IntervalArithmetic,), certified = true),
    )
    write_result(certificate_path(id; dir), cert)
    return cert
end

"Verify a stored all-even certificate (`--full` replays `BLBQLiftedSeed.check` and MPS balls)."
function check_point(id::String; full::Bool = false, dir = RESULTS_DIR)
    p = POINTS[id]
    cert = read_result(certificate_path(id; dir), Dict{String,Any})
    lcert = read_result(lifted_cert_path(id), Dict{String,Any})
    src = cert["source_inputs"]
    sha256_file(lifted_cert_path(id)) == src["lifted_certificate_sha256"] ||
        error("$id: lifted certificate SHA-256 mismatch")
    sha256_file(lifted_trial_path(id)) == src["trial_tensor_sha256"] ||
        error("$id: trial tensor SHA-256 mismatch")
    verify_rp(p.angle)
    if full
        BLBQLiftedSeed.check(id; full = false, dir = LIFTED_RESULTS)
    end

    # Verify asymptotic lifted seed and interval bound.
    traces = decode_bounds(lcert["traces"])
    table = sector_table(traces)
    seed_d = cert["seed"]
    εs, εt = parse_rational(seed_d["eps_s"]), parse_rational(seed_d["eps_t"])
    L_seed = n₀(p)
    Int(seed_d["n0"]) == L_seed || error("$id: seed n0 mismatch")
    parse_rational(seed_d["beta0"]) == β(p) || error("$id: seed beta0 mismatch")
    S = decode_seed(lcert["lifted_seed"], εs, εt)
    failed = check_seed(table, S)
    isempty(failed) || error("$id: lifted seed conditions failed: $(join(failed, ", "))")
    ib = certified_gap_bound(εs, εt, β(p))
    ib.bound !== nothing || error("$id: interval bound failed")
    target = Float64(cert["interval_bound_decimal"])
    ib.bound >= target - 1e-12 || error("$id: interval bound below certificate claim")

    # Verify short rings L = 2, 4, 6, 8 (recomputed on --full, checked on fast).
    c = Couplings(p.angle)
    short_seen = Int[]
    for sd in cert["short_rings"]
        L = Int(sd["L"])
        push!(short_seen, L)
        gap_lo = parse_rational(sd["gap_lower"])
        gap_lo == parse_rational(sd["E1_lower"]) - parse_rational(sd["E0_upper"]) ||
            gap_lo <= parse_rational(sd["E1_lower"]) - parse_rational(sd["E0_upper"]) ||
            error("$id: L=$L inconsistent short-ring bounds")
        Float64(gap_lo) > target || error("$id: L=$L short gap <= target")
        if full
            live = short_ring_gap(c, L)
            live.gap_lo >= gap_lo - Q(1, big(10)^8) && Float64(live.gap_lo) > target ||
                error("$id: L=$L full spectrum replay failed")
        end
    end
    sort(short_seen) == collect(SHORT_RINGS) || error("$id: missing short rings")

    # Verify every intermediate even ring L = 10, 12, ..., L_seed - 2.
    prep = full ? prepare_trial(read_trial(id; dir = LIFTED_RESULTS), c; max_exp = L_seed ÷ 2) :
        nothing
    bridge_seen = Int[]
    min_gap = Inf
    min_L = 0
    for bd in cert["bridge_rings"]
        L = Int(bd["L"])
        push!(bridge_seen, L)
        E_hi = parse_rational(bd["E_upper"])
        Z_hi = parse_rational(bd["Z_upper"])
        if bd["trace_source"] == "direct_table"
            haskey(traces, L) && Z_hi >= traces[L][1][2] ||
                error("$id: L=$L direct trace upper bound too small")
        elseif bd["trace_source"] == "fractional_capped_mass"
            q = Int(bd["q"])
            B = [parse_rational(x) for x in bd["B"]]
            C = [parse_rational(x) for x in bd["C"]]
            verify_lifted_trace_upper(S.mass, S.cap, q, L, B, C, Z_hi)
        else
            error("$id: unknown trace_source $(bd["trace_source"])")
        end
        if full
            E_live = energy_upper_fast(prep, L)
            E_live <= E_hi || error("$id: L=$L live MPS trial energy $E_live > stored $E_hi")
        end
        dg = direct_gap_lower(p.β₀, p.κ, L, E_hi, Z_hi)
        dg.gap_lo > target || error("$id: L=$L bridge gap $(dg.gap_lo) <= target $target")
        if dg.gap_lo < min_gap
            min_gap = dg.gap_lo; min_L = L
        end
    end
    sort(bridge_seen) == collect(10:2:(L_seed - 2)) || error("$id: incomplete bridge ring coverage")
    Int(cert["lengths"]["L0"]) == 2 || error("$id: L0 != 2")
    return (; id, L0 = 2, target, min_bridge_gap = min_gap, min_bridge_L = min_L,
        n_bridge = length(bridge_seen))
end

end
