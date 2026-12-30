"""Spin-1 Heisenberg certificate from a finite comparison of ordinary traces."""
module SpinOnePressure

using CertifiedGaps: certified_gap_bound
using CertifiedGaps.ExactArithmetic: RationalBig as Q, parse_rational
using CertifiedGaps.Recurrence: rational_gap_chain
using CertifiedGaps.Results
using CertifiedGaps.VerifiedSpectra: _gamma, _fnorm, TINY
using IntervalArithmetic, KrylovKit

const MODEL = dirname(@__DIR__)
const CERTIFICATE = joinpath(MODEL, "results", "certificate.json")
const POINT = "theta_0"
const CLAIM = Q(32, 125)
const LONG = 8192
const PAD = 8

include(joinpath(MODEL, "..", "blbq_all_even", "src", "BLBQAllEven.jl"))
using .BLBQAllEven: prepare_trial, energy_upper_fast, short_ring_gap
using .BLBQAllEven.BLBQLiftedSeed
using .BLBQLiftedSeed: Couplings, read_trial, decode_seed, decode_bounds
using .BLBQLiftedSeed.TrialEnergy: Ball, trace_product
using .BLBQLiftedSeed.TraceTable: MULTIPLICITY

include("Comparison.jl")
using .Comparison: ball, BASE, SHIFT, N, SEED, BETA, LENGTHS, TIMES, DEFECTS, START

# The source checker reconstructs the twisted table and verifies the filters in exact
# arithmetic. Use its certified data unchanged, including the margin for spectral replay.
function inputs(; full = false)
    BLBQLiftedSeed.check(POINT; full)
    d = read_exact_json(BLBQLiftedSeed.certificate_path(POINT))
    p = BLBQLiftedSeed.POINTS[POINT]
    p.angle == 0 && p.β₀ == BASE && p.q == 14 || error("unexpected source point")
    seed = d["seed"]
    s = decode_seed(d["lifted_seed"], parse_rational(seed["eps_s"]),
        parse_rational(seed["eps_t"]))
    return (; p, s, traces = decode_bounds(d["traces"]))
end

# Reuse the short MPS transfer powers on both sides of the centered insertion.
# The same long power occurs in numerator and denominator. Centering first avoids
# paying its uncertainty twice at the scale of the full energy.
function centered_trace(trial)
    trial.c.bond_error == 0 || error("expected the exact spin-1 exchange matrix")
    LONG + 2PAD + 2 == N && ispow2(LONG) && ispow2(PAD) || error("bad trial length")
    h, e = trial.Eh, trial.pows[2]
    k = Float64(SHIFT)
    abs(Q(k) - SHIFT) <= _gamma(1) * SHIFT || error("inexact shift conversion")
    c = h.center + k * e.center
    scale = _fnorm(h.center) + SHIFT * _fnorm(e.center)
    r = h.radius + SHIFT * e.radius + _gamma(4) * scale + 10length(c) * TINY
    side = trial.pows[1 + trailing_zeros(PAD)]
    v = side * (Ball(c, r) * side)
    return trace_product(v, trial.pows[1 + trailing_zeros(LONG)])
end

# Shifted trace at the original table temperature. In each sector use its cap at
# q=14 and bound the remaining mass as a single weight (METHOD.md, Section 2).
function shifted_trace(data, n)
    s = data.s
    iseven(n) && n >= 10 || error("unexpected ring length")
    n <= s.q && return ball(data.traces[n][1][2])
    z = ball(0)
    for i in eachindex(MULTIPLICITY)
        v, mass = s.cap[i]^s.q, s.mass[i]
        0 <= mass <= 2v || error("invalid capped mass")
        for a in (min(v, mass), max(0, mass - v))
            iszero(a) && continue
            z += MULTIPLICITY[i] * exp(ball(n // s.q) * log(ball(a)))
        end
    end
    return z
end

function base_row(data)
    return map(LENGTHS) do n
        factor = exp(ball(-BASE * (SHIFT - data.p.κ) * n))
        sup(factor * shifted_trace(data, n) - 1)
    end
end

# Recompute the ground-energy comparisons instead of trusting energies printed by a scan.
function verify_trials(data)
    c = Couplings(data.p.angle)
    for n in 2:2:8
        short_ring_gap(c, n).gap_lo > CLAIM || error("short spectrum fails at $n")
    end
    trial = prepare_trial(read_trial(POINT), c; max_exp = LONG)
    lo, hi = centered_trace(trial)
    hi < 0 || error("end-ring ground-energy comparison failed")
    println("centered trace at L=$N in [", Float64(lo), ", ", Float64(hi), "] (approx.)")
    for n in 10:2:START-2
        e = energy_upper_fast(trial, n)
        residual = exp(ball(BASE * (e + n * data.p.κ))) * shifted_trace(data, n) - 1
        sup(residual * exp(ball(BASE * CLAIM))) < 3 || error("short bridge fails at $n")
    end
    return true
end

function verify_grid(base, x, y)
    _, steps = Comparison.propose_steps(Float64.(base), Float64.(x), Float64.(y))
    a = Comparison.verify(base, x, y, steps)
    Comparison.verify_seed(a, CLAIM)
    for n in (SEED, 2SEED)
        i, j = only(findall(==(n), LENGTHS)), only(findall(==(BETA), TIMES))
        println("trace excess upper bound at L=$n, beta=$BETA ≈ ", Float64(a[i, j]))
    end
    return true
end

function chain_bound()
    bound = certified_gap_bound(DEFECTS..., Q(BETA)).bound
    !isnothing(bound) && Q(bound) >= CLAIM || error("interval bound fails")
    chain = rational_gap_chain(DEFECTS..., SEED, Q(BETA); steps = 2)
    q = parse_rational(chain["gap_strict_lower"])
    q > CLAIM || error("rational chain fails")
    println("interval bound $bound, rational chain > $q")
    return q
end

# A replay regenerates every claim field, including the data file list and both defect
# bounds. The two profiles are witnesses, so their values are checked by inequalities.
function fields(x, y, q)
    files = [BLBQLiftedSeed.certificate_path(POINT), BLBQLiftedSeed.trial_path(POINT)]
    append!(files, [BLBQLiftedSeed.level_path(POINT, n, g) for n in (10, 12, 14) for g in 1:3])
    return Dict{String,Any}(
        "format" => "CertifiedGaps ring gap certificate v1 (finite pressure comparison)",
        "model" => "periodic spin-1 Heisenberg chain, one site per cell",
        "params" => Dict("J" => "1"),
        "rp" => "G = i S in the Cartesian basis, -h = sum G tensor G, o = 0",
        "lengths" => Dict("L0" => "2", "parity" => "even", "boundary" => "periodic"),
        "seed" => Dict("n0" => string(SEED), "beta0" => string(BETA),
            "eps_s" => string(DEFECTS[1]), "eps_t" => string(DEFECTS[2])),
        "gap_lower_bound" => string(CLAIM),
        "interval_bound_decimal" => "0.256",
        "chain" => Dict("steps" => "2", "gap_strict_lower" => string(q)),
        "end_ring" => Dict("length" => string(N), "shift" => string(SHIFT)),
        "length_grid" => string.(LENGTHS), "beta_grid" => string.(TIMES),
        "thermal_rates" => string.(x), "spatial_rates" => string.(y),
        "input_sha256" => Dict(basename(f) => sha256_file(f) for f in files))
end

"Generate a pressure witness from the stored levels and trial tensor, checking it first."
function certify()
    data = inputs()
    verify_trials(data)
    base = base_row(data)
    x, y = Comparison.search(Float64.(base))
    verify_grid(base, x, y)
    cert = fields(x, y, chain_bound())
    cert["metadata"] = model_metadata(MODEL, "spin-1 finite pressure comparison";
        packages = (IntervalArithmetic, KrylovKit), certified = true)
    write_result(CERTIFICATE, cert)
    println("wrote $CERTIFICATE")
end

"Verify the certificate, optionally recomputing the 10-, 12- and 14-site levels."
function check(; full = false, path = CERTIFICATE)
    d = read_exact_json(path)
    verify_model_metadata(pop!(d, "metadata"), MODEL)
    x = parse_rational.(d["thermal_rates"])
    y = parse_rational.(d["spatial_rates"])
    d == fields(x, y, chain_bound()) || error("certificate fields or input hashes differ")
    data = inputs(; full)
    verify_grid(base_row(data), x, y)
    verify_trials(data)
    println("spin-1 Heisenberg: gap >= $CLAIM for all even L >= 2")
    return true
end

end
