"""
    BLBQLiftedSeed

Gap certificates for the spin-1 bilinear–biquadratic ring H_L = Σ_j [cos ϑ X_j + sin ϑ X_j²],
X_j = S_j·S_{j+1}, from twisted traces on rings of at most 14 sites. The steps are

1. `TwistedRings`: enclosed levels of the twisted rings (complete for n ≤ 8, the lowest ones for
   n = 10, 12, 14);
2. `TraceTable`: two-sided trace bounds that cover the missed levels by reflection positivity;
3. `TrialEnergy`: a matrix-product state on 4k sites with energy below −4kκ;
4. `LiftedSeed`: the two seed defects in exact rationals (the conditions of the Lean
   `LiftedSeed.Valid`), and the core `certified_gap_bound`.
"""
module BLBQLiftedSeed

using IntervalArithmetic, KrylovKit, LinearAlgebra
using CertifiedGaps: certified_gap_bound
using CertifiedGaps.ExactArithmetic: parse_rational
using CertifiedGaps.GapCertificates: _chain
using CertifiedGaps.Recurrence: rational_gap_chain, to_interval
using CertifiedGaps.Results
using CertifiedGaps.RingModels: RingModel, rp_certificate
using CertifiedGaps.Spins: integer_cartesian_generators

include("TwistedRings.jl")
include("TraceTable.jl")
include("TrialEnergy.jl")
include("LiftedSeed.jl")
using .TwistedRings, .TraceTable, .TrialEnergy, .LiftedSeed

const MODEL = dirname(@__DIR__)
const RESULTS = joinpath(MODEL, "results")

"Complete rings, recomputed by every check."
const FULL_RINGS = (4, 6, 8)
"Number of enclosed levels per block with S^z = 0, 1, 2, … on the larger rings."
const LEVEL_COUNTS = (10 => (24, 24, 18, 12, 8), 12 => (16, 16, 12, 6), 14 => (8, 8, 4))
const PARTIAL_RINGS = first.(LEVEL_COUNTS)

counts(n) = last(only(filter(p -> first(p) == n, LEVEL_COUNTS)))

"Compute the enclosed low levels of the ring of n sites with twist column g."
function compute_levels(ϑ, n, g; progress = true)
    c = counts(n)
    return partial_levels(n, Couplings(ϑ), g; howmany = M -> c[M+1], Mmax = length(c) - 1,
        progress)
end

level_path(id, n, g; dir = RESULTS) = joinpath(dir, "levels_$(id)_n$(n)_g$(g).json.gz")
const LEVEL_FORMAT = "enclosed low levels of one twisted ring v1"

"Store enclosed levels losslessly (shortest round-trip decimals and exact rational radii)."
function write_levels(path, ϑ, n, g, levels)
    data = Dict("format" => LEVEL_FORMAT, "angle" => string(ϑ), "n" => n, "twist" => g,
        "blocks" => [Dict("Sz" => l.M, "momentum" => l.m, "multiplicity" => l.multiplicity,
            "radius" => string(l.radius), "centers" => string.(l.center)) for l in levels])
    write_result(path, data; compact = true)
    back = read_levels(path, ϑ, n, g)
    all(a.center == b.center && a.radius == b.radius for (a, b) in zip(back, levels)) ||
        error("$path does not read back as the levels written")
    return path
end

"""
Read stored levels. The blocks must be distinct members of `block_list` with its multiplicities,
so that no eigenvalue of the ring is counted twice.
"""
function read_levels(path, ϑ, n, g)
    data = read_result(path; exact = false)
    data["format"] == LEVEL_FORMAT && parse_rational(data["angle"]) == ϑ && data["n"] == n &&
        data["twist"] == g || error("$path does not hold the levels of n = $n, g = $g")
    allowed = Dict((M, m) => mult for (M, m, mult) in block_list(n, g))
    out = Levels[]
    for b in data["blocks"]
        key = (Int(b["Sz"]), Int(b["momentum"]))
        pop!(allowed, key, 0) == b["multiplicity"] || error("$path: bad or repeated block $key")
        radius = parse_rational(b["radius"])
        radius >= 0 || error("$path: negative radius")
        push!(out, Levels(parse.(Float64, b["centers"]), radius, Int(b["multiplicity"]), key...,
            false))
    end
    return out
end

# ---------------------------------------------------------------------- reflection positivity
"""
    verify_rp(ϑ) -> NamedTuple

Exact proof that the bond is reflection positive at ϑ. In the Cartesian basis let G_α be the real
antisymmetric spin generators (S^α = −i G_α) and Q_{αβ} = −(G_α G_β + G_β G_α)/2. Over ℚ,
X = −Σ G_α ⊗ G_α and X² = ½ Σ G_α ⊗ G_α + Σ Q_{αβ} ⊗ Q_{αβ}; hence

    −h = (cos ϑ − ½ sin ϑ) Σ_α G_α ⊗ G_α − sin ϑ Σ_{αβ} Q_{αβ} ⊗ Q_{αβ},   o = 0,

with real factors and nonnegative weights. The two weights are enclosed in interval arithmetic.
The S^z-basis matrix of `integer_bond` is the same bond in the unitarily equivalent basis
|±1⟩ = ∓(x ± iy)/√2, |0⟩ = z, checked over the Gaussian integers.
"""
function verify_rp(ϑ::Rational)
    G = [Rational{BigInt}.(g) for g in integer_cartesian_generators()]
    quad = [-(G[a] * G[b] + G[b] * G[a]) / 2 for a in 1:3, b in 1:3]
    A, B = sum(kron(g, g) for g in G), sum(kron(q, q) for q in quad)
    (-A)^2 == A / 2 + B || error("the biquadratic identity fails")
    t = to_interval(Rational{BigInt}(ϑ))
    linear, quadratic = cos(t) - sin(t) / 2, -sin(t)
    (inf(linear) > 0 && (ϑ == 0 || inf(quadratic) > 0)) || error("not reflection positive")
    # Columns √2|+1⟩, |0⟩, √2|−1⟩: (V⊗V)†X(V⊗V) is the S^z-basis matrix scaled by √2 per m ≠ 0.
    V = Complex{Rational{BigInt}}[-1 0 1; -im 0 -im; 0 1 0]
    scaled = kron(V, V)' * (-A) * kron(V, V)
    weight = [(x != 1) + (y != 1) for x in 0:2 for y in 0:2]
    X = integer_bond()
    all(CartesianIndices(X)) do I
        i, j = Tuple(I)
        w = weight[i] + weight[j]
        isodd(w) ? scaled[i, j] == 0 == X[i, j] : scaled[i, j] == X[i, j] * 2^(w ÷ 2)
    end || error("the S^z and Cartesian bonds are not unitarily equivalent")
    return (; linear, quadratic)
end

# -------------------------------------------------------------------------------- the points
"""
One certified point: the angle ϑ, the energy shift κ per site, the table's inverse temperature
β₀, the inverse temperatures β′ of the tail bounds (for 10, 12, … sites; their number sets the
longest ring of the point), and the seed data
(q, r, j, l) of `LiftedSeed`: n₀ = 2qr and β = (l/j)β₀.
"""
struct Point
    angle::Rational{Int}
    κ::Q
    β₀::Q
    tails::Vector{Q}
    q::Int
    r::Int
    j::Int
    l::Int
end
n₀(p::Point) = 2 * p.q * p.r
β(p::Point) = p.β₀ * p.l // p.j
trial_length(p::Point) = 2 * n₀(p)
partial_rings(p::Point) = PARTIAL_RINGS[1:length(p.tails)]

include("points.jl")

certificate_path(id; dir = RESULTS) = joinpath(dir, "certificate_$id.json")
trial_path(id; dir = RESULTS) = joinpath(dir, "trial_$id.json")

"The rings 4, 6, 8 (recomputed) and 10, 12, … with their tail bounds, and the tail records."
function rings(p::Point, partial)
    c = Couplings(p.angle)
    data = [RingData(n, ntuple(g -> full_levels(n, c, g), 3)) for n in FULL_RINGS]
    records = map(zip(partial_rings(p), p.tails)) do (n, β′)
        ring = RingData(n, partial(n))
        tail = set_tail!(ring, data, β′, p.κ)
        push!(data, ring)
        Dict("n" => n, "beta" => string(β′), "caps" => collect(string.(tail.caps)),
            "missed_weight" => collect(string.(tail.D)))
    end
    return data, records
end

const TABLE_MARGIN = Q(1, big(10)^7)
const TABLE_DIGITS = 9
"Trace bounds at β₀ widened by `TABLE_MARGIN`, so that a replay on another platform fits inside."
function trace_table(data, p::Point; margin = TABLE_MARGIN)
    return Dict(r.n => map(trace_bounds(r, p.β₀, p.κ)) do (lo, hi)
        (round_down_to(lo - margin, TABLE_DIGITS), round_up_to(hi + margin, TABLE_DIGITS))
    end for r in data)
end
sector_table(traces) = Dict(n => sector_bounds(z) for (n, z) in traces)

function read_trial(id; dir = RESULTS)
    data = read_exact_json(trial_path(id; dir))
    data["bits"] == string(TENSOR_BITS) || error("unexpected tensor scale")
    return tensor_from_integers(parse.(BigInt, data["entries"]), parse(Int, data["chi"]))
end

"Check that the trial state proves E₀(4k) < −4kκ; returns the exact upper bound on the energy."
function verify_trial(id, p::Point; dir = RESULTS)
    L = trial_length(p)
    e = energy_upper(read_trial(id; dir), Couplings(p.angle), L)
    e < -L * p.κ || error("the trial energy does not lie below −$(L)κ")
    return e
end

encode_bounds(t) = Dict(string(n) => [[string(lo), string(hi)] for (lo, hi) in z] for (n, z) in t)
decode_bounds(d) = Dict(parse(Int, string(n)) =>
    ntuple(g -> (parse_rational(z[g][1]), parse_rational(z[g][2])), 3) for (n, z) in d)

encode_seed(S) = Dict("q" => S.q, "r" => S.r, "j" => S.j, "l" => S.l,
    "filters" => [Dict("a" => f.a, "polynomial" => string.(f.q)) for f in S.filters],
    "caps" => collect(string.(S.cap)), "masses" => collect(string.(S.mass)),
    "D" => string(S.D), "E" => string(S.E), "tau" => string(S.τ), "tau0" => string(S.τ₀),
    "t0" => string(S.t0), "steps" => string.(S.steps), "Rq" => string(S.Rq))
int(x) = parse(Int, string(x))
function decode_seed(d, εs, εt)
    three(key) = ntuple(s -> parse_rational(d[key][s]), 3)
    number(key) = parse_rational(d[key])
    filters = ntuple(3) do s
        f = d["filters"][s]
        (; a = int(f["a"]), q = Q[parse_rational(x) for x in f["polynomial"]])
    end
    return (; filters, cap = three("caps"), mass = three("masses"), q = int(d["q"]),
        r = int(d["r"]), j = int(d["j"]), l = int(d["l"]), D = number("D"), E = number("E"),
        τ = number("tau"), τ₀ = number("tau0"), t0 = number("t0"),
        steps = Q[parse_rational(x) for x in d["steps"]], Rq = number("Rq"), εs, εt)
end

"""
    certify(id; dir = RESULTS)

Write the certificate of `POINTS[id]` from the stored trial tensor and the stored levels;
levels that are not stored yet are computed first (minutes; `julia -t 2` uses two cores).
"""
function certify(id; dir = RESULTS)
    p = POINTS[id]
    rp = verify_rp(p.angle)
    energy = verify_trial(id, p; dir)
    data, tails = rings(p, n -> ntuple(3) do g
        path = level_path(id, n, g; dir)
        isfile(path) || write_levels(path, p.angle, n, g, compute_levels(p.angle, n, g))
        read_levels(path, p.angle, n, g)
    end)
    traces = trace_table(data, p)
    table = sector_table(traces)
    S = build_seed(table, propose_filters(table); p.q, p.r, p.j, p.l)
    failed = check_seed(table, S)
    isempty(failed) || error("the seed conditions fail: $(join(failed, ", "))")
    bound = certified_gap_bound(S.εs, S.εt, β(p)).bound
    bound === nothing && error("the seed is not admissible")
    chain = _chain(S.εs, S.εt, n₀(p), β(p))
    names = [basename(level_path(id, n, g)) for n in partial_rings(p) for g in 1:3]
    inputs = [names; basename(trial_path(id))]
    cert = Dict{String,Any}(
        "format" => "CertifiedGaps ring gap certificate v1 (lifted seed, partial spectra)",
        "model" => Dict("name" => "spin-1 bilinear-biquadratic ring",
            "hamiltonian" => "H_L = sum_j cos(theta) S_j.S_{j+1} + sin(theta) (S_j.S_{j+1})^2",
            "theta" => string(p.angle)),
        "params" => Dict("theta" => string(p.angle)),
        "rp" => Dict("identity" => "-h = (cos(theta) - sin(theta)/2) sum_a G_a x G_a " *
                "- sin(theta) sum_ab Q_ab x Q_ab, o = 0 (Cartesian basis)",
            "weights" => [[string(inf(w)), string(sup(w))] for w in rp]),
        "shift" => string(p.κ), "table_beta" => string(p.β₀),
        "traces" => encode_bounds(traces), "tails" => tails,
        "trial" => Dict("length" => trial_length(p),
            "energy_upper" => string(round_up_to(energy, 12))),
        "lifted_seed" => encode_seed(S),
        "seed" => Dict("n0" => n₀(p), "beta0" => string(β(p)), "eps_s" => string(S.εs),
            "eps_t" => string(S.εt)),
        "chain" => chain, "gap_lower_bound" => chain["gap_strict_lower"],
        "interval_bound_decimal" => bound,
        "lengths" => Dict("L0" => n₀(p), "parity" => "even", "boundary" => "periodic"),
        "input_sha256" => Dict(f => sha256_file(joinpath(dir, f)) for f in inputs),
        "metadata" => model_metadata(MODEL, "point $id";
            packages = (IntervalArithmetic, KrylovKit), certified = true))
    write_result(certificate_path(id; dir), cert)
    println("$id: n0 = $(n₀(p)), beta = $(β(p)), eps_s = $(Float64(S.εs)), ",
        "eps_t = $(Float64(S.εt)), gap >= $bound (chain $(chain["gap_strict_lower"]))")
    return cert
end

"""
    check(id; full = false, dir = RESULTS)

Verify the stored certificate of `POINTS[id]`. The trace table is rebuilt from the stored levels
or, with `full`, from levels computed afresh on all rings, and must lie inside the stored table;
every seed condition is then checked exactly on the stored data.
"""
function check(id; full = false, dir = RESULTS)
    p = POINTS[id]
    cert = read_exact_json(certificate_path(id; dir))
    files = verify_model_metadata(cert["metadata"], MODEL)
    for (f, digest) in cert["input_sha256"]
        sha256_file(joinpath(dir, String(f))) == digest || error("$f differs from its stored hash")
    end
    parse_rational(cert["params"]["theta"]) == p.angle && parse_rational(cert["shift"]) == p.κ &&
        parse_rational(cert["table_beta"]) == p.β₀ || error("the stored parameters differ")
    verify_rp(p.angle)
    verify_trial(id, p; dir)
    data, _ = rings(p, n -> ntuple(3) do g
        full ? compute_levels(p.angle, n, g) :
        read_levels(level_path(id, n, g; dir), p.angle, n, g)
    end)
    traces = decode_bounds(cert["traces"])
    for (n, z) in trace_table(data, p; margin = Q(0)), g in 1:3
        traces[n][g][1] <= z[g][1] <= z[g][2] <= traces[n][g][2] ||
            error("the trace of n = $n, g = $g leaves the stored interval")
    end
    seed = cert["seed"]
    S = decode_seed(cert["lifted_seed"], parse_rational(seed["eps_s"]),
        parse_rational(seed["eps_t"]))
    (S.q, S.r, S.j, S.l) == (p.q, p.r, p.j, p.l) && int(seed["n0"]) == n₀(p) &&
        parse_rational(seed["beta0"]) == β(p) || error("the stored seed differs from the point")
    failed = check_seed(sector_table(traces), S)
    isempty(failed) || error("the seed conditions fail: $(join(failed, ", "))")
    chain = rational_gap_chain(S.εs, S.εt, n₀(p), β(p);
        steps = length(cert["chain"]["finite_intervals"]))
    chain["gap_strict_lower"] == cert["gap_lower_bound"] || error("the chain bound differs")
    bound = certified_gap_bound(S.εs, S.εt, β(p)).bound
    # Interval arithmetic may round its last digits differently on another platform.
    stored = parse(Float64, string(cert["interval_bound_decimal"]))
    bound !== nothing && isapprox(bound, stored; atol = 1e-12) ||
        error("the interval bound does not reproduce")
    println("$id: ok ($files sources); even L >= $(n₀(p)), gap >= $bound",
        full ? ", spectra recomputed" : "")
    return bound
end

end
