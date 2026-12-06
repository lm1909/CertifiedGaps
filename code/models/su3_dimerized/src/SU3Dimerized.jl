"""
    SU3Dimerized

Gap certificates for the dimerized SU(3) (purely biquadratic spin-1) chain
`H_L = -Σ_{j=1}^{2L} [1 + (-1)^{j-1} δ] Q_{j,j+1}` (`Q = (S_1 · S_2)^2 - I = Σ_{a,b} E_{ab} ⊗ E_{ab}`)
on a periodic ring of `L` two-site dimer cells (`2L` spin-1 sites, `d = 9`), via the shared core
pipeline (`GapCertificates.certify_point` / `check_point`).
"""
module SU3Dimerized

using LinearAlgebra
using CertifiedGaps
using CertifiedGaps.Results
using CertifiedGaps.RingModels
using CertifiedGaps.GapCertificates: certify_point, check_point

BLAS.set_num_threads(1)
get_zero_subnormals() && error("flush-to-zero is enabled; the enclosures assume gradual underflow")

"The model directory (`code/models/su3_dimerized`); results live in `ROOT/results`."
const ROOT = normpath(joinpath(@__DIR__, ".."))

"Dimerizations δ of the floating-point scan grid."
const SCAN_DELTAS = [9//10, 4//5, 3//4, 7//10, 3//5, 11//20, 21//40, 1//2, 2//5, 3//10, 1//5]

"Certified points: ordered pairs `δ => (n0 = 2, beta0)`."
const ORDERED_POINTS = Pair{Rational{Int},NamedTuple{(:n0, :beta0),Tuple{Int,Rational{Int}}}}[
    9//10  => (n0 = 2, beta0 = 13//8),
    4//5   => (n0 = 2, beta0 = 3//2),
    3//4   => (n0 = 2, beta0 = 3//2),
    7//10  => (n0 = 2, beta0 = 3//2),
    3//5   => (n0 = 2, beta0 = 3//2),
    11//20 => (n0 = 2, beta0 = 25//16),
    21//40 => (n0 = 2, beta0 = 13//8),
]

"Dictionary view of the certified points."
const POINTS = Dict{Rational{Int},NamedTuple{(:n0, :beta0),Tuple{Int,Rational{Int}}}}(
    ORDERED_POINTS,
)

"Identity matrix on a single spin-1 site."
const ONE3 = Matrix{Rational{Int}}(I, 3, 3)

"Swap of the two sites of a dimer unit cell (`(a, b) ↦ (b, a)`)."
const SWAP = swap_matrix(3)

"Site-level flip `0 ↔ 2`, fixing `1`."
const FLIP3 = Rational{Int}[0 0 1; 0 1 0; 1 0 0]

"Cell-level global flip `(a, b) ↦ (2 - a, 2 - b)`."
const FLIP9 = kron(FLIP3, FLIP3)

"Lattice reflection `(a, b) ↦ (2 - b, 2 - a)` preserving the staggered charge `q_a - q_b`."
const REFL9 = SWAP * FLIP9

"Exact SU(3) singlet operator `Q = Σ_{a,b=0}^2 E_{ab} ⊗ E_{ab} = 3 |ψ_0⟩⟨ψ_0|` (9×9 integer)."
const Q_BOND = let M = zeros(Rational{Int}, 9, 9)
    for a in 0:2, b in 0:2
        M[3 * a + a + 1, 3 * b + b + 1] = 1
    end
    M
end

"Real antisymmetric Cartesian spin-1 generators `G_α = i S^α` (`(G_α)_{bc} = ε_{αbc}`)."
const CARTESIAN_G = (
    Rational{Int}[0 0 0; 0 0 1; 0 -1 0],
    Rational{Int}[0 0 -1; 0 0 0; 1 0 0],
    Rational{Int}[0 1 0; -1 0 0; 0 0 0],
)

"""
    verify_biquadratic_identity() -> Bool

Verify exactly over `Rational{Int}` that in the Cartesian spin-1 basis (`G_α = i S^α`),
`(S_1 · S_2)^2 - I = (Σ_α G_α ⊗ G_α)^2 - I = Q_BOND`.
"""
function verify_biquadratic_identity()
    sdot = -sum(kron(G, G) for G in CARTESIAN_G)
    return sdot * sdot - Matrix{Rational{Int}}(I, 9, 9) == Q_BOND
end

"Single-site matrix unit `E_{a,b}` (`a, b ∈ 1:3`)."
function mat_unit(a::Int, b::Int)
    E = zeros(Rational{Int}, 3, 3)
    E[a, b] = 1
    return E
end

"""
    rp_site_factors() -> (factors, weights_unit)

Nine integer single-site matrices that are each real symmetric or real antisymmetric and satisfy
`Q_BOND = Σ_α w_α C_α ⊗ C_α`:
- `E_{11}, E_{22}, E_{33}` (symmetric, weight `1`),
- `E_{ab} + E_{ba}` for `a < b` (symmetric, weight `1//2`),
- `E_{ab} - E_{ba}` for `a < b` (antisymmetric, weight `1//2`).
"""
function rp_site_factors()
    mats = Matrix{Rational{Int}}[]
    ws = Rational{Int}[]
    for a in 1:3
        push!(mats, mat_unit(a, a))
        push!(ws, 1//1)
    end
    for a in 1:3, b in (a + 1):3
        push!(mats, mat_unit(a, b) + mat_unit(b, a))
        push!(ws, 1//2)
        push!(mats, mat_unit(a, b) - mat_unit(b, a))
        push!(ws, 1//2)
    end
    return mats, ws
end

"""
    su3_dimerized(δ::Rational{Int}) -> RingModel

The dimerized SU(3) / purely biquadratic spin-1 ring of `L` two-site cells (`d = 9`):
strong intra-cell bond `o = -(1 + δ) Q`, weak inter-cell bond `h = -(1 - δ) (I_3 ⊗ Q ⊗ I_3)`.
Carries the exact staggered Cartan charge `q(a, b) = c_a - c_b` (`c = (1, 0, -1)`), global flip
`FLIP9`, and lattice reflection `REFL9 = SWAP * FLIP9` (making every momentum block real symmetric).
"""
function su3_dimerized(δ::Rational{Int})
    0 < δ < 1 || error("dimerization δ must satisfy 0 < δ < 1, got $δ")
    c = (1, 0, -1)
    charge = [c[a] - c[b] for a in 1:3 for b in 1:3]
    h = -(1 - δ) * kron(ONE3, kron(Q_BOND, ONE3))
    o = -(1 + δ) * Q_BOND
    return RingModel(9, h, o;
        charge = charge,
        flip = FLIP9,
        reflection = REFL9,
        name = "dimerized SU(3) chain, delta = $(str(δ)), two-site cells, Cartesian basis")
end

"""
    rp(model::RingModel, δ::Rational{Int}) -> Dict

Exact reflected RP certificate `-h = Σ_α w_α C_α ⊗ (SWAP · C_α · SWAP)` with
`C_α = I_3 ⊗ M_α` (`M_α` symmetric or antisymmetric from `rp_site_factors`) and cell swap `SWAP`.
"""
function rp(model::RingModel, δ::Rational{Int})
    mats, ws = rp_site_factors()
    factors = [kron(ONE3, M) for M in mats]
    weights = [(1 - δ) * w for w in ws]
    return rp_certificate(model; factors = factors, weights = weights, reflection = SWAP)
end

"Format an exact rational as `\"num//den\"`."
str(x::Rational) = string(numerator(x), "//", denominator(x))

"Path of the core-format certificate for `δ = p//q`."
function certificate_path(δ::Rational{Int})
    return joinpath(ROOT, "results", "certificate_d$(numerator(δ))_$(denominator(δ)).json")
end

"All stored certificate paths under `results/`."
function result_paths()
    dir = joinpath(ROOT, "results")
    isdir(dir) || return String[]
    return sort(filter(p -> occursin(r"^certificate_d\d+_\d+\.json$", basename(p)),
        readdir(dir; join = true)))
end

"Parse `δ` from a certificate filename `certificate_d<num>_<den>.json`."
function parse_delta_filename(path::AbstractString)
    m = match(r"^certificate_d(\d+)_(\d+)\.json$", basename(path))
    m === nothing && error("$(basename(path)): not a su3_dimerized certificate file name")
    return parse(Int, m[1]) // parse(Int, m[2])
end

"Shared `(model, kwargs)` for `certify_point` and `check_point` at `δ`."
function point(δ::Rational{Int})
    (; n0, beta0) = POINTS[δ]
    model = su3_dimerized(δ)
    return model, (; n0, β0 = beta0, params = Dict("delta" => δ), model_dir = ROOT,
        rp = rp(model, δ))
end

"""
    certify(δ::Rational{Int}; progress = false) -> Dict

Generate and write the core-format certificate for `δ` via `GapCertificates.certify_point`.
"""
function certify(δ::Rational{Int}; progress::Bool = false)
    verify_biquadratic_identity() || error("biquadratic spin-1 identity failed")
    model, kw = point(δ)
    record = Dict{String,Any}(
        "frame" => "Cartesian spin-1 basis (no rotation); Q = (S_1 . S_2)^2 - I",
    )
    return certify_point(certificate_path(δ), model; kw..., record, progress)
end

"""
    check(path::AbstractString; full = false) -> Dict

Verify a stored certificate via `GapCertificates.check_point`.
"""
function check(path::AbstractString; full::Bool = false)
    verify_biquadratic_identity() || error("biquadratic spin-1 identity failed")
    δ = parse_delta_filename(path)
    haskey(POINTS, δ) || error("$(basename(path)): δ = $δ is not a certified point")
    model, kw = point(δ)
    return check_point(path, model; kw..., spectra = full)
end

end
