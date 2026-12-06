"""
    FrustratedLadder

Frustrated two-leg spin-1/2 Heisenberg ladder with diagonal couplings J_× on a periodic ring
of L two-spin rungs (d = 4, N = 2L spins, leg coupling J_∥ = 1, rung coupling J_⊥ > 0,
diagonal coupling 0 < J_× ≤ 1):

    H_L = Σ_{j=1}^L [ (S_{1,j}·S_{1,j+1} + S_{2,j}·S_{2,j+1})
                      + J_× (S_{1,j}·S_{2,j+1} + S_{2,j}·S_{1,j+1})
                      + J_⊥ S_{1,j}·S_{2,j} ].

In the unrotated physical S^z basis (no frame change needed), with the real symmetric rung
involution F = (2i S^y) ⊗ (2i S^y) = −σ^y ⊗ σ^y (Fᵀ = F, F² = I, F o F = o), every bond
satisfies the exact rational reflected reflection-positivity identity:

    −h = ((1 + J_×)/2) Σ_P (P₁ + P₂) ⊗ F(P₁ + P₂)F
         + ((1 − J_×)/2) Σ_P (P₁ − P₂) ⊗ F(P₁ − P₂)F,     P ∈ {S^x, iS^y, S^z}.

Uniform U(1) S^z charge [2, 0, 0, −2], spin flip X ⊗ X, leg exchange SWAP, and trivial
lattice reflection I make every symmetry block real symmetric.
"""
module FrustratedLadder

using LinearAlgebra
using CertifiedGaps.RingModels: RingModel, rp_certificate, swap_matrix

export SX, ISY, SZ, ID2, ID4, F_RP, FLIP4, SWAP4, RUNG_DOT, SOURCES, POINTS,
    frustrated_ladder, frustrated_ladder_rp, point_path, physical_hamiltonian

const SX = Rational{BigInt}[0 1//2; 1//2 0]
const ISY = Rational{BigInt}[0 1//2; -1//2 0]
const SZ = Rational{BigInt}[1//2 0; 0 -1//2]
const ID2 = Matrix{Rational{BigInt}}(I, 2, 2)
const ID4 = Matrix{Rational{BigInt}}(I, 4, 4)

"Real symmetric rung involution F = (2i S^y) ⊗ (2i S^y) = −σ^y ⊗ σ^y."
const F_RP = kron(2 * ISY, 2 * ISY)

"Global spin-flip involution X ⊗ X reversing rung S^z."
const FLIP4 = kron(Rational{BigInt}[0 1; 1 0], Rational{BigInt}[0 1; 1 0])

"Leg-exchange involution swapping the two spins of a rung."
const SWAP4 = swap_matrix(2)

const _S1 = (kron(SX, ID2), kron(ISY, ID2), kron(SZ, ID2))
const _S2 = (kron(ID2, SX), kron(ID2, ISY), kron(ID2, SZ))

_sdot(A, B) = kron(A[1], B[1]) - kron(A[2], B[2]) + kron(A[3], B[3])

"Rung Heisenberg exchange S₁ · S₂ on a single two-spin rung."
const RUNG_DOT = kron(SX, SX) - kron(ISY, ISY) + kron(SZ, SZ)

include("points.jl")

"""
Model-local sources pinned by every certificate (`src/points.jl` is deliberately outside
`SOURCES` so adding a point does not invalidate existing certificates).
"""
const SOURCES = (dirs = (), files = ("src/FrustratedLadder.jl", "certify.jl", "check.jl"))

"""
    frustrated_ladder(Jx, Jperp) -> RingModel

Physical-basis exact rational `RingModel` of the frustrated two-leg spin-1/2 Heisenberg
ladder at diagonal coupling `Jx` and rung coupling `Jperp` (leg coupling 1, one rung per
cell), with conserved U(1) S^z charge `[2, 0, 0, -2]`, spin flip `FLIP4`, leg exchange
`SWAP4`, and trivial lattice reflection `ID4`.
"""
function frustrated_ladder(Jx, Jperp)
    Jxq, Jpq = Rational{BigInt}(Jx), Rational{BigInt}(Jperp)
    h = _sdot(_S1, _S1) + _sdot(_S2, _S2) + Jxq * (_sdot(_S1, _S2) + _sdot(_S2, _S1))
    o = Jpq * RUNG_DOT
    RingModel(4, h, o; charge = [2, 0, 0, -2], flip = FLIP4, symmetries = [SWAP4],
        reflection = ID4, name = "Frustrated spin-1/2 ladder (Jx = $Jx, Jperp = $Jperp)")
end

"""
    frustrated_ladder_rp(model, Jx) -> RPCertificate

Exact rational reflected reflection-positivity certificate of `frustrated_ladder(Jx, Jperp)`
for any rational |Jx| ≤ 1, with internal rung reflection `F_RP = (2i S^y) ⊗ (2i S^y)`.
"""
function frustrated_ladder_rp(model::RingModel, Jx)
    Jxq = Rational{BigInt}(Jx)
    -1 <= Jxq <= 1 || throw(ArgumentError("|Jx| ≤ 1 required for reflection positivity"))
    wp, wm = (1 + Jxq) // 2, (1 - Jxq) // 2
    factors = Matrix{Rational{BigInt}}[]
    weights = Rational{BigInt}[]
    if wp > 0
        append!(factors, [_S1[k] + _S2[k] for k in 1:3])
        append!(weights, [wp, wp, wp])
    end
    if wm > 0
        append!(factors, [_S1[k] - _S2[k] for k in 1:3])
        append!(weights, [wm, wm, wm])
    end
    rp_certificate(model; factors, weights, reflection = F_RP)
end

_rat_tag(q) = "$(numerator(q))_$(denominator(q))"
_tag(Jx, Jperp) = "Jx$(_rat_tag(Jx))_Jp$(_rat_tag(Jperp))"

"Certificate path results/certificate_Jx<n>_<d>_Jp<n>_<d>.json."
point_path(root, Jx, Jperp) = joinpath(root, "results", "certificate_$(_tag(Jx, Jperp)).json")

"""
    physical_hamiltonian(Jx, Jperp, L) -> Matrix{Float64}

Dense physical-basis Hamiltonian on an L-rung periodic ring (N = 2L spins, dimension 4^L),
built directly from 2-spin Pauli operators for independent small-ring spectral tests.
"""
function physical_hamiltonian(Jx, Jperp, L::Integer)
    sx = Float64[0 0.5; 0.5 0]
    sy = ComplexF64[0 -0.5im; 0.5im 0]
    sz = Float64[0.5 0; 0 -0.5]
    n = 2L
    N = 1 << n
    H = zeros(ComplexF64, N, N)
    function add_bond!(i, j, coeff)
        id(k) = Matrix{ComplexF64}(I, 1 << k, 1 << k)
        for S in (sx, sy, sz)
            ops = [k == i || k == j ? S : Matrix{ComplexF64}(I, 2, 2) for k in 1:n]
            H .+= coeff .* foldl(kron, ops)
        end
    end
    for r in 0:(L-1)
        rn = mod(r + 1, L)
        a, b = 2r + 1, 2r + 2
        an, bn = 2rn + 1, 2rn + 2
        add_bond!(a, b, Float64(Jperp))
        add_bond!(a, an, 1.0)
        add_bond!(b, bn, 1.0)
        add_bond!(a, bn, Float64(Jx))
        add_bond!(b, an, Float64(Jx))
    end
    return real(H)
end

end
