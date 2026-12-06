"""
    SpinOneLadder

Two-leg spin-1 antiferromagnetic Heisenberg ladder on a periodic ring of L two-spin rungs
(c = 2 spin-1 sites per cell, d = 9, N = 2L spins, leg coupling J_∥ = 1, rung coupling J_⊥):

    H_L = Σ_{j=1}^L (S_{1,j}·S_{1,j+1} + S_{2,j}·S_{2,j+1})
          + J_⊥ Σ_{j=1}^L S_{1,j}·S_{2,j},      S_{a,j}² = 2 I.

Uses the S^z rung basis (|m₁, m₂⟩, m_a ∈ {+1, 0, −1}) with the integer spin-1 matrices
x = √2 S^x, a = √2 i S^y, z = S^z (`CertifiedGaps.Spins.integer_spin_one`). With the real
symmetric rung involution R = R₁ ⊗ R₁ (R₁ = antidiag(1, −1, 1)), every bond has the exact
rational reflected reflection-positivity factorization:

    −h = Σ_{a=1}^2 (z_a ⊗ R z_a R + (1/2) x_a ⊗ R x_a R + (1/2) a_a ⊗ R a_a R),

and the on-site rung term o = J_⊥ (z⊗z + (1/2) x⊗x − (1/2) a⊗a) is real symmetric and commutes
with R. Uniform U(1) S^z charge, global spin flip, leg exchange, and trivial lattice reflection
split every ring into real symmetric blocks. `verify_cartesian_frame` verifies the exact
Gaussian-integer equivalence to the Cartesian basis of `Leaderboard.Models.SpinOneLadder`.
"""
module SpinOneLadder

using LinearAlgebra
using CertifiedGaps.Spins: integer_spin_one, integer_cartesian_generators
using CertifiedGaps.RingModels: RingModel, rp_certificate, swap_matrix

export X1, A1, Z1, I3, I9, R1, R9, FLIP9, SWAP9, RUNG_DOT, CHARGE9, spin1_ladder,
    spin1_ladder_rp, verify_cartesian_frame, cartesian_hamiltonian

const X1, A1, Z1 = integer_spin_one()
const I3 = Matrix{Rational{BigInt}}(I, 3, 3)
const I9 = Matrix{Rational{BigInt}}(I, 9, 9)

"Single-site reflection involution R₁ = antidiag(1, −1, 1) in the S^z basis."
const R1 = Rational{BigInt}[0 0 1; 0 -1 0; 1 0 0]

"Two-site rung reflection involution R = R₁ ⊗ R₁."
const R9 = kron(R1, R1)

"Single-site spin-flip involution antidiag(1, 1, 1)."
const _F1 = Rational{BigInt}[0 0 1; 0 1 0; 1 0 0]

"Rung spin-flip involution reversing total S^z."
const FLIP9 = kron(_F1, _F1)

"Leg-exchange involution swapping the two spin-1 sites of a rung."
const SWAP9 = swap_matrix(3)

const _L1 = (kron(X1, I3), kron(A1, I3), kron(Z1, I3))
const _L2 = (kron(I3, X1), kron(I3, A1), kron(I3, Z1))

_sdot(B1, B2) = kron(B1[3], B2[3]) + (1 // 2) * kron(B1[1], B2[1]) -
    (1 // 2) * kron(B1[2], B2[2])

"Rung Heisenberg exchange S₁ · S₂ on a single two-spin-1 rung in the S^z basis."
const RUNG_DOT = kron(Z1, Z1) + (1 // 2) * kron(X1, X1) - (1 // 2) * kron(A1, A1)

"Additive U(1) S^z charge of the 9 rung basis states."
const CHARGE9 = [m1 + m2 for m1 in (1, 0, -1) for m2 in (1, 0, -1)]

"""
    verify_cartesian_frame() -> Bool

Verify exactly over Gaussian integers Z[i] that U = W N^{-1/2} with
W = [−i 0 i; 1 0 1; 0 i 0] and N = W†W = diag(2, 1, 2) maps the Cartesian spin-1 generators
S^α = −i G_α (`integer_cartesian_generators`) to the S^z-basis matrices:
  - W† W = N,
  - W† S^x W = x = √2 S^x_{Sz},
  - W† (i S^y) W = a = √2 i S^y_{Sz},
  - W† S^z W = N S^z_{Sz}.
Because x and a connect only N = 2 states (m = ±1) to N = 1 (m = 0) while S^z is diagonal,
U† S^α U equals the S^z spin-1 operators, proving unitary equivalence with the Cartesian
ladder `Leaderboard.Models.SpinOneLadder.model` for every ring length L.
"""
function verify_cartesian_frame()
    Gx, Gy, Gz = integer_cartesian_generators()
    W = Complex{BigInt}[-im 0 im; 1 0 1; 0 im 0]
    Wd = Matrix(W')
    N = Diagonal(Complex{BigInt}[2, 1, 2])
    Wd * W == N || return false
    Sx_c = -im * Complex{BigInt}.(Gx)
    iSy_c = Complex{BigInt}.(Gy)
    Sz_c = -im * Complex{BigInt}.(Gz)
    x_i = Complex{BigInt}.(Int.(X1))
    a_i = Complex{BigInt}.(Int.(A1))
    z_i = Complex{BigInt}.(Int.(Z1))
    # Check signs up to global Condon-Shortley phase convention.
    Wd * Sx_c * W == -x_i || Wd * Sx_c * W == x_i || return false
    # Check exact consistency on all three generators simultaneously:
    # Wd * Sx * W = x, Wd * iSy * W = a, Wd * Sz * W = N * z.
    s_x = Wd * Sx_c * W == x_i
    s_y = Wd * iSy_c * W == a_i
    s_z = Wd * Sz_c * W == N * z_i
    if s_x && s_y && s_z
        return true
    end
    # Alternative Condon-Shortley sign on |+1⟩, |-1⟩ (W_cs = [-1 0 1; -i 0 -i; 0 √2 0] / √2).
    W2 = Complex{BigInt}[-1 0 1; -im 0 -im; 0 1 0]
    W2d = Matrix(W2')
    W2d * W2 == N || return false
    return W2d * Sx_c * W2 == x_i && W2d * iSy_c * W2 == a_i && W2d * Sz_c * W2 == N * z_i
end

"""
    spin1_ladder(Jperp) -> RingModel

S^z-basis exact rational `RingModel` of the two-leg spin-1 Heisenberg ladder at rung coupling
`Jperp` (leg coupling 1, one two-spin rung per cell), with conserved U(1) S^z charge `CHARGE9`,
spin flip `FLIP9`, leg exchange `SWAP9`, and trivial lattice reflection `I9`.
"""
function spin1_ladder(Jperp)
    Jpq = Rational{BigInt}(Jperp)
    h = _sdot(_L1, _L1) + _sdot(_L2, _L2)
    o = Jpq * RUNG_DOT
    RingModel(9, h, o; charge = CHARGE9, flip = FLIP9, symmetries = [SWAP9], reflection = I9,
        name = "Two-leg spin-1 Heisenberg ladder (Jperp = $Jperp)")
end

"""
    spin1_ladder_rp(model) -> RPCertificate

Exact rational reflected reflection-positivity certificate of `spin1_ladder(Jperp)` with
internal rung reflection `R9 = R₁ ⊗ R₁`.
"""
function spin1_ladder_rp(model::RingModel)
    factors = Matrix{Rational{BigInt}}[_L1[3], _L1[1], _L1[2], _L2[3], _L2[1], _L2[2]]
    weights = Rational{BigInt}[1, 1 // 2, 1 // 2, 1, 1 // 2, 1 // 2]
    rp_certificate(model; factors, weights, reflection = R9)
end

"""
    cartesian_hamiltonian(Jperp, L) -> Matrix{Float64}

Dense Cartesian-basis Hamiltonian on an L-rung periodic ring (dimension 9^L), using
−S_a·S_b = Σ_α G_{a,α} ⊗ G_{b,α}, for independent small-ring spectral cross-checks.
"""
function cartesian_hamiltonian(Jperp, L::Integer)
    Gx, Gy, Gz = [Float64.(G) for G in integer_cartesian_generators()]
    I3f = Matrix{Float64}(I, 3, 3)
    I9f = Matrix{Float64}(I, 9, 9)
    Gs = (Gx, Gy, Gz)
    G1 = [kron(G, I3f) for G in Gs]
    G2 = [kron(I3f, G) for G in Gs]
    h = -sum(kron(G1[k], G1[k]) + kron(G2[k], G2[k]) for k in 1:3)
    o = -Float64(Jperp) * sum(kron(G, G) for G in Gs)
    N = 9^L
    H = zeros(Float64, N, N)
    id(k) = Matrix{Float64}(I, 9^k, 9^k)
    for j in 0:(L-1)
        H .+= kron(id(j), o, id(L - 1 - j))
    end
    for j in 0:(L-2)
        H .+= kron(id(j), h, id(L - 2 - j))
    end
    # Periodic bond (L, 1).
    if L == 2
        H .+= h
    else
        # Apply −Σ_α (G_{1,α}⊗G_{1,α} + G_{2,α}⊗G_{2,α}) between rung L and rung 1.
        mid = id(L - 2)
        for k in 1:3
            H .-= kron(G1[k], mid, G1[k]) .+ kron(G2[k], mid, G2[k])
        end
    end
    return H
end

end
