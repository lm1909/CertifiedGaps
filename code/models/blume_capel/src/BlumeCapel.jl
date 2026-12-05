"""
    BlumeCapel

One-dimensional spin-1 quantum Blume–Capel chain (transverse-field spin-1 Ising chain with
single-ion crystal field D) on a periodic ring of L sites (local dimension d = 3):

    H_L = −Σ_{j=1}^L S_j^z S_{j+1}^z + D Σ_{j=1}^L (S_j^z)² − g Σ_{j=1}^L S_j^x.

In the rotated S^x eigenbasis obtained by conjugating every site by the real symmetric
orthogonal involution W = (1/2) [1 √2 1; √2 0 −√2; 1 −√2 1] (which swaps S^z ↔ S^x), every
entry is an exact rational:

    h = −(1/2) X̃ ⊗ X̃,    o = (D/2) X̃² − g S^z,    X̃ = [0 1 0; 1 0 1; 0 1 0].

This gives an exact rank-1 rational reflection-positivity factorization −h = (1/2) X̃ ⊗ X̃
with real symmetric o and no internal cell reflection (F = I), together with the diagonal Z₂
parity P = W antidiag(1, 1, 1) W = diag(1, −1, 1) (additive mod-2 charge [0, 1, 0]) and
trivial lattice reflection (P_refl = I), making every symmetry block real symmetric.
"""
module BlumeCapel

using LinearAlgebra
using CertifiedGaps.RingModels: RingModel, rp_certificate

export X_TILDE, X_TILDE_SQ, SZ_MAT, ID3, P_PHYS, P_ROT, blume_capel, blume_capel_rp,
    verify_frame_change, physical_hamiltonian

"Integer spin-1 ladder matrix X̃ = √2 S^x."
const X_TILDE = Rational{BigInt}[0 1 0; 1 0 1; 0 1 0]

"Square X̃² = 2 (S^x)²."
const X_TILDE_SQ = X_TILDE * X_TILDE

"Integer spin-1 diagonal matrix S^z."
const SZ_MAT = Rational{BigInt}[1 0 0; 0 0 0; 0 0 -1]

"3×3 identity matrix."
const ID3 = Matrix{Rational{BigInt}}(I, 3, 3)

"Physical-basis Z₂ spin-flip symmetry antidiag(1, 1, 1)."
const P_PHYS = Rational{BigInt}[0 0 1; 0 1 0; 1 0 0]

"Rotated-basis Z₂ parity W P_phys W = diag(1, −1, 1)."
const P_ROT = Rational{BigInt}[1 0 0; 0 -1 0; 0 0 1]

# Exact decomposition W = W_RAT + √2 W_SQRT2 in Q(√2).
const _W_RAT = Rational{BigInt}[1//2 0 1//2; 0 0 0; 1//2 0 1//2]
const _W_SQRT2 = Rational{BigInt}[0 1//2 0; 1//2 0 -1//2; 0 -1//2 0]

# Exact multiplication in M_3(Q(√2)): (A₁ + √2 B₁)(A₂ + √2 B₂).
_q2_mul((A1, B1), (A2, B2)) = (A1 * A2 + 2 * B1 * B2, A1 * B2 + B1 * A2)

"""
    verify_frame_change() -> Bool

Verify exactly over `Rational{BigInt}` (in the quadratic field Q(√2)) that W = _W_RAT + √2 _W_SQRT2
is real symmetric orthogonal (Wᵀ = W, W² = I) and satisfies:
  - W S^z W = (1/√2) X̃ = S^x,
  - W S^x W = S^z,
  - W (S^z)² W = (1/2) X̃²,
  - W P_phys W = P_rot = diag(1, −1, 1).
Together these imply (W^{⊗L}) H_L^{phys} (W^{⊗L}) = H_L^{rot} for every ring length L.
"""
function verify_frame_change()
    Z = zeros(Rational{BigInt}, 3, 3)
    W = (_W_RAT, _W_SQRT2)
    # Real symmetry and orthogonality W² = I.
    _W_RAT == transpose(_W_RAT) && _W_SQRT2 == transpose(_W_SQRT2) || return false
    _q2_mul(W, W) == (ID3, Z) || return false
    # W S^z W = (1/√2) X̃ = (√2/2) X̃.
    Sz_q2 = (SZ_MAT, Z)
    Sx_q2 = (Z, X_TILDE // 2)
    _q2_mul(_q2_mul(W, Sz_q2), W) == Sx_q2 || return false
    # W S^x W = S^z.
    _q2_mul(_q2_mul(W, Sx_q2), W) == Sz_q2 || return false
    # W (S^z)² W = (1/2) X̃².
    Sz2_q2 = (SZ_MAT * SZ_MAT, Z)
    _q2_mul(_q2_mul(W, Sz2_q2), W) == (X_TILDE_SQ // 2, Z) || return false
    # W P_phys W = P_rot.
    _q2_mul(_q2_mul(W, (P_PHYS, Z)), W) == (P_ROT, Z) || return false
    return true
end

"""
    blume_capel(D, g) -> RingModel

Rotated-frame exact rational `RingModel` of the spin-1 quantum Blume–Capel chain at crystal
field `D` and transverse field `g`, with additive mod-2 parity charge `[0, 1, 0]` and trivial
lattice reflection `I`.
"""
function blume_capel(D, g)
    Dq, gq = Rational{BigInt}(D), Rational{BigInt}(g)
    h = -(1 // 2) * kron(X_TILDE, X_TILDE)
    o = (Dq // 2) * X_TILDE_SQ - gq * SZ_MAT
    RingModel(3, h, o; charge = [0, 1, 0], modulus = 2, reflection = ID3,
        name = "Quantum Blume-Capel chain (D = $D, g = $g)")
end

"""
    blume_capel_rp(model) -> RPCertificate

Exact rank-1 rational reflection-positivity certificate −h = (1/2) X̃ ⊗ X̃ (F = I).
"""
blume_capel_rp(model::RingModel) =
    rp_certificate(model; factors = [X_TILDE], weights = [Rational{BigInt}(1 // 2)])

"""
    physical_hamiltonian(D, g, L) -> Matrix{Float64}

Dense physical-frame Hamiltonian H_L = −Σ S_j^z S_{j+1}^z + D Σ (S_j^z)² − g Σ S_j^x on an
L-site periodic ring in the standard S^z basis, for independent small-ring spectral tests.
"""
function physical_hamiltonian(D, g, L::Integer)
    Sz = Float64[1 0 0; 0 0 0; 0 0 -1]
    Sx = Float64[0 1 0; 1 0 1; 0 1 0] / sqrt(2.0)
    h = -kron(Sz, Sz)
    o = Float64(D) * (Sz * Sz) - Float64(g) * Sx
    N = 3^L
    H = zeros(Float64, N, N)
    id(k) = Matrix{Float64}(I, 3^k, 3^k)
    for j in 0:(L-1)
        H .+= kron(id(j), o, id(L - 1 - j))
    end
    for j in 0:(L-2)
        H .+= kron(id(j), h, id(L - 2 - j))
    end
    # Periodic bond (L, 1).
    for s in 0:(N-1)
        d_first = (s ÷ 3^(L - 1)) % 3
        d_last = s % 3
        H[s+1, s+1] += -(1.0 - d_first) * (1.0 - d_last)
    end
    return H
end

end
