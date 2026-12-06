"""
    Clock6

One-dimensional Z₆ quantum clock chain on a periodic ring of L six-state sites (d = 6):

    H_L = −Σ_{j=1}^L (Z_j† Z_{j+1} + Z_j Z_{j+1}†) − g Σ_{j=1}^L (X_j + X_j†),

where Z = diag(1, ω, ω², ω³, ω⁴, ω⁵) (ω = e^{iπ/3}) and X|m⟩ = |m + 1 mod 6⟩.

In the Fourier (charge) basis obtained by conjugating every site by the 6×6 discrete Fourier
transform F_{jk} = ω^{jk}/√6, every matrix entry is an exact integer (up to the coupling g):

    h = −(S ⊗ Sᵀ + Sᵀ ⊗ S),    o = −g diag(2, 1, −1, −2, −1, 1),

where S|k⟩ = |k + 1 mod 6⟩ is the cyclic shift. With charge conjugation R|k⟩ = |−k mod 6⟩
(real symmetric involution with R o R = o and R S R = Sᵀ), the bond has the exact integer
reflected reflection-positivity factorization −h = S ⊗ (R S R) + Sᵀ ⊗ (R Sᵀ R). The Z₆
symmetry becomes the exact additive mod-6 charge [0, 1, 2, 3, 4, 5], R is a charge-reversing
`flip`, and trivial lattice reflection (`reflection = I`) makes every block real symmetric.
"""
module Clock6

using LinearAlgebra
using CertifiedGaps.RingModels: RingModel, rp_certificate

export SHIFT_MAT, SHIFT_T, R_CONJ, O_DIAG, ID6, clock6, clock6_rp, verify_dft_frame,
    physical_hamiltonian

"6×6 cyclic shift matrix S|k⟩ = |k + 1 mod 6⟩."
const SHIFT_MAT = let M = zeros(Rational{BigInt}, 6, 6)
    for k in 0:5
        M[mod(k + 1, 6)+1, k+1] = 1
    end
    M
end

"Transpose Sᵀ|k⟩ = |k − 1 mod 6⟩."
const SHIFT_T = Matrix(transpose(SHIFT_MAT))

"Charge-conjugation involution R|k⟩ = |−k mod 6⟩ (real symmetric, R² = I)."
const R_CONJ = let M = zeros(Rational{BigInt}, 6, 6)
    for k in 0:5
        M[mod(-k, 6)+1, k+1] = 1
    end
    M
end

"Exact Fourier-basis on-site diagonal diag(2, 1, −1, −2, −1, 1) = F†(X + X†)F."
const O_DIAG = Matrix(Diagonal(Rational{BigInt}[2, 1, -1, -2, -1, 1]))

"6×6 identity matrix."
const ID6 = Matrix{Rational{BigInt}}(I, 6, 6)

# Exact arithmetic in the Eisenstein ring Q(ω), ω² = ω − 1, represented as (a, b) ↦ a + b ω.
const _Eis = Tuple{Rational{BigInt},Rational{BigInt}}
_e_add(x::_Eis, y::_Eis) = (x[1] + y[1], x[2] + y[2])
_e_mul(x::_Eis, y::_Eis) = (x[1] * y[1] - x[2] * y[2], x[1] * y[2] + x[2] * y[1] + x[2] * y[2])
_e_conj(x::_Eis) = (x[1] + x[2], -x[2])

function _omega_pow(n::Integer)::_Eis
    r = mod(n, 6)
    r == 0 && return (big(1) // 1, big(0) // 1)
    r == 1 && return (big(0) // 1, big(1) // 1)
    r == 2 && return (big(-1) // 1, big(1) // 1)
    r == 3 && return (big(-1) // 1, big(0) // 1)
    r == 4 && return (big(0) // 1, big(-1) // 1)
    return (big(1) // 1, big(-1) // 1)
end

function _emat_mul(A::Matrix{_Eis}, B::Matrix{_Eis})
    m, k = size(A)
    n = size(B, 2)
    C = fill((big(0) // 1, big(0) // 1), m, n)
    for i in 1:m, j in 1:n
        acc = (big(0) // 1, big(0) // 1)
        for p in 1:k
            acc = _e_add(acc, _e_mul(A[i, p], B[p, j]))
        end
        C[i, j] = acc
    end
    return C
end

_emat_adj(A::Matrix{_Eis}) = [_e_conj(A[j, i]) for i in 1:size(A, 2), j in 1:size(A, 1)]
_emat_real(M::Matrix{Rational{BigInt}}) = [(M[i, j], big(0) // 1) for i in 1:size(M, 1),
    j in 1:size(M, 2)]

"""
    verify_dft_frame() -> Bool

Verify exactly in the Eisenstein ring Q(ω) (ω = e^{iπ/3}, ω² = ω − 1) over `Rational{BigInt}`
that the unnormalized 6×6 DFT V_{jk} = ω^{jk} (so F = V/√6 is unitary) satisfies:
  - V† V = 6 I,
  - V† (X + X†) V = 6 O_DIAG,
  - V† Z V = 6 S and V† Z† V = 6 Sᵀ,
  - V† R V = 6 R.
Together these prove (F†)^{⊗L} H_L^{phys} F^{⊗L} = H_L^{DFT} for every ring length L.
"""
function verify_dft_frame()
    V = [_omega_pow(j * k) for j in 0:5, k in 0:5]
    Vd = _emat_adj(V)
    _emat_mul(Vd, V) == _emat_real(6 * ID6) || return false
    XplusXt = _emat_real(SHIFT_MAT + SHIFT_T)
    _emat_mul(_emat_mul(Vd, XplusXt), V) == _emat_real(6 * O_DIAG) || return false
    Z = fill((big(0) // 1, big(0) // 1), 6, 6)
    Zd = fill((big(0) // 1, big(0) // 1), 6, 6)
    for m in 0:5
        Z[m+1, m+1] = _omega_pow(m)
        Zd[m+1, m+1] = _omega_pow(-m)
    end
    _emat_mul(_emat_mul(Vd, Z), V) == _emat_real(6 * SHIFT_MAT) || return false
    _emat_mul(_emat_mul(Vd, Zd), V) == _emat_real(6 * SHIFT_T) || return false
    _emat_mul(_emat_mul(Vd, _emat_real(R_CONJ)), V) == _emat_real(6 * R_CONJ) || return false
    return true
end

"""
    clock6(g) -> RingModel

Fourier-basis exact integer `RingModel` of the Z₆ quantum clock chain at transverse field `g`,
with additive mod-6 charge `[0, 1, 2, 3, 4, 5]`, charge-conjugation `flip = R_CONJ`, and
trivial lattice reflection `ID6`.
"""
function clock6(g)
    gq = Rational{BigInt}(g)
    h = -(kron(SHIFT_MAT, SHIFT_T) + kron(SHIFT_T, SHIFT_MAT))
    o = -gq * O_DIAG
    RingModel(6, h, o; charge = [0, 1, 2, 3, 4, 5], modulus = 6, flip = R_CONJ,
        reflection = ID6, name = "Z6 quantum clock chain (g = $g)")
end

"""
    clock6_rp(model) -> RPCertificate

Exact integer reflected reflection-positivity certificate
−h = S ⊗ (R S R) + Sᵀ ⊗ (R Sᵀ R) with unit weights and internal reflection R_CONJ.
"""
clock6_rp(model::RingModel) = rp_certificate(model; factors = [SHIFT_MAT, SHIFT_T],
    weights = Rational{BigInt}[1, 1], reflection = R_CONJ)

"""
    physical_hamiltonian(g, L) -> Matrix{Float64}

Dense physical Z-basis Hamiltonian H_L = −Σ(Z_j† Z_{j+1} + Z_j Z_{j+1}†) − g Σ(X_j + X_j†)
on an L-site periodic ring, for independent small-ring spectral cross-checks.
"""
function physical_hamiltonian(g, L::Integer)
    X = Float64.(SHIFT_MAT)
    o = -Float64(g) * (X + X')
    h = zeros(Float64, 36, 36)
    for a in 0:5, b in 0:5
        idx = 6 * a + b + 1
        h[idx, idx] = -2 * cospi((a - b) / 3)
    end
    N = 6^L
    H = zeros(Float64, N, N)
    id(k) = Matrix{Float64}(I, 6^k, 6^k)
    for j in 0:(L-1)
        H .+= kron(id(j), o, id(L - 1 - j))
    end
    for j in 0:(L-2)
        H .+= kron(id(j), h, id(L - 2 - j))
    end
    # Periodic bond (L, 1).
    for s in 0:(N-1)
        a = (s ÷ 6^(L - 1)) % 6
        b = s % 6
        H[s+1, s+1] += -2 * cospi((a - b) / 3)
    end
    return H
end

end
