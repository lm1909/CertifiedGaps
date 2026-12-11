"""
    TrialEnergy

Rigorous upper bound on the ground energy of the periodic ring of L sites from the uniform
matrix-product state ψ = Σ_s Tr(A^{s₁} ⋯ A^{s_L}) |s₁ … s_L⟩ with real χ × χ matrices A^s.

With E = Σ_s A^s ⊗ A^s and E_h = Σ h_{ss′,tt′} (A^s A^{s′}) ⊗ (A^t A^{t′}),

    ⟨ψ|H_L|ψ⟩ = L Tr(E_h E^{L−2}),    ⟨ψ|ψ⟩ = Tr(E^L).

The entries of A are stored integers times 2^−30, so they are exact `Float64` numbers. Every other
matrix is a pair (center, radius), the radius bounding the Frobenius distance to the exact matrix:
a computed product of n × n centers is within γ_{n+2}‖X‖_F‖Y‖_F of the exact one for any
summation order (IEEE binary64, as in `CertifiedGaps.VerifiedSpectra`).
"""
module TrialEnergy

using LinearAlgebra
using CertifiedGaps.ExactArithmetic: RationalBig
using CertifiedGaps.VerifiedSpectra: _gamma, _fnorm, TINY
using ..TwistedRings: Couplings

export energy_upper, tensor_from_integers, TENSOR_BITS

const TENSOR_BITS = 30

"The χ × 3 × χ tensor from its integer entries in units of 2^−30 (exact in Float64)."
function tensor_from_integers(entries, χ)
    length(entries) == 3χ^2 || error("the tensor needs $(3χ^2) entries")
    all(x -> abs(x) < big(2)^52, entries) || error("tensor entry out of range")
    return reshape([ldexp(Float64(x), -TENSOR_BITS) for x in entries], χ, 3, χ)
end

struct Ball
    center::Matrix{Float64}
    radius::RationalBig
end

function Base.:*(X::Ball, Y::Ball)
    n = size(X.center, 2)
    C = X.center * Y.center
    all(isfinite, C) || error("non-finite matrix product")
    x, y = _fnorm(X.center), _fnorm(Y.center)
    rounding = _gamma(n + 2) * x * y + length(C) * (n + 2) * TINY
    return Ball(C, _short(rounding + x * Y.radius + X.radius * (y + Y.radius)))
end
# Round a radius up to a 64-bit fraction, to keep the rationals short.
_short(r::RationalBig) = r == 0 ? r :
    (s = big(2)^(64 - exponent(BigFloat(r))); RationalBig(cld(numerator(r) * s, denominator(r)), s))

# Multiply the largest binary powers first: their Frobenius norms are close to 1, whereas a
# multiplication by X itself (norm about 5) would amplify the radius at every odd step.
function power(X::Ball, k::Integer)
    factors = Ball[]
    while true
        isodd(k) && push!(factors, X)
        k ÷= 2
        k == 0 && break
        X = X * X
    end
    return reduce(*, reverse(factors))
end

"Enclosure (lo, hi) of Tr(XY) from the two balls."
function trace_product(X::Ball, Y::Ball)
    n = size(X.center, 1)
    t = dot(transpose(X.center), Y.center)
    x, y = _fnorm(X.center), _fnorm(Y.center)
    r = _gamma(n^2 + 2) * x * y + n^2 * TINY + x * Y.radius + X.radius * (y + Y.radius)
    return RationalBig(t) - r, RationalBig(t) + r
end

"Σ_i X_i ⊗ Y_i for exact float factors, with every entry a sum of length(X) rounded products."
function kron_sum(X, Y)
    χ = size(X[1], 1)
    C = zeros(χ^2, χ^2)
    weight = RationalBig(0)
    for (x, y) in zip(X, Y)
        C .+= kron(x, y)
        weight += _fnorm(x) * _fnorm(y)
    end
    return Ball(C, _gamma(length(X) + 1) * weight + χ^4 * (length(X) + 1) * TINY)
end

"""
    energy_upper(A, c::Couplings, L) -> RationalBig

Exact rational upper bound on ⟨ψ|H_L|ψ⟩/⟨ψ|ψ⟩ ≥ E₀(L) for even L ≥ 4.
"""
function energy_upper(A::Array{Float64,3}, c::Couplings, L::Integer)
    χ = size(A, 1)
    site = [A[:, s, :] for s in 1:3]
    E = kron_sum(site, site)
    # E_h = Σ_{s,s′} (A^s A^{s′}) ⊗ B_{ss′}, B_{ss′} = Σ_{t,t′} h_{ss′,tt′} A^t A^{t′}.
    pairs = [site[s] * site[t] for s in 1:3 for t in 1:3]          # index 3(s − 1) + t
    a = sum(x -> _fnorm(x)^2, site)
    # Each pair product is within γ_{χ+2}‖A^s‖‖A^t‖, so all nine together within γ_{χ+2} a.
    δ = _gamma(χ + 2) * a + 9χ^3 * TINY
    weighted = [sum(c.h[i, j] * pairs[j] for j in 1:9) for i in 1:9]
    K = kron_sum(pairs, weighted)
    # With P = (P_i) the pairs, ‖P‖_F ≤ a, and |h| of norm ≤ c.absnorm: perturbing P by δ and
    # rounding the weighted sums (γ₁₁) changes E_h by at most the following.
    P = a + δ
    extra = c.absnorm * (2P * δ + δ^2) + _gamma(11) * c.absnorm * P^2 + 81χ^4 * TINY
    Eh = Ball(K.center, K.radius + extra)
    half = power(E, L ÷ 2 - 1)
    middle = half * half                                            # E^{L−2}
    norm_lo, _ = trace_product(half * E, half * E)
    norm_lo > 0 || error("the norm of the trial state is not certified positive")
    _, energy_hi = trace_product(Eh, middle)
    energy_hi < 0 || error("the trial energy is not certified negative")
    _, norm_hi = trace_product(half * E, half * E)
    # ‖h − c.h‖ ≤ bond_error on each of the L bonds.
    return L * (energy_hi / norm_hi + c.bond_error)
end

end
