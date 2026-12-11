"""
    TraceTable

Two-sided rational bounds on the shifted twisted traces

    Z(n, g; β) = e^{−βκn} Tr e^{−βH_n(g)},   n even, g ∈ {1, P, C},

also on rings for which only some low levels are enclosed. The upper bound there comes from
reflection positivity.

*Sectors.* The spatial transfer operator X_β is self-adjoint and commutes with the rotations, so
Z(n, 1) = I_n + 2 O_n + 3 N_n, Z(n, P) = I_n + 2 O_n − N_n and Z(n, C) = I_n − O_n, where each
S_n = Σ_{λ ∈ S} λ^n is a power sum of real numbers (`SectorScheme.ion` in `code/lean`).

*One step.* Let the traces be known on the even lengths 4, …, m. A filter caps |λ| ≤ v in each
sector, and for every real polynomial q the two sums

    Σ (v² − λ²) λ⁴ q(λ)² ≥ 0,        Σ λ⁶ q(λ)² ≥ 0

are nonnegative. If q is monic of degree (m − 4)/2 with the parity of its degree, the only unknown
moment is S_{m+2}, with coefficient −1 in the first sum and +1 in the second; this bounds S_{m+2}
from above and below (`extrapolate`).

*Tail.* Let a_i be the Boltzmann weights of the ring of m + 2 sites at inverse temperature β′, and
let F be a set of distinct eigenvalue indices with enclosed eigenvalues. If Σ_i a_i ≤ U, the
weights outside F sum to at most D = U − Σ_F a_i. At β = lβ′ with l ≥ 1 the weights are a_i^l, so
those outside F sum to at most D^l. Hence Z(β) ≤ Σ_F a_i^l + D^l: every missed level is covered.
"""
module TraceTable

using IntervalArithmetic, LinearAlgebra
using CertifiedGaps.ExactArithmetic: RationalBig
using CertifiedGaps.Recurrence: to_interval
using ..TwistedRings: Levels

export Q, Bounds, RingData, INVERSION, MULTIPLICITY, trace_bounds, sector_bounds, filter_poly,
    pairing_upper, cap_valid, best_cap, extrapolate, set_tail!, round_up_to, round_down_to

const Q = RationalBig
"An exact rational interval (lo, hi)."
const Bounds = Tuple{Q,Q}

"Sector s = I, O, N from the twisted traces: S_n = Σ_g INVERSION[s][g] Z(n, g)."
const INVERSION = ((Q(1 // 12), Q(1 // 4), Q(2 // 3)), (Q(1 // 12), Q(1 // 4), Q(-1 // 3)),
    (Q(1 // 4), Q(-1 // 4), Q(0)))
"Z(n, g) = Σ_s CHARACTER[g][s] S_n."
const CHARACTER = ((1, 2, 3), (1, 2, -1), (1, -1, 0))
const MULTIPLICITY = (1, 2, 3)

round_up_to(x::Q, digits) = (s = big(10)^digits; Q(cld(numerator(x) * s, denominator(x)), s))
round_down_to(x::Q, digits) = -round_up_to(-x, digits)
const DIGITS = 18                          # outward decimal rounding of every stored bound

"""
The levels of one ring for the three twists; `tail` = (β′, (D₁, D_P, D_C)) once `set_tail!` has
bounded the weight of the unlisted levels, `nothing` for complete spectra.
"""
mutable struct RingData
    n::Int
    levels::NTuple{3,Vector{Levels}}
    tail::Union{Nothing,Tuple{Q,NTuple{3,Q}}}
end
RingData(n, levels) = RingData(n, levels, nothing)
complete(r::RingData) = all(l -> l.complete, Iterators.flatten(r.levels))

"Enclosure of the weight Σ e^{−β(E + κn)} of the listed levels."
function listed_weight(levels::Vector{Levels}, n, β::Q, κ::Q)
    b, shift = to_interval(β), to_interval(κ * n)
    total = interval(0.0)
    for l in levels
        s = shift + interval(-1, 1) * to_interval(l.radius)
        block = interval(0.0)
        for E in l.center
            block += exp(-b * (interval(E) + s))
        end
        total += l.multiplicity * block
    end
    return Q(inf(total)), Q(sup(total))
end

power_up(x::Q, l::Q) = x == 0 ? Q(0) : Q(sup(exp(to_interval(l) * log(to_interval(x)))))

"Bounds on Z(n, g; β) for the three twists."
function trace_bounds(r::RingData, β::Q, κ::Q)
    complete(r) || r.tail !== nothing || error("the ring of $(r.n) sites has no tail bound")
    ntuple(3) do g
        lo, hi = listed_weight(r.levels[g], r.n, β, κ)
        if r.tail !== nothing
            β′, D = r.tail
            β >= β′ || error("the tail at β′ = $β′ gives no bound at the smaller β = $β")
            hi += power_up(D[g], β / β′)
        end
        (round_down_to(lo, DIGITS), round_up_to(hi, DIGITS))
    end
end

scaled(a, (lo, hi)::Bounds) = a >= 0 ? (a * lo, a * hi) : (a * hi, a * lo)
added((a, b)::Bounds, (c, d)::Bounds) = (a + c, b + d)

"Bounds on the sector moments (I_n, O_n, N_n) from bounds on the three traces."
sector_bounds(z) = ntuple(s -> reduce(added, scaled(INVERSION[s][g], z[g]) for g in 1:3), 3)

# ------------------------------------------------------------------ polynomial filters
"Coefficients (index k + 1 for x^k) of x^{2a} q(x)²."
function filter_poly(a, q::Vector{Q})
    p = zeros(Q, 2a + 2length(q) - 1)
    for i in eachindex(q), j in eachindex(q)
        p[2a+i+j-1] += q[i] * q[j]
    end
    return p
end

"Upper bound on Σ_k p_k S_k from `moments[k]` = bounds on S_k."
pairing_upper(p, moments) =
    sum(scaled(p[k+1], moments[k])[2] for k in 0:(length(p)-1) if p[k+1] != 0; init = Q(0))

taylor(p, v) = [sum(binomial(big(i), big(j)) * p[i+1] * v^(i - j) for i in j:(length(p)-1))
                for j in 0:(length(p)-1)]
"Whether p(x) > B for |x| ≥ v, by the signs of the Taylor coefficients of p(±x) at v."
function cap_valid(p, v::Q, B::Q)
    reflected = [isodd(k) ? p[k] : -p[k] for k in eachindex(p)]
    all((p, reflected)) do f
        t = taylor(f, v)
        t[1] > B && all(>=(0), @view t[2:end])
    end
end

middle((lo, hi)::Bounds) = BigFloat(lo + hi) / 2
rational(x, digits = 10) = (s = big(10)^digits; Q(round(BigInt, x * s), s))

"""
    best_cap(moments, m; digits = 8) -> (; a, q, v)

A filter x⁴q(x)², q even or odd with 4 + 2 deg q ≤ m, and a cap v on |λ| that it proves
(`cap_valid`). The search is in BigFloat: for a given parity the best filter at v is
q ∝ H⁻¹(v^{p_i}), with H the Hankel matrix of the moments and p_i the exponents of q.
"""
function best_cap(moments, m; digits = 8)
    best = nothing
    top = (m - 4) ÷ 2
    for start in (top, top - 1)
        start < 0 && continue
        e = collect((start%2):2:start)
        H = [middle(moments[4+i+j]) for i in e, j in e]
        Hi = inv(H)
        christoffel(v) = (w = [v^i for i in e]; v^4 * dot(w, Hi * w))
        lo, hi = big"0.01", big"4.0"       # christoffel is increasing in v > 0
        for _ in 1:60
            mid = (lo + hi) / 2
            christoffel(mid) <= 1 ? (lo = mid) : (hi = mid)
        end
        w = Hi * [hi^i for i in e]
        q = zeros(Q, start + 1)
        for (i, c) in zip(e, w)
            q[i+1] = rational(c / w[end], 12)
        end
        p = filter_poly(2, q)
        B = pairing_upper(p, moments)
        v = round_up_to(Q(hi), digits)
        step = Q(1, big(10)^digits)
        while !cap_valid(p, v, B)          # grow geometrically, then bisect on the grid
            v += step
            step *= 2
        end
        good = v
        bad = round_up_to(Q(hi), digits) - Q(1, big(10)^digits)
        while good - bad > Q(1, big(10)^digits)
            mid = round_up_to((good + bad) / 2, digits)
            mid == good && break
            cap_valid(p, mid, B) ? (good = mid) : (bad = mid)
        end
        cap_valid(p, good, B) || error("cap search failed")
        (best === nothing || good < best.v) && (best = (; a = 2, q, v = good))
    end
    return best
end

"Bounds on S_{m+2} of one sector from bounds on S_4, …, S_m and a cap v on |λ|."
function extrapolate(moments, m, v::Q)
    d = (m - 4) ÷ 2
    e = collect(d:-2:0)
    known(k) = k == m + 2 ? big(0.0) : middle(moments[k])
    function monic(form)
        M = [form(i, j) for i in e, j in e]
        q = zeros(Q, d + 1)
        q[d+1] = 1
        if length(e) > 1
            c = -(M[2:end, 2:end] \ M[2:end, 1])
            for (i, x) in zip(e[2:end], c)
                q[i+1] = rational(x, 12)
            end
        end
        return q
    end
    V = BigFloat(v)
    qu = monic((i, j) -> V^2 * known(4 + i + j) - known(6 + i + j))
    f = filter_poly(0, qu)
    pu = zeros(Q, length(f) + 6)           # (v² − x²) x⁴ q² + x^{m+2}
    for k in eachindex(f)
        pu[k+4] += v^2 * f[k]
        pu[k+6] -= f[k]
    end
    pu[m+3] += 1
    ql = monic((i, j) -> known(6 + i + j))
    pl = -filter_poly(3, ql)               # x^{m+2} − x⁶ q²
    pl[m+3] += 1
    (pu[m+3] == 0 && pl[m+3] == 0) || error("the unknown moment does not cancel")
    return -pairing_upper(-pl, moments), pairing_upper(pu, moments)
end

"""
    set_tail!(ring, shorter, β′, κ) -> NamedTuple

Bound the weight of the unlisted levels of `ring` (m + 2 sites) at β′ from the traces of the
`shorter` rings (4, 6, …, m sites). Returns the caps and the extrapolated bounds.
"""
function set_tail!(ring::RingData, shorter::Vector{RingData}, β′::Q, κ::Q)
    m = ring.n - 2
    [r.n for r in shorter] == collect(4:2:m) || error("need the rings of 4, 6, …, $m sites")
    tables = Dict(r.n => sector_bounds(trace_bounds(r, β′, κ)) for r in shorter)
    sectors = ntuple(3) do s
        moments = Dict(n => t[s] for (n, t) in tables)
        cap = best_cap(moments, m)
        (cap, extrapolate(moments, m, cap.v))
    end
    U = ntuple(g -> reduce(added, scaled(Q(CHARACTER[g][s]), sectors[s][2]) for s in 1:3)[2], 3)
    D = ntuple(3) do g
        d = U[g] - listed_weight(ring.levels[g], ring.n, β′, κ)[1]
        d > 0 || error("the listed levels exceed the trace bound: inconsistent input")
        round_up_to(d, DIGITS)
    end
    ring.tail = (β′, D)
    return (; caps = map(x -> x[1].v, sectors), extrapolated = map(x -> x[2], sectors), D)
end

end
