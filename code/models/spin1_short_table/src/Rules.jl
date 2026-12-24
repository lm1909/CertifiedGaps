"""
    Rules

Exact rational mirror of the Lean definitions that the kernel checks in
`code/leaderboard/Leaderboard/{NextLength,LevelEnclosure,FixedEnclosure}.lean`: list
polynomials, `pairingBound`, `linBound`, the cap check, the Taylor enclosures of the
exponential, the fixed-point weights, and the three `Valid` predicates. Rational functions work
in `Rational{BigInt}`, fixed-point ones in `BigInt`; a missing bound is `nothing` (Lean `none`).
"""
module Rules

export Q, Level, NextLength, LevelEnclosure, COEFF, INV, exp_lo, exp_hi, filter_poly, upper_poly,
    lower_poly, pairing_bound, lin_bound, cap_check, centered, centered_table, sector_lo,
    sector_hi, cap_bound, next_lo, next_hi, trace_hi, trace_lo, listed_lo, listed_hi, valid, peval,
    Window, FixedEnclosure, WSCALE, w_lo, w_hi, listed_lo_n, listed_hi_n

const Q = Rational{BigInt}

"`SectorScheme.ion.coeff`: Z = I + 2O + 3N, Z(P) = I + 2O − N, Z(C) = I − O."
const COEFF = ((1, 2, 3), (1, 2, -1), (1, -1, 0))
"`SectorScheme.ion.inv`, entry by entry as in Lean."
const INV = ((Q(1, 12), Q(3, 12), Q(8, 12)), (Q(1, 12), Q(3, 12), Q(-4, 12)),
    (Q(1, 4), Q(-1, 4), Q(0)))

# ------------------------------------------------------------------------------ exponential
"`BoundaryThermal.taylorQ`."
taylor(y::Q, N) = sum(y^j / factorial(big(j)) for j in 0:N)
"`BoundaryThermal.expLo`: a lower bound of e^y for |y| ≤ 20."
taylor_lo(y::Q) = y >= 0 ? taylor(y, 40) : 1 / (taylor(-y, 40) + (-y)^40 / factorial(big(40)))
"`BoundaryThermal.expHi`: an upper bound of e^y for |y| ≤ 20."
taylor_hi(y::Q) = y >= 0 ? taylor(y, 40) + y^40 / factorial(big(40)) : 1 / taylor(-y, 40)
"`Leaderboard.expLo2`: a lower bound of e^y for |y| ≤ 40."
exp_lo2(y::Q) = max(Q(0), taylor_lo(y / 2))^2
"`Leaderboard.expHi2`: an upper bound of e^y for |y| ≤ 40."
exp_hi2(y::Q) = taylor_hi(y / 2)^2
"`Leaderboard.expLoT`: a lower bound of e^y for y ≤ 40; it is 0 below −40."
exp_lo(y::Q) = y < -40 ? Q(0) : exp_lo2(y)
"`Leaderboard.expHiT`: an upper bound of e^y for y ≤ 40; below −40 it is the bound of e^{−40}."
exp_hi(y::Q) = y < -40 ? exp_hi2(Q(-40)) : exp_hi2(y)

# ------------------------------------------------------------------------------ polynomials
# Coefficient vectors, lowest degree first, as the Lean lists.
function padd(p, q)
    r = zeros(Q, max(length(p), length(q)))
    r[1:length(p)] .+= p
    r[1:length(q)] .+= q
    return r
end
function pmul(p, q)
    r = zeros(Q, length(p) + length(q) - 1)
    for (i, a) in enumerate(p), (j, b) in enumerate(q)
        r[i+j-1] += a * b
    end
    return r
end
monomial(N) = vcat(zeros(Q, N), Q[1])
peval(p, x) = foldr((a, acc) -> a + x * acc, p; init = zero(x))
"`PolynomialFilter.filterPoly`: X^(2a) q²."
filter_poly(a, q) = vcat(zeros(Q, 2a), pmul(q, q))
"`Leaderboard.upperPoly`: X^N + (v² − X²) f."
upper_poly(v, f, N) = padd(monomial(N), pmul(Q[v*v, 0, -1], f))
"`Leaderboard.lowerPoly`: h − X^N."
lower_poly(h, N) = padd(h, -monomial(N))

"`PolynomialFilter.termBound`."
term_bound(a, lo, hi) = a > 0 ? (hi === nothing ? nothing : a * hi) :
                        a < 0 ? (lo === nothing ? nothing : a * lo) : Q(0)

"`PolynomialFilter.pairingBound`; `lo(k)`, `hi(k)` bound the kth moment or are `nothing`."
function pairing_bound(p, lo, hi)
    total = Q(0)
    for (k, a) in enumerate(p)
        t = term_bound(a, lo(k - 1), hi(k - 1))
        t === nothing && return nothing
        total += t
    end
    return total
end

"`CertifiedGaps.linBound`."
function lin_bound(w, lo, hi)
    total = Q(0)
    for k in eachindex(w)
        t = term_bound(Q(w[k]), lo[k], hi[k])
        t === nothing && return nothing
        total += t
    end
    return total
end

"`PolynomialFilter.shift`: the coefficients of p(v + y) in y."
function pshift(v, p)
    r = Q[]
    for a in reverse(p)
        r = isempty(r) ? Q[a] : padd(Q[a], pmul(Q[v, 1], r))
    end
    return r
end
preflect(p) = [isodd(k) ? a : -a for (k, a) in enumerate(p)]
ray_check(p, v, B) = (s = pshift(v, p); B < s[1] && all(>=(0), s[2:end]))
"`PolynomialFilter.CapCheck`: p > B on |x| ≥ v, from the Taylor coefficients at ±v."
cap_check(p, v, B) = ray_check(p, v, B) && ray_check(preflect(p), v, B)

# ------------------------------------------------------------------------------ next length
"""
The data of `Leaderboard.NextLength` for the scheme `ion`: a table of bounds (lo, hi) on the
traces keyed by (g, n) at the lengths `lengths`, the length `next`, and per sector the cap
filter (a, q), the cap, the upper filter and the lower filter.
"""
struct NextLength
    bounds::Dict{Tuple{Int,Int},Tuple{Q,Q}}
    lengths::Vector{Int}
    next::Int
    cap_filter::NTuple{3,Tuple{Int,Vector{Q}}}
    cap::NTuple{3,Q}
    upper::NTuple{3,Tuple{Int,Vector{Q}}}
    lower::NTuple{3,Tuple{Int,Vector{Q}}}
end

"`TraceBounds.centered` as a table of bounds: center ± ε."
centered_table(center, ε::Q) = Dict(k => (c - ε, c + ε) for (k, c) in center)

"The bounds (lo, hi) of the trace with twist g at length n; `nothing` off the table."
centered(C::NextLength, g, n) = n in C.lengths ? C.bounds[(g, n)] : (nothing, nothing)
"`TraceBounds.hiS`."
function sector_hi(C::NextLength, s, n)
    n in C.lengths || return nothing
    return lin_bound(INV[s], [centered(C, g, n)[1] for g in 1:3],
        [centered(C, g, n)[2] for g in 1:3])
end
"`TraceBounds.loS`."
function sector_lo(C::NextLength, s, n)
    n in C.lengths || return nothing
    b = lin_bound(-1 .* INV[s], [centered(C, g, n)[1] for g in 1:3],
        [centered(C, g, n)[2] for g in 1:3])
    return b === nothing ? nothing : -b
end
moments(C::NextLength, s) = (k -> sector_lo(C, s, k), k -> sector_hi(C, s, k))
"The bound B of the cap filter of sector s."
cap_bound(C::NextLength, s) = pairing_bound(filter_poly(C.cap_filter[s]...), moments(C, s)...)
"`NextLength.hiNext`."
next_hi(C::NextLength, s) = pairing_bound(
    upper_poly(C.cap[s], filter_poly(C.upper[s]...), C.next), moments(C, s)...)
"`NextLength.loNext` (every sector has a lower filter here)."
function next_lo(C::NextLength, s)
    b = pairing_bound(lower_poly(filter_poly(C.lower[s]...), C.next), moments(C, s)...)
    return b === nothing ? nothing : -b
end
"`NextLength.traceHi`."
trace_hi(C::NextLength, g) = lin_bound(COEFF[g], [next_lo(C, s) for s in 1:3],
    [next_hi(C, s) for s in 1:3])
"`NextLength.traceLo`."
function trace_lo(C::NextLength, g)
    b = lin_bound(-1 .* COEFF[g], [next_lo(C, s) for s in 1:3], [next_hi(C, s) for s in 1:3])
    return b === nothing ? nothing : -b
end
"`NextLength.Valid` (the scheme `ion` is valid by a Lean theorem)."
function valid(C::NextLength)
    return all(1:3) do s
        B = cap_bound(C, s)
        B !== nothing && cap_check(filter_poly(C.cap_filter[s]...), C.cap[s], B)
    end
end

# ------------------------------------------------------------------------------ tail enclosure
"`Leaderboard.Level`: a window (c − ρ, c + ρ) with m eigenvalues claimed inside."
struct Level
    c::Q
    ρ::Q
    m::Int
end

"`Leaderboard.LevelEnclosure`."
struct LevelEnclosure
    levels::Vector{Level}
    β::Q
    β′::Q
    p::Int
    q::Int
    shift::Q
    U::Q
    T::Q
    lo::Q
    hi::Q
end
arg_lo(C::LevelEnclosure, b, l) = -(b * (l.c + C.shift + l.ρ))
arg_hi(C::LevelEnclosure, b, l) = -(b * (l.c + C.shift - l.ρ))
"`LevelEnclosure.listedLo`."
listed_lo(C::LevelEnclosure, b) = sum(l.m * exp_lo(arg_lo(C, b, l)) for l in C.levels; init = Q(0))
"`LevelEnclosure.listedHi`."
listed_hi(C::LevelEnclosure, b) = sum(l.m * exp_hi(arg_hi(C, b, l)) for l in C.levels; init = Q(0))

"`LevelEnclosure.Valid`."
function valid(C::LevelEnclosure)
    L = C.levels
    return 0 < C.β′ <= C.β && C.q > 0 && C.β * C.q == C.β′ * C.p &&
           all(L[i].ρ + L[j].ρ <= abs(L[i].c - L[j].c)
               for i in eachindex(L) for j in (i+1):length(L)) &&
           all(arg_lo(C, C.β, l) <= 40 && arg_hi(C, C.β, l) <= 40 &&
               arg_lo(C, C.β′, l) <= 40 for l in L) &&
           C.T >= 0 && (C.U - listed_lo(C, C.β′))^C.p <= C.T^C.q &&
           C.lo <= listed_lo(C, C.β) && listed_hi(C, C.β) + C.T <= C.hi
end

# ------------------------------------------------------------------- fixed-point enclosure
"`Leaderboard.wscale`: the scale of the fixed-point weights."
const WSCALE = big(10)^30

"`Leaderboard.loAux`: the Horner form of the Taylor polynomial, every step rounded down."
function lo_aux(p::BigInt, q::BigInt, k::Int, a::BigInt)
    for i in k:-1:1
        a = WSCALE + (p * a) ÷ (q * i)
    end
    return a
end
"`Leaderboard.hiAux`: the same recursion with every step rounded up."
function hi_aux(p::BigInt, q::BigInt, k::Int, a::BigInt)
    for i in k:-1:1
        a = WSCALE + (p * a) ÷ (q * i) + 1
    end
    return a
end
"`Leaderboard.expLoN`: a lower bound of WSCALE e^{∓p/q}."
exp_lo_n(neg::Bool, p::BigInt, q::BigInt) =
    neg ? (40q < p ? big(0) : WSCALE^3 ÷ hi_aux(p, 2q, 40, 2WSCALE)^2) :
    lo_aux(p, 2q, 40, WSCALE)^2 ÷ WSCALE
"`Leaderboard.expHiN`: an upper bound of WSCALE e^{∓p/q} (for p/q ≤ 40 if the sign is +)."
exp_hi_n(neg::Bool, p::BigInt, q::BigInt) =
    neg ? WSCALE^3 ÷ lo_aux(p, 2q, 40, WSCALE)^2 + 1 : hi_aux(p, 2q, 40, 2WSCALE)^2 ÷ WSCALE + 1
"`Leaderboard.wLo`: a lower bound of WSCALE e^{−(bn/bd)(e/S)}."
w_lo(bn, bd, S, e) = exp_lo_n(e >= 0, big(bn) * abs(big(e)), big(bd) * big(S))
"`Leaderboard.wHi`: an upper bound of WSCALE e^{−(bn/bd)(e/S)}."
w_hi(bn, bd, S, e) = exp_hi_n(e >= 0, big(bn) * abs(big(e)), big(bd) * big(S))

"`Leaderboard.Window`: the open window (lo/S, hi/S) with m eigenvalues claimed inside."
struct Window
    lo::BigInt
    hi::BigInt
    m::Int
end

"`Leaderboard.FixedEnclosure`: β = bn/bd, β′ = bn′/bd′, β/β′ = p/q, shift in units 1/S."
struct FixedEnclosure
    windows::Vector{Window}
    S::BigInt
    shift::BigInt
    bn::Int
    bd::Int
    bn′::Int
    bd′::Int
    p::Int
    q::Int
    U::Q
    T::Q
    lo::Q
    hi::Q
end
"`FixedEnclosure.listedLoN`."
listed_lo_n(C::FixedEnclosure, bn, bd) =
    sum(w.m * w_lo(bn, bd, C.S, w.hi + C.shift) for w in C.windows; init = big(0))
"`FixedEnclosure.listedHiN`."
listed_hi_n(C::FixedEnclosure, bn, bd) =
    sum(w.m * w_hi(bn, bd, C.S, w.lo + C.shift) for w in C.windows; init = big(0))

"`FixedEnclosure.Valid`."
function valid(C::FixedEnclosure)
    W = C.windows
    return C.S > 0 && C.bd > 0 && C.bd′ > 0 && C.bn′ > 0 && C.q > 0 &&
           C.bn′ * C.bd <= C.bn * C.bd′ && C.bn * C.bd′ * C.q == C.bn′ * C.bd * C.p &&
           all(w.lo <= w.hi for w in W) &&
           all(W[i].hi <= W[i+1].lo for i in 1:length(W)-1) &&
           all(w.lo + C.shift >= 0 || C.bn * abs(w.lo + C.shift) <= 40 * C.bd * C.S for w in W) &&
           C.T >= 0 && (C.U - listed_lo_n(C, C.bn′, C.bd′) // WSCALE)^C.p <= C.T^C.q &&
           C.lo <= listed_lo_n(C, C.bn, C.bd) // WSCALE &&
           listed_hi_n(C, C.bn, C.bd) // WSCALE + C.T <= C.hi
end

end
