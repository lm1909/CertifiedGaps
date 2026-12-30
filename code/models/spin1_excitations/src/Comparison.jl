"""
Finite pressure comparison with lower bounds on selected excited weights. See METHOD.md for the
common shift and maximum argument. The search only proposes rates and a path through the grid.
"""
module Comparison

using IntervalArithmetic
using CertifiedGaps.ExactArithmetic: RationalBig as Q

const START = 40
const N = 8210
const SEED = 4104
const BETA = 900
const BASE = Q(29, 2)
const SHIFT = Q(14014839, 10^7)
const DEFECTS = (Q(3, big(10)^133), Q(6, big(10)^133))

# Use half units in time and even lengths in space. Include both seed lengths explicitly.
function mesh(a, b, extra...)
    v = [a]
    while last(v) < b
        push!(v, min(b, round(Int, last(v) * 27 // 25)))
    end
    return sort!(unique!([v; extra...]))
end

const LENGTHS = 2 .* mesh(START ÷ 2, N ÷ 2, SEED ÷ 2, SEED)
const TIMES = mesh(Int(2BASE), 3600, 2BETA) .// 2
const M, K = length(LENGTHS), length(TIMES)
const Step = Tuple{Int,Int}

# If an earlier sum is ≤ 1+a and each weight ≤ 1+c, its r-th power sum is at most
# 1+expm1(r log1p(c)) + m (max(0,a-c)/m)^r. Only the time direction uses m=3.
function propose_steps(base, band, x, y)
    steps = fill((0, 0), M, K)
    a = fill(Inf, M, K)
    a[:, 1] = base
    for j in 2:K, i in 1:M
        n, b = LENGTHS[i], Float64(TIMES[j])
        c = expm1(n * b * x[i])
        for h in 1:j-1
            t = Float64(TIMES[h])
            debit = h == 1 ? band[i, 1] : 0.0
            residual = max(0.0, a[i, h] - debit - expm1(n * t * x[i]))
            z = c + 3 * (residual / 3)^(b / t) + (h == 1 ? band[i, j] : 0.0)
            if z < a[i, j]
                a[i, j], steps[i, j] = z, (i, h)
            end
        end
        c = expm1(n * b * y[j])
        c >= a[i, j] && continue
        for h in 1:i-1
            l = LENGTHS[h]
            residual = max(0.0, a[h, j] - expm1(l * b * y[j]))
            z = c + residual^(n / l)
            if z < a[i, j]
                a[i, j], steps[i, j] = z, (h, j)
            end
        end
    end
    return a, steps
end

"Search in binary64 for strict upper bounds on the two lists of pressures."
function search(base, band)
    slack = 1.0001
    x = slack .* log1p.(base) ./ (Float64(BASE) .* LENGTHS)
    x[end] = 0.0
    y = fill(x[end-1], K)
    area = LENGTHS * transpose(Float64.(TIMES))
    for _ in 1:300
        a, _ = propose_steps(base, band, x, y)
        rates = slack .* log1p.(a) ./ area
        xx = min.(x, vec(minimum(rates; dims = 2)))
        yy = min.(y, vec(minimum(rates; dims = 1)))
        xx == x && yy == y && return Q.(x), Q.(y)
        x, y = xx, yy
    end
    error("no comparison profile found")
end

ball(x) = interval(BigFloat, x)
offset(rate, n, t) = expm1(ball(rate) * n * ball(t))

# Enclose the remainder using the lower endpoint of the cap in the subtraction.
function tail(a, c, r, m)
    u = max(zero(BigFloat), sup(ball(a) - c))
    iszero(u) && return ball(0)
    return m * exp(ball(r) * log(ball(u) / m))
end

"Verify the proposed power-sum estimates, including strict comparison in each direction."
function verify(base, band, x, y, steps)
    length(x) == M && length(y) == K && length(base) == M || error("wrong grid dimensions")
    all(>=(0), x) && all(>=(0), y) && x[end] == 0 || error("invalid pressure caps")
    all(>=(0), base) || error("invalid base row")
    size(band) == (M, K) || error("invalid band table")
    for i in 1:M
        # The proof of the direct time step uses g ≥ d ≥ d*S/4, where d is
        # the unknown rescaling of the base trace and g its ground weight.
        iszero(sup(band[i, 1])) || base[i] <= 3 || error("base mass above four")
    end
    a = zeros(BigFloat, M, K)
    a[:, 1] = base
    for j in 2:K, i in 1:M
        n, b = LENGTHS[i], TIMES[j]
        h, k = steps[i, j]
        if h == i && 1 <= k < j
            rate, r, m = x[i], b / TIMES[k], 3
        elseif k == j && 1 <= h < i
            rate, r, m = y[j], n // LENGTHS[h], 1
        else
            error("invalid predecessor at ($n,$b)")
        end
        c = offset(rate, LENGTHS[h], TIMES[k])
        # On the first time step subtract guaranteed weights of paired momenta.
        # The same virtual weights raised to r must be added back at the new time.
        k == 1 && (c += band[i, 1])
        extra = k == 1 ? band[i, j] : ball(0)
        a[i, j] = sup(offset(rate, n, b) + tail(a[h, k], c, r, m) + extra)
    end
    # After removing a hypothetical common excess, every pressure attaining it would
    # have to lie strictly below its own cap. The last thermal cap is exact by definition.
    for i in 1:M-1
        any(j -> a[i, j] < inf(offset(x[i], LENGTHS[i], TIMES[j])), 1:K) ||
            error("thermal comparison fails at length $(LENGTHS[i])")
    end
    for j in 1:K
        any(i -> a[i, j] < inf(offset(y[j], LENGTHS[i], TIMES[j])), 1:M) ||
            error("spatial comparison fails at inverse temperature $(TIMES[j])")
    end
    return a
end

"Check both purities and interpolate through all even lengths from START to the seed."
function verify_seed(a, target)
    k = only(findall(==(BETA), TIMES))
    for (n, d) in zip((SEED, 2SEED), DEFECTS)
        i = only(findall(==(n), LENGTHS))
        sup(2 * ball(a[i, k])) <= d || error("insufficient purity at length $n")
    end
    for i in 1:M-1
        l, h = LENGTHS[i], LENGTHS[i+1]
        l == SEED && break
        # Power-sum monotonicity on [l,h] and the three weights at the gap.
        ok = any(1:K) do j
            r = expm1(ball(h // l) * log1p(ball(a[i, j])))
            sup(r * exp(ball(target) * ball(TIMES[j]))) < 3
        end
        ok || error("interpolation fails on [$l,$h]")
    end
    return true
end

end
