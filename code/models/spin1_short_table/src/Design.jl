"""
    Design

Floating-point proposals for the rational data: table centers, filters, caps, eigenvalue
windows and tail bounds. Nothing here is trusted; `Rules` accepts or rejects the result in
exact arithmetic, and the Lean kernel checks the same conditions again.
"""
module Design

using LinearAlgebra
using ..Rules

export propose_next, propose_enclosure, clusters, round_to, round_up

round_to(x, digits) = Q(round(BigInt, big(x) * big(10)^digits), big(10)^digits)
round_up(x::Q, digits) = Q(cld(numerator(x) * big(10)^digits, denominator(x)), big(10)^digits)

"""
    propose_next(center, lengths, ε, next) -> NextLength

Filters for the sectors I, O, N. The cap filter x⁴(c₂x² + c₀)² follows the Christoffel
direction of the moment matrix; the upper filter x⁴(x² + t)² and the lower filter x⁶(x² + u)²
minimize the float bounds. The cap is the smallest multiple of 10⁻⁶ that `cap_check` accepts.
"""
function propose_next(center::Dict{Tuple{Int,Int},Q}, lengths, ε::Q, next::Int)
    lengths == [4, 6, 8] && next == 10 || error("the filters are laid out for 4, 6, 8 → 10")
    S(s, n) = sum(Float64(INV[s][g]) * Float64(center[(g, n)]) for g in 1:3)
    draft = NextLength(center, lengths, ε, next, ntuple(_ -> (2, Q[0, 0, 1]), 3),
        ntuple(_ -> Q(1), 3), ntuple(_ -> (2, Q[0, 0, 1]), 3), ntuple(_ -> (3, Q[0, 0, 1]), 3))
    design = map(1:3) do s
        H = [S(s, 4 + i + j) for i in (2, 0), j in (2, 0)]
        Hi = inv(H)
        christoffel(v) = v^4 * dot([v^2, 1.0], Hi * [v^2, 1.0])
        # The last crossing of 1 from above: the function is not monotone between eigenvalues.
        hi = 4.0
        while hi > 0.002 && christoffel(hi - 0.001) > 1
            hi -= 0.001
        end
        lo = hi - 0.001
        for _ in 1:60
            mid = (lo + hi) / 2
            christoffel(mid) <= 1 ? (lo = mid) : (hi = mid)
        end
        c = Hi * [hi^2, 1.0]
        capq = Q[round_to(c[2] / c[1], 8), 0, 1]
        B = pairing_bound(filter_poly(2, capq), k -> sector_lo(draft, s, k),
            k -> sector_hi(draft, s, k))
        v = round_up(Q(hi), 6)
        for _ in 1:100_000
            cap_check(filter_poly(2, capq), v, B) && break
            v += Q(1, 10^6)
        end
        cap_check(filter_poly(2, capq), v, B) || error("no cap for sector $s")
        vf = Float64(v)
        known(k) = k == next ? 0.0 : S(s, k)
        M = [vf^2 * known(4 + i + j) - known(6 + i + j) for i in (2, 0), j in (2, 0)]
        t = round_to(-M[2, 1] / M[2, 2], 8)
        u = round_to(-S(s, 8) / S(s, 6), 8)
        (; capq, v, t, u)
    end
    return NextLength(center, lengths, ε, next, ntuple(s -> (2, design[s].capq), 3),
        ntuple(s -> design[s].v, 3), ntuple(s -> (2, Q[design[s].t, 0, 1]), 3),
        ntuple(s -> (3, Q[design[s].u, 0, 1]), 3))
end

"Clusters (lowest, highest, multiplicity) of sorted energies closer than `tol`."
function clusters(E::Vector{Float64}; tol = 1e-7)
    out = Tuple{Float64,Float64,Int}[]
    i = 1
    while i <= length(E)
        j = i
        while j < length(E) && E[j+1] - E[j] < tol
            j += 1
        end
        push!(out, (E[i], E[j], j - i + 1))
        i = j + 1
    end
    return out
end

"""
    propose_enclosure(E, β, β′, p, q, shift, U, lo, hi; budget) -> LevelEnclosure

The fewest low clusters of the sorted energies `E` for which `Rules.valid` holds. Each window
gets a radius that spends an equal share of `budget` at β, at most 10⁻⁴ and a fifth of the gap to
its neighbors, and at least 10⁻⁹ beyond the spread of its cluster.
"""
function propose_enclosure(E::Vector{Float64}, β::Q, β′::Q, p, q, shift::Q, U::Q, lo::Q, hi::Q;
    budget = 2.5e-6, most = 200)
    cl = clusters(E)
    for K in 1:min(most, length(cl))
        levels = map(1:K) do k
            a, b, m = cl[k]
            w = exp(-Float64(β) * ((a + b) / 2 + Float64(shift)))
            ρ = min(1e-4, budget / K / (2 * Float64(β) * m * w))
            k > 1 && (ρ = min(ρ, (a - cl[k-1][2]) / 5))
            k < length(cl) && (ρ = min(ρ, (cl[k+1][1] - b) / 5))
            ρ = max(ρ, 1e-9) + (b - a) / 2
            Level(round_to((a + b) / 2, 10), Q(floor(BigInt, big(ρ) * big(10)^10), big(10)^10), m)
        end
        draft = LevelEnclosure(levels, β, β′, p, q, shift, U, Q(0), lo, hi)
        D = U - listed_lo(draft, β′)
        D >= 0 || error("the bound U lies below the listed weight")
        T = round_up(Q(BigFloat(Float64(D))^(p / q) * (1 + 1e-9)), 12) + Q(1, big(10)^12)
        C = LevelEnclosure(levels, β, β′, p, q, shift, U, T, lo, hi)
        valid(C) && return C
    end
    error("no number of windows up to $most gives a valid enclosure")
end

end
