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

round_to(x, digits) = Q(round(BigInt, BigFloat(x) * big(10)^digits), big(10)^digits)
round_up(x::Q, digits) = Q(cld(numerator(x) * big(10)^digits, denominator(x)), big(10)^digits)

"""
    propose_next(bounds, lengths, next; digits = 12) -> NextLength

Filters for the sectors I, O, N from the table `bounds[(g, n)]` = (lo, hi) at the even lengths
4, 6, …, m, for the length `next` = m + 2. The cap filter x⁴q(x)² follows the Christoffel
direction of the moment matrix (both parities of q are tried); the upper filter x⁴q(x)² and the
lower filter x⁶q(x)², with q monic of degree (m − 4)/2, minimize the float bounds. The cap is
the smallest multiple of 10⁻⁸ that `cap_check` accepts. All proposals are computed in
`BigFloat`: the moment matrices are ill conditioned.
"""
function propose_next(bounds::Dict{Tuple{Int,Int},Tuple{Q,Q}}, lengths, next::Int; digits = 12)
    m = next - 2
    lengths == collect(4:2:m) || error("the table must have the lengths 4, 6, …, $m")
    mid(g, n) = (b = bounds[(g, n)]; BigFloat(b[1] + b[2]) / 2)
    S(s, n) = sum(BigFloat(INV[s][g]) * mid(g, n) for g in 1:3)
    unit = (2, Q[1])
    draft = NextLength(bounds, lengths, next, (unit, unit, unit), (Q(1), Q(1), Q(1)),
        (unit, unit, unit), (unit, unit, unit))
    top = (m - 4) ÷ 2
    design = map(1:3) do s
        lo, hi = k -> sector_lo(draft, s, k), k -> sector_hi(draft, s, k)
        best = nothing
        for start in (top, top - 1)
            start < 0 && continue
            e = collect((start%2):2:start)
            Hi = inv([S(s, 4 + i + j) for i in e, j in e])
            christoffel(v) = (w = [v^i for i in e]; v^4 * dot(w, Hi * w))
            # The last crossing of 1 from above: the function is not monotone between eigenvalues.
            b = big"4.0"
            while b > 0.002 && christoffel(b - big"0.001") > 1
                b -= big"0.001"
            end
            a = b - big"0.001"
            for _ in 1:60
                c = (a + b) / 2
                christoffel(c) <= 1 ? (a = c) : (b = c)
            end
            w = Hi * [b^i for i in e]
            q = zeros(Q, start + 1)
            for (i, c) in zip(e, w)
                q[i+1] = round_to(c / w[end], digits)
            end
            p = filter_poly(2, q)
            B = pairing_bound(p, lo, hi)
            B === nothing && continue
            v = round_up(Q(b), 8)
            step = Q(1, 10^8)
            tries = 0
            while !cap_check(p, v, B) && tries < 60
                v += step
                step *= 2
                tries += 1
            end
            cap_check(p, v, B) || continue
            bad = round_up(Q(b), 8) - Q(1, 10^8)
            while v - bad > Q(1, 10^8)
                c = round_up((v + bad) / 2, 8)
                c == v && break
                cap_check(p, c, B) ? (v = c) : (bad = c)
            end
            (best === nothing || v < best.v) && (best = (; q, v))
        end
        best === nothing && error("no cap for sector $s")
        V = BigFloat(best.v)
        known(k) = k == next ? big(0.0) : S(s, k)
        e = collect(top:-2:0)
        function monic(form)
            M = [form(i, j) for i in e, j in e]
            q = zeros(Q, top + 1)
            q[top+1] = 1
            if length(e) > 1
                c = -(M[2:end, 2:end] \ M[2:end, 1])
                for (i, x) in zip(e[2:end], c)
                    q[i+1] = round_to(x, digits)
                end
            end
            return q
        end
        (; capq = best.q, v = best.v,
            up = monic((i, j) -> V^2 * known(4 + i + j) - known(6 + i + j)),
            low = monic((i, j) -> known(6 + i + j)))
    end
    return NextLength(bounds, lengths, next, ntuple(s -> (2, design[s].capq), 3),
        ntuple(s -> design[s].v, 3), ntuple(s -> (2, design[s].up), 3),
        ntuple(s -> (3, design[s].low), 3))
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
