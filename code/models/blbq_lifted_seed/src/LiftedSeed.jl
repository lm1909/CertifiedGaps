"""
    LiftedSeed

The seed defects at (n₀, β) = (2k, (l/j)β₀) from a table of twisted traces at β₀, with k = qr.
The conditions checked here are those of `CertifiedGaps.LiftedSeed.Valid` in
`code/lean/CertifiedGaps/Seed/LiftedSeed.lean` (OpenAI's Proposition 5.4 in generic form), where
`LiftedSeed.purities` proves the two purities from them, from the table, and from one eigenvalue
of H_{4k} below −4kκ. All arithmetic is in exact rationals; floating point only proposes data.
"""
module LiftedSeed

using ..TraceTable: Q, MULTIPLICITY, filter_poly, pairing_upper, cap_valid, best_cap, round_up_to,
    round_down_to

export propose_filters, build_seed, check_seed

const GRID = 12                            # decimals of the proposed data

sector_mass(mass, full, r) = mass <= full ? mass^r : full^r + (mass - full)^r
"(Σ_s mult_s S_{qr′}, I_{qr′} + 2 O_{qr′}) bounded by the capped masses."
function mass_bounds(mass, cap, q, r)
    b = ntuple(s -> sector_mass(mass[s], cap[s]^q, r), 3)
    return sum(MULTIPLICITY .* b), b[1] + 2b[2]
end

# The signatures keep floating point out of these conditions.
polygon(D::Q, t::Q, x::Q, y::Q) = x^2 + y^2 / 2 + (D - t - x - y)^2 / 3
rest_bound(D::Q, τ::Q, τ₀::Q, t::Q) = max(polygon(D, t, Q(0), Q(0)), polygon(D, t, τ - t, Q(0)),
    polygon(D, t, τ - t, τ₀ - τ), polygon(D, t, Q(0), τ₀ - t))

"Smallest x on the grid with x^j > y, for a rational y > 0."
function root_above(y::Q, j)
    x = round_up_to(Q(BigFloat(y)^(1 / big(j))), GRID)
    while x^j <= y
        x += Q(1, big(10)^GRID)
    end
    return x
end

"The best filters of the three sectors from all lengths of the table."
function propose_filters(table)
    nmax = maximum(keys(table))
    return ntuple(s -> best_cap(Dict(n => t[s] for (n, t) in table), nmax), 3)
end

"""
    build_seed(table, filters; q, r, j, l) -> NamedTuple of rationals

Propose the seed data from `table[n][s]` = bounds on the sector moments at β₀ for the even
lengths n, by the formulas of the Lean file. `check_seed` decides validity.
"""
function build_seed(table, filters; q, r, j, l)
    cap = map(f -> f.v, filters)
    mass = ntuple(s -> round_up_to(table[q][s][2], GRID), 3)
    M, T = mass_bounds(mass, cap, q, r)
    D, E = root_above(M^l, j), root_above(T^l, j)
    τ, τ₀ = round_up_to((D + 11E) / 12, GRID), round_up_to((D + 3E) / 4, GRID)
    ulp = Q(1, big(10)^GRID)
    t = round_down_to(Q(1 / cbrt(BigFloat(D))), GRID) - ulp
    t0, steps = t, Q[]
    for _ in 1:30
        R = rest_bound(D, τ, τ₀, t)
        R < 1 || break
        next = round_down_to(Q((1 - BigFloat(R)^2)^(1 / big(4))), GRID) - ulp
        next <= t + 10ulp && break
        push!(steps, next)
        t = next
    end
    ρ = 1 + rest_bound(D, τ, τ₀, t) / t^2
    Rq = root_above((mass_bounds(mass, cap, q, 4r)[1] - 1)^l, j)
    return (; filters, cap, mass, q, r, j, l, D, E, τ, τ₀, t0, steps, Rq,
        εs = round_up_to(1 - 1 / ρ^2, GRID), εt = round_up_to(1 - 1 / (1 + Rq)^2, GRID))
end

"Check every condition of the Lean `LiftedSeed.Valid`; returns the list of violated ones."
function check_seed(table, S)
    exact(x::Q) = true
    exact(x::Integer) = true
    exact(x::Union{Tuple,AbstractVector}) = all(exact, x)
    exact(x::NamedTuple) = all(exact, values(x))
    exact(x) = false
    exact(S) && all(exact, values(table)) || error("the seed data are not exact rationals")
    failed = String[]
    need(c, name) = c || push!(failed, name)
    for s in 1:3
        f = S.filters[s]
        p = filter_poly(f.a, f.q)
        moments = Dict(n => t[s] for (n, t) in table)
        need(cap_valid(p, S.cap[s], pairing_upper(p, moments)), "filter $s")
        need(table[S.q][s][2] <= S.mass[s], "mass $s")
        need(0 <= S.mass[s] <= 2 * S.cap[s]^S.q, "one bar $s")
    end
    need(iseven(S.q) && S.r >= 1 && 1 <= S.j <= S.l && all(>=(2), keys(table)), "shape")
    M, T = mass_bounds(S.mass, S.cap, S.q, S.r)
    need(S.D >= 0 && S.E >= 0 && M^S.l < S.D^S.j && T^S.l < S.E^S.j, "lift")
    need((S.D + 11S.E) / 12 <= S.τ && (S.D + 3S.E) / 4 <= S.τ₀, "sector inversion")
    need(S.t0 >= 0 && S.D <= 2S.t0 && S.D * S.t0^3 < 1, "dominance")
    t = S.t0
    for next in S.steps
        need(next^4 + rest_bound(S.D, S.τ, S.τ₀, t)^2 < 1, "bootstrap")
        t = next
    end
    need(t > 0 && S.εs <= 1 && (1 - S.εs) * (1 + rest_bound(S.D, S.τ, S.τ₀, t) / t^2)^2 <= 1,
        "spatial defect")
    need(S.Rq >= 0 && (mass_bounds(S.mass, S.cap, S.q, 4S.r)[1] - 1)^S.l < S.Rq^S.j, "thermal")
    need(S.εt <= 1 && (1 - S.εt) * (1 + S.Rq)^2 <= 1, "thermal defect")
    return failed
end

end
