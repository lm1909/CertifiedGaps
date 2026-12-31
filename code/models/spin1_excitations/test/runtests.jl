using Test, IntervalArithmetic
using CertifiedGaps.ExactArithmetic: parse_rational
using CertifiedGaps.Results: read_exact_json, write_result
include(joinpath(@__DIR__, "..", "src", "SpinOneExcitations.jl"))
const S = SpinOneExcitations
const C = S.Comparison
const B = S.BLBQLiftedSeed
const Q = S.Q
const M = S.Momenta
include("momenta.jl")
include("spatial.jl")

@testset "power sums with an excited multiplet" begin
    # Exhaust both sides of the minimum of c^r + (X-c)^r / m^(r-1), including
    # weights below one after the common shift and a cap above the entire sum.
    for m in (1, 3), r in (3//2, 2//1, 5//2), g in 1:8, u in 1:g, v in 0:u, d in (0, 2, 8)
        c = max(1, g // 4) + d // 4
        weights = [g // 4; fill(u // 4, m); v // 4]
        a = max(0, sum(weights) - 1)
        z = C.ball(c)
        bound = exp(C.ball(r) * log(z)) + C.tail(a, z - 1, r, m)
        actual = sum(exp(C.ball(r) * log(C.ball(w))) for w in weights if w > 0)
        @test inf(actual) <= sup(bound)
    end
end

@testset "spin-1 rings of two and four sites" begin
    # H₂ counts the bond twice. H₄ couples the total spins of the two sublattices.
    c = S.Couplings(0 // 1)
    for (n, e, gap) in ((2, -4, 2), (4, -6, 1))
        g = S.short_ring_gap(c, n)
        @test e <= g.E0_hi <= e + 1//10^7
        @test gap - 1//10^7 <= g.gap_lo <= gap
        l = B.TwistedRings.full_levels(n, c, 1)
        @test sum(b.multiplicity * count(x -> abs(x - e - gap) < 1e-8, b.center)
            for b in l) == 3
        # The three reserved states must be at pi for the momentum accounting.
        @test all(b -> b.m == n ÷ 2 || all(x -> abs(x - e - gap) > 1e-8, b.center), l)
    end
end

@testset "guaranteed excited weights under a common shift" begin
    # Compare against a literal list of weights, including excess mass in
    # each of two states distinct from the three reserved at the gap.
    for r in (3//2, 2//1, 5//2), u in 1:5, w in 0:u, b in 0:w,
            d in (1//4, 1//1), cap in (1//1, 7//6, 2//1)
        s = 1 + (3u + 2w) // 10
        weights = d .* [1; fill(u // 10, 3); fill(w // 10, 2)]
        exact = sum(C.ball(x)^r for x in weights)
        credit = 2 * C.ball(b // 10)
        bound = C.ball(cap)^r + C.tail(s - 1, C.ball(cap - 1) + credit, r, 3) +
            2 * C.ball(b // 10)^r
        @test inf(exact) <= sup(bound)
    end
    # Exact equality at the boundary g = d*S/4, and with a nontrivial
    # subtraction that leaves exactly three excited weights to lift.
    for (g, u, b) in ((1, 1, 0), (1, 1//2, 3//8), (3//2, 1//2, 1//4))
        s = g + 3u + 2b
        z = C.ball(g - 1) + 2 * C.ball(b)
        lifted = C.ball(g)^2 + C.tail(s - 1, z, 2, 3) + 2 * C.ball(b)^2
        exact = g^2 + 3u^2 + 2b^2
        @test inf(lifted) <= exact <= sup(lifted)
        @test radius(lifted) < 1e-50
    end
end

@testset "pressure comparison and failure modes" begin
    d = read_exact_json(S.CERTIFICATE)
    x, y = parse_rational.(d["thermal_rates"]), parse_rational.(d["spatial_rates"])
    @test C.LENGTHS[1] == C.START && C.LENGTHS[end] == C.N
    @test all(iseven, C.LENGTHS) && all(>(0), diff(C.LENGTHS))
    @test C.TIMES[1] == C.BASE && all(>(0), diff(C.TIMES))
    base = fill(BigFloat(0), C.M)
    band = fill(C.ball(0), C.M, C.K)
    _, steps = C.propose_steps(Float64.(base), zeros(C.M, C.K), Float64.(x), Float64.(y))
    @test_throws ErrorException C.verify(base, band, x, zero(y), steps)
    @test_throws ErrorException C.verify(base, band, zero(x), y, steps)
    steps[1, 2] = (1, 2)
    @test_throws ErrorException C.verify(base, band, x, y, steps)
    base[1] = 4
    band[1, 1] = C.ball(1//10)
    @test_throws ErrorException C.verify(base, band, x, y, steps)
    @test_throws ErrorException C.verify_seed(ones(BigFloat, C.M, C.K), S.CLAIM)
    @test S.chain_bound() > S.CLAIM

    mktempdir() do dir
        path = joinpath(dir, "bad.json")
        for (field, value) in (("gap_lower_bound", "1"), ("input_sha256", Dict()),
                ("length_grid", ["30"]), ("seed", Dict("n0" => "2")))
            write_result(path, merge(d, Dict(field => value)))
            @test_throws ErrorException S.check(; path)
        end
        a = read_exact_json(M.PATH)
        a["A"][1] = "1" # diagonal entry carrying physical magnetization +1
        write_result(path, a)
        @test_throws ErrorException M.read_trial(path)
        v = read_exact_json(S.Sixteen.PATH)
        v[1][1]["radius"] = "-1"
        write_result(path, v)
        @test_throws ErrorException S.Sixteen.read_levels(path)
    end
end
