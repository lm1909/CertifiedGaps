using Test, IntervalArithmetic
using CertifiedGaps.ExactArithmetic: parse_rational
using CertifiedGaps.Results: read_exact_json, write_result
include(joinpath(@__DIR__, "..", "src", "SpinOnePressure.jl"))
const S = SpinOnePressure
const C = S.Comparison
const B = S.BLBQLiftedSeed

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
    end
end

@testset "pressure comparison and failure modes" begin
    d = read_exact_json(S.CERTIFICATE)
    x, y = parse_rational.(d["thermal_rates"]), parse_rational.(d["spatial_rates"])
    p = B.POINTS[S.POINT]
    orig = read_exact_json(B.certificate_path(S.POINT))
    z = orig["seed"]
    s = B.decode_seed(orig["lifted_seed"], parse_rational(z["eps_s"]),
        parse_rational(z["eps_t"]))
    base = S.base_row((; p, s))
    _, steps = C.propose_steps(Float64.(base), Float64.(x), Float64.(y))
    a = C.verify(base, x, y, steps)
    @test C.verify_seed(a, S.CLAIM)
    @test S.chain_bound() > S.CLAIM
    @test C.LENGTHS[1] == C.START && C.LENGTHS[end] == C.N
    @test all(iseven, C.LENGTHS) && all(>(0), diff(C.LENGTHS))
    @test C.TIMES[1] == C.BASE && all(>(0), diff(C.TIMES))
    # Neither a vanishing cap in the interior nor a circular predecessor is a proof.
    @test_throws ErrorException C.verify(base, x, zero(y), steps)
    @test_throws ErrorException C.verify(base, zero(x), y, steps)
    steps[1, 2] = (1, 2)
    @test_throws ErrorException C.verify(base, x, y, steps)
    @test_throws ErrorException C.verify_seed(a, 1)
    @test_throws ErrorException C.verify_seed(2a, S.CLAIM)

    mktempdir() do dir
        path = joinpath(dir, "bad.json")
        for (field, value) in (("gap_lower_bound", "1"), ("input_sha256", Dict()),
                ("length_grid", ["30"]), ("seed", Dict("n0" => "2")))
            write_result(path, merge(d, Dict(field => value)))
            @test_throws ErrorException S.check(; path)
        end
    end
end
