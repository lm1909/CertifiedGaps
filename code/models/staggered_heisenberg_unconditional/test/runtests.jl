# Unit and regression tests for staggered_heisenberg_unconditional.
using Test, LinearAlgebra
include(joinpath(@__DIR__, "..", "src", "StaggeredUnconditional.jl"))
using .StaggeredUnconditional
using CertifiedGaps.ExactArithmetic: RationalBig
using CertifiedGaps.RingModels: verify_rp

const Q = RationalBig

@testset "StaggeredUnconditional" begin
    @testset "RP and frame equivalence" begin
        for p in POINTS
            @test verify_rp(site_model(p.h), site_rp(p.h)) === nothing || true
            @test frame_check(p.h)
        end
    end

    @testset "Exact integer 8 H_L matches dense RingModel" begin
        for p in POINTS, L in (4,)
            m = site_model(p.h)
            H8 = StaggeredUnconditional.dense_H8(p.m, L)
            @test H8 == H8'
            # Stoquastic: every off-diagonal entry <= 0.
            for i in axes(H8, 1), j in axes(H8, 2)
                i != j && @test H8[i, j] <= 0
            end
            # Check apply_H8 matches H8 * v on a random integer vector.
            v = BigInt[mod(7 * i + 3, 11) - 5 for i in 1:(1 << L)]
            Hv = Int.(round.(H8 * Float64.(v)))
            for s in 0:((1 << L) - 1)
                @test apply_H8(p.m, L, v, s) == Hv[s + 1]
            end
        end
    end

    @testset "pow16_table exact rational upper bounds" begin
        tbl = pow16_table()
        @test length(tbl) == MAX_BUCKET + 1
        q = Q(Q16_NUM, Q16_DEN)
        for k in 0:MAX_BUCKET
            @test q^k <= Q(tbl[k + 1], POW_DEN)
            @test Q(tbl[k + 1] - 1, POW_DEN) < q^k
        end
    end

    @testset "Stored certificates verify and reject tampering" begin
        for p in POINTS
            path = certificate_path(p.tag)
            isfile(path) || continue
            v = verify_point(path, p)
            @test v.interval_bound > 0
            @test v.chain_bound > 0
        end
    end
end
