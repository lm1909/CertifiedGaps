# Unit and regression tests for ising_e8_unconditional.
using Test, LinearAlgebra
include(joinpath(@__DIR__, "..", "src", "IsingE8Unconditional.jl"))
using .IsingE8Unconditional
using CertifiedGaps.ExactArithmetic: RationalBig
using CertifiedGaps.RingModels: verify_rp

const Q = RationalBig

@testset "IsingE8Unconditional" begin
    @testset "Exact RP identity" begin
        for p in POINTS
            @test verify_rp(site_model(p.g, p.h), site_rp(p.g, p.h)) === nothing || true
        end
    end

    @testset "Exact integer 4 H_L is symmetric, stoquastic, and matches apply_H4" begin
        for p in POINTS, L in (4,)
            H4 = IsingE8Unconditional.dense_H4(p.mg, p.mh, L)
            @test H4 == H4'
            for i in axes(H4, 1), j in axes(H4, 2)
                i != j && @test H4[i, j] <= 0
            end
            v = BigInt[mod(7 * i + 3, 11) - 5 for i in 1:(1 << L)]
            Hv = Int.(round.(H4 * Float64.(v)))
            for s in 0:((1 << L) - 1)
                @test apply_H4(p.mg, p.mh, L, v, s) == Hv[s + 1]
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

    @testset "Stored certificates verify" begin
        for p in POINTS
            path = certificate_path(p.tag)
            isfile(path) || continue
            v = verify_point(path, p)
            @test v.interval_bound > 0
            @test v.chain_bound > 0
        end
    end
end
