# Fast unit and regression tests for the Z₆ quantum clock chain.
#
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia \
#         code/models/clock6/test/runtests.jl
using Test, LinearAlgebra
using IntervalArithmetic: sup
include(joinpath(@__DIR__, "..", "src", "Clock6.jl"))
include(joinpath(@__DIR__, "..", "src", "RitzSeeds.jl"))
using .Clock6, .RitzSeeds
using CertifiedGaps.RingModels: verify_rp, isreal_model
using CertifiedGaps.VerifiedSpectra: ring_blocks, verified_ring_spectrum, log_partition_enclosure
using CertifiedGaps.RitzBounds: partial_ring_spectrum, log_partition_lower
using CertifiedGaps.GapCertificates: coupled_seed_bounds

BLAS.set_num_threads(1)

@testset "Z6 quantum clock chain" begin
    @testset "Exact Q(ω) DFT frame identity and reflection positivity" begin
        @test verify_dft_frame()
        for g in (23 // 4, 6 // 1, 8 // 1, 12 // 1)
            m = clock6(g)
            @test isreal_model(m)
            @test verify_rp(m, clock6_rp(m))
        end
    end

    @testset "Fourier blocks match physical Z-basis Hamiltonian (L = 2, 4)" begin
        for g in (23 // 4, 8 // 1)
            m = clock6(g)
            for L in (2, 4)
                spec = verified_ring_spectrum(m, L)
                @test sum(b.multiplicity * length(b.centers) for b in spec) == 6^L
                rot_vals = Float64[]
                for b in spec
                    for _ in 1:b.multiplicity
                        append!(rot_vals, b.centers)
                    end
                end
                sort!(rot_vals)
                phys_vals = eigvals(Symmetric(physical_hamiltonian(g, L)))
                @test maximum(abs.(rot_vals .- phys_vals)) < 1e-11
            end
        end
    end

    @testset "All blocks are real symmetric and sum to 6^L" begin
        m = clock6(8 // 1)
        for L in (2, 4, 6)
            tot = 0
            all_real = true
            ring_blocks(m, L; exact = false, sparse = true) do M, _, mult, _
                tot += size(M, 1) * mult
                all_real &= (eltype(M) <: Real)
            end
            @test tot == 6^L
            @test all_real
        end
    end

    @testset "Coupled Ritz bounds enclose exact partition function (L = 2, 4)" begin
        m = clock6(8 // 1)
        s2 = verified_ring_spectrum(m, 2)
        s4 = verified_ring_spectrum(m, 4)
        p4 = partial_ring_spectrum(m, 4; howmany = _ -> 8, dense_max = 100, tol = 1e-8)
        for β in (1 // 2, 1 // 1)
            lz_exact = log_partition_enclosure(s4, β)
            lo_ritz = log_partition_lower(p4, β)
            @test lo_ritz <= sup(lz_exact)
            sd = coupled_seed_bounds(m, 2, β; small = s2, large = p4)
            @test sd.eps_s >= 0 && sd.eps_t >= 0
        end
    end

    @testset "Finite bridge encloses L = 2 gap" begin
        for g in (23 // 4, 8 // 1, 12 // 1)
            br = finite_bridge(g)
            @test length(br) == 1 && br[1]["L"] == 2
            lo = parse(Rational{BigInt}, br[1]["gap_lower"])
            hi = parse(Rational{BigInt}, br[1]["gap_upper"])
            vals = eigvals(Symmetric(physical_hamiltonian(g, 2)))
            gap = vals[2] - vals[1]
            @test Float64(lo) <= gap + 1e-12
            @test gap <= Float64(hi) + 1e-12
        end
    end
end
