# Fast unit and regression tests for the spin-1 quantum Blume–Capel chain.
#
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia \
#         code/models/blume_capel/test/runtests.jl
using Test, LinearAlgebra
using IntervalArithmetic: sup
include(joinpath(@__DIR__, "..", "src", "BlumeCapel.jl"))
include(joinpath(@__DIR__, "..", "src", "RitzSeeds.jl"))
using .BlumeCapel, .RitzSeeds
using CertifiedGaps.RingModels: verify_rp, isreal_model
using CertifiedGaps.VerifiedSpectra: ring_blocks, verified_ring_spectrum,
    spectral_gap_enclosure, log_partition_enclosure
using CertifiedGaps.RitzBounds: partial_ring_spectrum, log_partition_lower
using CertifiedGaps.GapCertificates: coupled_seed_bounds

BLAS.set_num_threads(1)

@testset "Quantum Blume-Capel chain" begin
    @testset "Exact Q(√2) frame change and reflection positivity" begin
        @test verify_frame_change()
        for (D, g) in ((0 // 1, 2 // 1), (1 // 1, 1 // 2), (3 // 2, 1 // 4), (-1 // 2, 3 // 1))
            m = blume_capel(D, g)
            @test isreal_model(m)
            @test verify_rp(m, blume_capel_rp(m))
        end
    end

    @testset "Rotated blocks match independent physical Hamiltonian (L = 2, 4, 6)" begin
        for (D, g) in ((0 // 1, 5 // 2), (1 // 1, 1 // 2), (3 // 2, 1 // 4))
            m = blume_capel(D, g)
            for L in (2, 4, 6)
                spec = verified_ring_spectrum(m, L)
                @test sum(b.multiplicity * length(b.centers) for b in spec) == 3^L
                rot_vals = Float64[]
                for b in spec
                    for _ in 1:b.multiplicity
                        append!(rot_vals, b.centers)
                    end
                end
                sort!(rot_vals)
                phys_vals = eigvals(Symmetric(physical_hamiltonian(D, g, L)))
                @test maximum(abs.(rot_vals .- phys_vals)) < 1e-11
            end
        end
    end

    @testset "All blocks are real symmetric and sum to 3^L" begin
        m = blume_capel(1 // 1, 1 // 1)
        for L in (2, 4, 6, 8)
            tot = 0
            all_real = true
            ring_blocks(m, L; exact = false, sparse = true) do M, _, mult, _
                tot += size(M, 1) * mult
                all_real &= (eltype(M) <: Real)
            end
            @test tot == 3^L
            @test all_real
        end
    end

    @testset "Coupled Ritz bounds enclose exact partition function (L = 4, 8)" begin
        m = blume_capel(1 // 1, 3 // 2)
        s4 = verified_ring_spectrum(m, 4)
        s8 = verified_ring_spectrum(m, 8)
        p8 = partial_ring_spectrum(m, 8; howmany = _ -> 8, dense_max = 100, tol = 1e-8)
        for β in (2 // 1, 4 // 1)
            lz_exact = log_partition_enclosure(s8, β)
            lo_ritz = log_partition_lower(p8, β)
            @test lo_ritz <= sup(lz_exact)
            sd = coupled_seed_bounds(m, 4, β; small = s4, large = p8)
            @test sd.eps_s >= 0 && sd.eps_t >= 0
        end
    end

    @testset "Finite bridge encloses L = 4 gap" begin
        for (D, g) in ((0 // 1, 5 // 2), (1 // 1, 1 // 2), (3 // 2, 1 // 4))
            br = finite_bridge(D, g)
            @test length(br) == 1 && br[1]["L"] == 4
            lo = parse(Rational{BigInt}, br[1]["gap_lower"])
            hi = parse(Rational{BigInt}, br[1]["gap_upper"])
            vals = eigvals(Symmetric(physical_hamiltonian(D, g, 4)))
            gap = vals[2] - vals[1]
            @test Float64(lo) <= gap + 1e-12
            @test gap <= Float64(hi) + 1e-12
        end
    end
end
