# Fast unit and regression tests for the two-leg spin-1 Heisenberg ladder.
#
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia \
#         code/models/spin1_ladder/test/runtests.jl
using Test, LinearAlgebra
using IntervalArithmetic: sup
include(joinpath(@__DIR__, "..", "src", "SpinOneLadder.jl"))
include(joinpath(@__DIR__, "..", "src", "RitzSeeds.jl"))
using .SpinOneLadder, .RitzSeeds
using CertifiedGaps.RingModels: verify_rp, isreal_model
using CertifiedGaps.VerifiedSpectra: ring_blocks, verified_ring_spectrum, log_partition_enclosure
using CertifiedGaps.RitzBounds: partial_ring_spectrum, log_partition_lower
using CertifiedGaps.GapCertificates: coupled_seed_bounds

BLAS.set_num_threads(1)

@testset "Two-leg spin-1 Heisenberg ladder" begin
    @testset "Exact Gaussian-integer frame identity and reflected RP" begin
        @test verify_cartesian_frame()
        @test R9 == transpose(R9)
        @test R9 * R9 == I9
        @test R9 * RUNG_DOT * R9 == RUNG_DOT
        for Jp in (9 // 1, 12 // 1, 16 // 1)
            m = spin1_ladder(Jp)
            @test isreal_model(m)
            @test verify_rp(m, spin1_ladder_rp(m))
        end
    end

    @testset "Sz blocks match independent Cartesian Hamiltonian (L = 2, 3)" begin
        for Jp in (9 // 1, 16 // 1)
            m = spin1_ladder(Jp)
            for L in (2, 3)
                spec = verified_ring_spectrum(m, L)
                @test sum(b.multiplicity * length(b.centers) for b in spec) == 9^L
                sz_vals = Float64[]
                for b in spec
                    for _ in 1:b.multiplicity
                        append!(sz_vals, b.centers)
                    end
                end
                sort!(sz_vals)
                cart_vals = eigvals(Symmetric(cartesian_hamiltonian(Jp, L)))
                @test maximum(abs.(sz_vals .- cart_vals)) < 1e-10
            end
        end
    end

    @testset "All blocks are real symmetric and sum to 9^L" begin
        m = spin1_ladder(12 // 1)
        for L in (2, 4)
            tot = 0
            all_real = true
            ring_blocks(m, L; exact = false, sparse = true) do M, _, mult, _
                tot += size(M, 1) * mult
                all_real &= (eltype(M) <: Real)
            end
            @test tot == 9^L
            @test all_real
        end
    end

    @testset "Selective Ritz schedule encloses exact partition function (L = 2, 4)" begin
        m = spin1_ladder(12 // 1)
        s2 = verified_ring_spectrum(m, 2)
        s4 = verified_ring_spectrum(m, 4)
        p4 = partial_ring_spectrum(m, 4; charges = [0], howmany = ritz_levels, dense_max = 100)
        @test length(p4) == 4  # m = 0 (+,+) and m = 0, 1, 2 (-,-) on L = 4
        for β in (1 // 2, 1 // 1)
            lz_exact = log_partition_enclosure(s4, β)
            lo_ritz = log_partition_lower(p4, β)
            @test lo_ritz <= sup(lz_exact)
            sd = coupled_seed_bounds(m, 2, β; small = s2, large = p4)
            @test sd.eps_s >= 0 && sd.eps_t >= 0
        end
    end
end
