#!/usr/bin/env julia
# Unit and regression tests for `BLBQAllEven`.

using Test

include(joinpath(dirname(@__DIR__), "src", "BLBQAllEven.jl"))
using .BLBQAllEven
using .BLBQAllEven.BLBQLiftedSeed: POINTS, read_trial
using .BLBQAllEven.BLBQLiftedSeed.TwistedRings: Couplings
using .BLBQAllEven.BLBQLiftedSeed.TraceTable: Q
using .BLBQAllEven.BLBQLiftedSeed.TrialEnergy: energy_upper

@testset "BLBQAllEven" begin
    @testset "L = 2 exact Heisenberg check" begin
        c0 = Couplings(Q(0, 1))
        s2 = short_ring_gap(c0, 2)
        # H_2 = 2 S_1·S_2 has E_0 = -4 (singlet), E_1 = -2 (triplet), so Δ_2 = 2.
        @test abs(Float64(s2.E0_hi) - (-4.0)) < 1e-7
        @test abs(Float64(s2.E1_lo) - (-2.0)) < 1e-7
        @test abs(Float64(s2.gap_lo) - 2.0) < 1e-7
    end

    @testset "PreparedTrial matches TrialEnergy.energy_upper exactly" begin
        c0 = Couplings(Q(0, 1))
        A0 = read_trial("theta_0"; dir = BLBQAllEven.LIFTED_RESULTS)
        prep = prepare_trial(A0, c0; max_exp = 32)
        for L in (10, 16, 20)
            @test energy_upper_fast(prep, L) == energy_upper(A0, c0, L)
        end
    end

    @testset "Fractional capped-mass exact verification" begin
        # Sector 1: cap = 1, mass > cap^14; sector 2: mass <= cap^14;
        # sector 3: cap^14 < mass <= 2 cap^14 with cap < 1.
        mass = (Q(101, 100), Q(1, 5), Q(1, 2))
        cap = (Q(1, 1), Q(9, 10), Q(95, 100))
        lt = lifted_trace_upper(mass, cap, 14, 20)
        @test verify_lifted_trace_upper(mass, cap, 14, 20, lt.B, lt.C, lt.Z_upper)
        @test_throws ErrorException verify_lifted_trace_upper(
            mass, cap, 14, 20, lt.B, lt.C, lt.Z_upper - Q(1, 10^6)
        )
    end

    @testset "Direct trace-and-trial bound" begin
        # Two-level test: E_0 = -1, E_1 = -1/2 -> Z(β=10, κ=1) = 1 + e^{-5}, Δ = 1/2.
        β0, κ, L = Q(10, 1), Q(1, 1), 1
        E_hi = Q(-1, 1)
        Z_hi = Q(1, 1) + Q(7, 1000) # > 1 + e^{-5} ≈ 1.006738
        dg = direct_gap_lower(β0, κ, L, E_hi, Z_hi)
        @test 0.49 < dg.gap_lo < 0.50
        @test_throws ErrorException direct_gap_lower(β0, κ, L, E_hi, Q(2, 1))
    end

    @testset "Stored certificates pass fast check" begin
        for id in POINT_IDS
            res = check_point(id; full = false)
            @test res.L0 == 2
            @test res.min_bridge_gap > res.target
        end
    end
end
