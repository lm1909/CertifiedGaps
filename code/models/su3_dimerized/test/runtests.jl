# Unit and regression tests for `code/models/su3_dimerized`.
include(joinpath(@__DIR__, "..", "src", "SU3Dimerized.jl"))
using .SU3Dimerized, LinearAlgebra, Test
using CertifiedGaps.RingModels: rp_certificate, verify_rp
using CertifiedGaps.VerifiedSpectra: ring_blocks
const M = SU3Dimerized

"Independent dense Hamiltonian directly on N = 2L spin-1 sites in the Cartesian basis."
function dense_spin_ring(δ::Rational{Int}, L::Int)
    N = 2L
    dim = 3^N
    Q = Float64.(M.Q_BOND)
    H = zeros(Float64, dim, dim)
    for j in 1:N
        J = isodd(j) ? Float64(1 + δ) : Float64(1 - δ)
        jp = j == N ? 1 : j + 1
        # Apply -J Q on sites (j, jp)
        for s in 0:(dim - 1)
            # extract base-3 digits (site 1 is most significant)
            d1 = (s ÷ 3^(N - j)) % 3
            d2 = (s ÷ 3^(N - jp)) % 3
            d1 == d2 || continue
            base = s - d1 * 3^(N - j) - d2 * 3^(N - jp)
            for b in 0:2
                t = base + b * 3^(N - j) + b * 3^(N - jp)
                H[t + 1, s + 1] -= J
            end
        end
    end
    return H
end

@testset "SU3Dimerized" begin
    @testset "Exact biquadratic spin-1 identity" begin
        @test M.verify_biquadratic_identity()
        @test M.Q_BOND == transpose(M.Q_BOND)
        @test M.Q_BOND * M.Q_BOND == 3 * M.Q_BOND
        @test M.SWAP * M.Q_BOND * M.SWAP == M.Q_BOND
    end

    @testset "Symmetric/antisymmetric RP factors and reflected RP" begin
        mats, ws = M.rp_site_factors()
        @test length(mats) == 9
        for A in mats
            @test A == transpose(A) || A == -transpose(A)
        end
        @test sum(ws[i] * kron(mats[i], mats[i]) for i in eachindex(mats)) == M.Q_BOND

        for δ in (9//10, 3//5, 21//40)
            model = M.su3_dimerized(δ)
            cert = M.rp(model, δ)
            @test verify_rp(model, cert)
            # Without cell swap R, the same factors do not satisfy unreflected RP.
            factors = [kron(M.ONE3, A) for A in mats]
            weights = [(1 - δ) * w for w in ws]
            @test_throws ArgumentError rp_certificate(model; factors = factors, weights = weights)
        end
    end

    @testset "Block decomposition and dense site-level spectrum match" begin
        δ = 3//5
        model = M.su3_dimerized(δ)
        for L in (2, 3, 4)
            tot = 0
            evals_blk = Float64[]
            ring_blocks(model, L) do B, err, mult, _label
                @test B == transpose(B)
                @test Float64(err) < 1e-12
                tot += mult * size(B, 1)
                if L <= 3
                    vals = eigvals(Symmetric(Matrix{Float64}(B)))
                    for _ in 1:mult
                        append!(evals_blk, vals)
                    end
                end
            end
            @test tot == 9^L
            if L <= 3
                H_dense = dense_spin_ring(δ, L)
                evals_dense = eigvals(Symmetric(H_dense))
                sort!(evals_blk)
                @test maximum(abs.(evals_blk .- evals_dense)) < 1e-11
            end
        end
    end

    @testset "Decoupled singlet limit check (δ → 1)" begin
        # At δ = 999//1000 on L = 2 cells, exact decoupled ground energy is -6(1+δ) and gap ≈ 3(1+δ).
        δ = 999//1000
        model = M.su3_dimerized(δ)
        evals = Float64[]
        ring_blocks(model, 2) do B, _err, mult, _label
            vals = eigvals(Symmetric(Matrix{Float64}(B)))
            for _ in 1:mult
                append!(evals, vals)
            end
        end
        sort!(evals)
        @test abs(evals[1] - (-6 * Float64(1 + δ))) < 0.02
        @test abs((evals[2] - evals[1]) - 3 * Float64(1 + δ)) < 0.02
    end
end
