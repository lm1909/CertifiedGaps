# Exploratory coupled n₀ = 4 scan for the two-leg spin-1 Heisenberg ladder (diagnostic only;
# not used in any certificate). Screens rung couplings Jperp using the 6-block selective Ritz
# schedule in S^z = 0 and estimates 8-rung gaps from the lowest two Ritz upper bounds.
#
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia \
#         code/models/spin1_ladder/scripts/scan.jl
include(joinpath(@__DIR__, "..", "src", "SpinOneLadder.jl"))
include(joinpath(@__DIR__, "..", "src", "RitzSeeds.jl"))
using .SpinOneLadder, .RitzSeeds
using CertifiedGaps.VerifiedSpectra: verified_ring_spectrum, spectral_gap_enclosure
using CertifiedGaps.GapCertificates: coupled_seed_bounds
using CertifiedGaps.Recurrence: certified_gap_bound
using LinearAlgebra

BLAS.set_num_threads(1)

for Jp in (16 // 1, 14 // 1, 12 // 1, 10 // 1, 9 // 1, 17 // 2, 8 // 1)
    m = spin1_ladder(Jp)
    s4 = verified_ring_spectrum(m, 4)
    p8 = doubled_ring_bounds(Jp)
    all_u = sort(reduce(vcat, [b.upper for b in p8]))
    g4 = Float64(spectral_gap_enclosure(s4)[1])
    g8 = all_u[2] - all_u[1]
    best_b, best_β, best_es, best_et = 0.0, 0 // 1, 1.0, 1.0
    for β_num in 4:1:28
        β = β_num // 16
        sd = coupled_seed_bounds(m, 4, β; small = s4, large = p8)
        if Float64(sd.eps_s) < 0.25 && Float64(sd.eps_t) < 0.25
            res = certified_gap_bound(sd.eps_s, sd.eps_t, β)
            if res.bound !== nothing && res.bound > best_b
                best_b, best_β, best_es, best_et = res.bound, β,
                    Float64(sd.eps_s), Float64(sd.eps_t)
            end
        end
    end
    println("Jp=$(rpad(Jp, 5)) Δ₄≈$(round(g4; digits = 4)) Δ₈≈$(round(g8; digits = 4)) ",
        "β₀=$(rpad(best_β, 6)) εₛ=$(round(best_es; sigdigits = 4)) ",
        "εₜ=$(round(best_et; sigdigits = 4)) bound=$(round(best_b; digits = 6))")
end
