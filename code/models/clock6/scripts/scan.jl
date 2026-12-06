# Exploratory floating-point / Ritz scan for the Z₆ quantum clock chain (not used in any
# certificate). Screens coupled n₀ = 4 seeds across transverse fields g and estimates L = 8
# gaps from the lowest two Rayleigh–Ritz upper bounds.
#
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/clock6/scripts/scan.jl
include(joinpath(@__DIR__, "..", "src", "Clock6.jl"))
include(joinpath(@__DIR__, "..", "src", "RitzSeeds.jl"))
using .Clock6, .RitzSeeds
using CertifiedGaps.VerifiedSpectra: verified_ring_spectrum, spectral_gap_enclosure
using CertifiedGaps.GapCertificates: coupled_seed_bounds
using CertifiedGaps.Recurrence: certified_gap_bound
using LinearAlgebra

BLAS.set_num_threads(1)

for g in (12 // 1, 10 // 1, 8 // 1, 7 // 1, 6 // 1, 23 // 4, 11 // 2, 5 // 1)
    m = clock6(g)
    s4 = verified_ring_spectrum(m, 4)
    p8 = doubled_ring_bounds(g)
    all_u = sort(reduce(vcat, [b.upper for b in p8]))
    g2 = Float64(spectral_gap_enclosure(verified_ring_spectrum(m, 2))[1])
    g8 = all_u[2] - all_u[1]
    best_b, best_β, best_es, best_et = 0.0, 0 // 1, 1.0, 1.0
    for β_num in 6:1:40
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
    println("g=$(rpad(g, 5)) Δ₂≈$(round(g2; digits = 4)) Δ₈≈$(round(g8; digits = 4)) ",
        "β₀=$(rpad(best_β, 6)) εₛ=$(round(best_es; sigdigits = 4)) ",
        "εₜ=$(round(best_et; sigdigits = 4)) bound=$(round(best_b; digits = 6))")
end
