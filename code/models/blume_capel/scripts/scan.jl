# Exploratory floating-point / Ritz scan for the spin-1 quantum Blume–Capel chain (not used
# in any certificate). Screens coupled n₀ = 6 seeds across a 2D (D, g) grid and estimates L = 12
# gaps from the lowest two Rayleigh–Ritz upper bounds.
#
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/blume_capel/scripts/scan.jl
include(joinpath(@__DIR__, "..", "src", "BlumeCapel.jl"))
include(joinpath(@__DIR__, "..", "src", "RitzSeeds.jl"))
using .BlumeCapel, .RitzSeeds
using CertifiedGaps.VerifiedSpectra: verified_ring_spectrum, spectral_gap_enclosure
using CertifiedGaps.GapCertificates: coupled_seed_bounds
using CertifiedGaps.Recurrence: certified_gap_bound
using LinearAlgebra

BLAS.set_num_threads(1)

const SCAN_GRID = [
    (0 // 1, 5 // 2), (0 // 1, 2 // 1), (0 // 1, 7 // 4),
    (1 // 2, 5 // 2), (1 // 2, 2 // 1), (1 // 2, 3 // 2),
    (1 // 1, 2 // 1), (1 // 1, 3 // 2), (1 // 1, 1 // 1), (1 // 1, 1 // 2), (1 // 1, 1 // 4),
    (3 // 2, 2 // 1), (3 // 2, 1 // 1), (3 // 2, 1 // 2), (3 // 2, 1 // 4),
]

for (D, g) in SCAN_GRID
    m = blume_capel(D, g)
    s6 = verified_ring_spectrum(m, 6)
    p12 = doubled_ring_bounds(D, g)
    all_u = sort(reduce(vcat, [b.upper for b in p12]))
    g4 = Float64(spectral_gap_enclosure(verified_ring_spectrum(m, 4))[1])
    g12 = all_u[2] - all_u[1]
    best_b, best_β, best_es, best_et = 0.0, 0 // 1, 1.0, 1.0
    for β_num in 4:2:160
        β = β_num // 8
        sd = coupled_seed_bounds(m, 6, β; small = s6, large = p12)
        if Float64(sd.eps_s) < 0.25 && Float64(sd.eps_t) < 0.25
            res = certified_gap_bound(sd.eps_s, sd.eps_t, β)
            if res.bound !== nothing && res.bound > best_b
                best_b, best_β, best_es, best_et = res.bound, β,
                    Float64(sd.eps_s), Float64(sd.eps_t)
            end
        end
    end
    println("D=$(rpad(D, 5)) g=$(rpad(g, 5)) Δ₄≈$(round(g4; digits = 4)) ",
        "Δ₁₂≈$(round(g12; digits = 4)) β₀=$(rpad(best_β, 6)) ",
        "εₛ=$(round(best_es; sigdigits = 4)) εₜ=$(round(best_et; sigdigits = 4)) ",
        "bound=$(round(best_b; digits = 6))")
end
