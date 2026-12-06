# Exploratory complete-spectrum n₀ = 4 scan for the frustrated two-leg spin-1/2 Heisenberg
# ladder across a 2D (Jx, Jperp) grid (diagnostic only; not used in any certificate).
#
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia \
#         code/models/frustrated_ladder/scripts/scan.jl
include(joinpath(@__DIR__, "..", "src", "FrustratedLadder.jl"))
using .FrustratedLadder
using CertifiedGaps.VerifiedSpectra: verified_ring_spectrum, spectral_gap_enclosure
using CertifiedGaps.GapCertificates: seed_bounds
using CertifiedGaps.Recurrence: certified_gap_bound
using LinearAlgebra

BLAS.set_num_threads(1)

const SCAN_GRID = [
    (1 // 4, 3 // 1), (1 // 4, 5 // 2), (1 // 4, 2 // 1),
    (1 // 2, 3 // 1), (1 // 2, 5 // 2), (1 // 2, 2 // 1), (1 // 2, 7 // 4),
    (3 // 4, 3 // 1), (3 // 4, 5 // 2), (3 // 4, 2 // 1), (3 // 4, 7 // 4), (3 // 4, 3 // 2),
    (1 // 1, 3 // 1), (1 // 1, 5 // 2), (1 // 1, 2 // 1), (1 // 1, 7 // 4),
    (1 // 1, 13 // 8), (1 // 1, 3 // 2),
]

for (Jx, Jp) in SCAN_GRID
    m = frustrated_ladder(Jx, Jp)
    s4 = verified_ring_spectrum(m, 4)
    s8 = verified_ring_spectrum(m, 8)
    g4 = Float64(spectral_gap_enclosure(s4)[1])
    g8 = Float64(spectral_gap_enclosure(s8)[1])
    best_b, best_β, best_es, best_et = 0.0, 0 // 1, 1.0, 1.0
    for β_num in 4:2:240
        β = β_num // 8
        sd = seed_bounds(m, 4, β; spectra = Dict(4 => s4, 8 => s8))
        if Float64(sd.eps_s) < 0.25 && Float64(sd.eps_t) < 0.25
            res = certified_gap_bound(sd.eps_s, sd.eps_t, β)
            if res.bound !== nothing && res.bound > best_b
                best_b, best_β, best_es, best_et = res.bound, β,
                    Float64(sd.eps_s), Float64(sd.eps_t)
            end
        end
    end
    println("Jx=$(rpad(Jx, 4)) Jp=$(rpad(Jp, 5)) Δ₄≈$(round(g4; digits = 4)) ",
        "Δ₈≈$(round(g8; digits = 4)) β₀=$(rpad(best_β, 6)) ",
        "εₛ=$(round(best_es; sigdigits = 4)) εₜ=$(round(best_et; sigdigits = 4)) ",
        "bound=$(round(best_b; digits = 6))")
end
