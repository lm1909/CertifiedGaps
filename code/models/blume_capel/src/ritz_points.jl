# Certified parameter points (D, g) and coupled n₀ = 6 seed inverse temperatures β₀ for the
# spin-1 quantum Blume–Capel chain. Deliberately outside `RitzSeeds.SOURCES` so appending a new
# point does not change the source hashes of existing certificates.
const RITZ_POINTS = [
    # D = 0 (spin-1 transverse-field Ising line; gc ≈ 1.326)
    (D = 0 // 1, g = 5 // 2, n0 = RITZ_N0, β0 = 15 // 4),
    (D = 0 // 1, g = 2 // 1, n0 = RITZ_N0, β0 = 11 // 2),
    # D = 1/2 (intermediate Ising critical side)
    (D = 1 // 2, g = 5 // 2, n0 = RITZ_N0, β0 = 7 // 2),
    (D = 1 // 2, g = 2 // 1, n0 = RITZ_N0, β0 = 17 // 4),
    # D = 1 (tricritical Ising neighborhood; Dt ≈ 0.91, gt ≈ 0.42)
    (D = 1 // 1, g = 2 // 1, n0 = RITZ_N0, β0 = 4 // 1),
    (D = 1 // 1, g = 3 // 2, n0 = RITZ_N0, β0 = 19 // 4),
    (D = 1 // 1, g = 1 // 1, n0 = RITZ_N0, β0 = 13 // 2),
    (D = 1 // 1, g = 1 // 2, n0 = RITZ_N0, β0 = 25 // 2),
    # D = 3/2 (large-D crystal-field paramagnetic phase; Dc(g = 0) = 1)
    (D = 3 // 2, g = 2 // 1, n0 = RITZ_N0, β0 = 15 // 4),
    (D = 3 // 2, g = 1 // 1, n0 = RITZ_N0, β0 = 23 // 4),
    (D = 3 // 2, g = 1 // 2, n0 = RITZ_N0, β0 = 35 // 4),
    (D = 3 // 2, g = 1 // 4, n0 = RITZ_N0, β0 = 25 // 2),
]
