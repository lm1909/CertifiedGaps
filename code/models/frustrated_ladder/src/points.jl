# Certified parameter points (Jx, Jperp) and complete n₀ = 4 seed inverse temperatures β₀ for
# the frustrated two-leg spin-1/2 Heisenberg ladder. Deliberately outside `SOURCES` so adding
# a point does not change the source hashes of existing certificates.
const POINTS = [
    # Jx = 1/4
    (Jx = 1 // 4, Jperp = 3 // 1, n0 = 4, β0 = 5 // 2),
    (Jx = 1 // 4, Jperp = 5 // 2, n0 = 4, β0 = 3 // 1),
    # Jx = 1/2
    (Jx = 1 // 2, Jperp = 3 // 1, n0 = 4, β0 = 3 // 1),
    (Jx = 1 // 2, Jperp = 5 // 2, n0 = 4, β0 = 13 // 4),
    (Jx = 1 // 2, Jperp = 2 // 1, n0 = 4, β0 = 15 // 4),
    (Jx = 1 // 2, Jperp = 7 // 4, n0 = 4, β0 = 17 // 4),
    # Jx = 3/4
    (Jx = 3 // 4, Jperp = 3 // 1, n0 = 4, β0 = 7 // 2),
    (Jx = 3 // 4, Jperp = 5 // 2, n0 = 4, β0 = 4 // 1),
    (Jx = 3 // 4, Jperp = 2 // 1, n0 = 4, β0 = 9 // 2),
    (Jx = 3 // 4, Jperp = 7 // 4, n0 = 4, β0 = 19 // 4),
    (Jx = 3 // 4, Jperp = 3 // 2, n0 = 4, β0 = 11 // 2),
    # Jx = 1 (composite-spin exact rung-singlet line; Haldane transition at Jperp_c ≈ 1.4015)
    (Jx = 1 // 1, Jperp = 3 // 1, n0 = 4, β0 = 27 // 4),
    (Jx = 1 // 1, Jperp = 5 // 2, n0 = 4, β0 = 8 // 1),
    (Jx = 1 // 1, Jperp = 2 // 1, n0 = 4, β0 = 41 // 4),
    (Jx = 1 // 1, Jperp = 7 // 4, n0 = 4, β0 = 31 // 2),
    (Jx = 1 // 1, Jperp = 13 // 8, n0 = 4, β0 = 30 // 1),
]
