# Certified rung couplings Jperp and coupled n₀ = 4 seed inverse temperatures β₀ for the
# two-leg spin-1 Heisenberg ladder. Deliberately outside `RitzSeeds.SOURCES` so appending a new
# point does not change the source hashes of existing certificates.
const RITZ_POINTS = [
    (Jperp = 16 // 1, n0 = RITZ_N0, β0 = 9 // 16),
    (Jperp = 14 // 1, n0 = RITZ_N0, β0 = 5 // 8),
    (Jperp = 12 // 1, n0 = RITZ_N0, β0 = 11 // 16),
    (Jperp = 10 // 1, n0 = RITZ_N0, β0 = 13 // 16),
    (Jperp = 9 // 1, n0 = RITZ_N0, β0 = 15 // 16),
]
