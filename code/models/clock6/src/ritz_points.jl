# Certified transverse fields g and coupled n₀ = 4 seed inverse temperatures β₀ for the Z₆
# quantum clock chain. Deliberately outside `RitzSeeds.SOURCES` so appending a new point does
# not change the source hashes of existing certificates.
const RITZ_POINTS = [
    (g = 12 // 1, n0 = RITZ_N0, β0 = 11 // 16),
    (g = 10 // 1, n0 = RITZ_N0, β0 = 13 // 16),
    (g = 8 // 1, n0 = RITZ_N0, β0 = 1 // 1),
    (g = 7 // 1, n0 = RITZ_N0, β0 = 9 // 8),
    (g = 6 // 1, n0 = RITZ_N0, β0 = 21 // 16),
    (g = 23 // 4, n0 = RITZ_N0, β0 = 23 // 16),
]
