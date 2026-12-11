# The certified points. κ, β₀, β′, q, r, j, l come from scripts/scan_seed.jl; nothing depends on
# how they were found.
const POINTS = Dict(
    "theta_0" => Point(0 // 1, Q(1401483, 10^6), Q(29, 2), Q.([2, 3, 4]), 14, 2, 16, 23),
    "theta_m1_20" => Point(-1 // 20, Q(1519173, 10^6), Q(15), Q.([2, 3, 4]), 14, 3, 1, 2),
    "theta_m1_10" => Point(-1 // 10, Q(1634876, 10^6), Q(14), Q.([2, 3, 4]), 14, 3, 1, 2),
)
