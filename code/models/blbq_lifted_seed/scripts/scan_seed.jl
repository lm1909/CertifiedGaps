# Floating-point search for the seed data (κ, β₀, β′, q, r, j, l) of a point with stored levels.
#
#     julia --project=code/julia code/models/blbq_lifted_seed/scripts/scan_seed.jl \
#         <id> <κ> <β′ for 10, 12, 14 sites> <comma-separated β₀> [longest ring]
#
# The trace bounds are the verified ones; the seed formulas of `LiftedSeed.build_seed` are
# evaluated in Float64, so the output is a guide only. `certify.jl` decides.
include(joinpath(@__DIR__, "..", "src", "BLBQLiftedSeed.jl"))
using .BLBQLiftedSeed, .BLBQLiftedSeed.TraceTable, .BLBQLiftedSeed.LiftedSeed
using .BLBQLiftedSeed: FULL_RINGS, PARTIAL_RINGS, Couplings, full_levels, level_path, read_levels,
    parse_rational, read_result
using CertifiedGaps: certified_gap_bound

"Float64 version of the seed defects (εs, εt), or `nothing` without dominance."
function defects(mass, cap, q, r, l)
    function bounds(r)
        b = ntuple(3) do s
            full = cap[s]^q
            mass[s] <= full ? mass[s]^r : full^r + (mass[s] - full)^r
        end
        return b[1] + 2b[2] + 3b[3], b[1] + 2b[2]
    end
    M, T = bounds(r)
    D, E = M^l, T^l
    τ, τ₀, t = (D + 11E) / 12, (D + 3E) / 4, 1 / cbrt(D)
    D < 2t || return nothing
    P(x, y) = x^2 + y^2 / 2 + (D - t - x - y)^2 / 3
    rest() = max(P(0, 0), P(τ - t, 0), P(τ - t, τ₀ - τ), P(0, τ₀ - t))
    for _ in 1:40
        rest() < 1 || break
        t = max(t, (1 - rest()^2)^(1 / 4))
    end
    Rq = max(bounds(4r)[1] - 1, 0)^l
    return 1 - 1 / (1 + rest() / t^2)^2, 1 - 1 / (1 + Rq)^2
end

function main(id, κ, tails, temperatures, longest)
    ϑ = parse_rational(read_result(level_path(id, 10, 1); exact = false)["angle"])
    data = [RingData(n, ntuple(g -> full_levels(n, Couplings(ϑ), g), 3)) for n in FULL_RINGS]
    for (n, β′) in zip(PARTIAL_RINGS, tails)
        n <= longest || break
        ring = RingData(n, ntuple(g -> read_levels(level_path(id, n, g), ϑ, n, g), 3))
        tail = set_tail!(ring, data, β′, κ)
        println("n = $n, β′ = $β′: missed weight ", Float64.(tail.D))
        push!(data, ring)
    end
    found = []
    for β₀ in temperatures
        table = Dict(r.n => sector_bounds(trace_bounds(r, β₀, κ)) for r in data)
        cap = map(f -> Float64(f.v), propose_filters(table))
        println("β₀ = $β₀: caps $cap")
        for q in 6:2:longest, r in 1:8, l in 1:1//8:6
            d = defects(ntuple(s -> Float64(table[q][s][2]), 3), cap, q, r, Float64(l))
            (d === nothing || maximum(d) > 0.25) && continue
            bound = certified_gap_bound(rationalize.(BigInt, d)..., β₀ * l).bound
            bound === nothing || push!(found, (; bound, n₀ = 2q * r, β = β₀ * l, β₀, q, r, l, d))
        end
    end
    sort!(found; by = x -> (-x.bound, x.n₀))
    foreach(println, first(found, 10))
    for L in 24:4:100
        i = findfirst(x -> x.n₀ <= L, found)
        i === nothing || println("n₀ ≤ $L: ", found[i])
    end
end

number(x) = parse(BigInt, first(split(x, "//"))) // parse(BigInt, get(split(x, "//"), 2, "1"))
main(ARGS[1], number(ARGS[2]), number.(split(ARGS[3], ",")), number.(split(ARGS[4], ",")),
    length(ARGS) > 4 ? parse(Int, ARGS[5]) : 14)
