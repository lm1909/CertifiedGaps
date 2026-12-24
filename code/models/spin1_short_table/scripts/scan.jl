# Design scan over the short inverse temperature β′ (a diagnostic, not part of the certificate).
#
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia \
#         code/models/spin1_short_table/scripts/scan.jl
#
# For each β′ the same design as `certify.jl` is attempted: table centers at β′ on the rings of
# 4, 6, 8 sites, the ring of ten sites bounded from them, and the fewest windows per ring that
# make the exact conditions of `Rules.valid` hold. The windows come from verified levels, but
# their counts are certified only at the β′ = 3 of the stored certificate. Writes
# results/scan.csv.
include(joinpath(@__DIR__, "..", "src", "Spin1ShortTable.jl"))
using .Spin1ShortTable: ring_levels, design, RATIO, BETA, RESULTS, TABLE_RINGS, Q
using .Spin1ShortTable.Rules: trace_hi

const CASES = [(Q(2), (21, 4)), (Q(5, 2), (21, 5)), (Q(3), RATIO), (Q(7, 2), (3, 1)),
    (Q(4), (21, 8))]
levels = Dict(n => ntuple(g -> ring_levels(n, g), 3) for n in (4, 6, 8, 10))
rows = ["beta_short,ring,twist,windows,eigenvalues,smallest_radius,tail,status"]
for (β′, ratio) in CASES
    BETA * ratio[2] == β′ * ratio[1] || error("wrong ratio for β′ = $β′")
    d = try
        design(levels; β′, ratio)
    catch e
        e isa ErrorException || rethrow()
        push!(rows, "$(Float64(β′)),,,,,,,\"no design: $(e.msg)\"")
        println("β′ = $(Float64(β′)): no design ($(e.msg))")
        continue
    end
    total = sum(length(C.levels) for C in values(d.enclosures))
    println("β′ = $(Float64(β′)): $total windows, ",
        "$(sum(sum(l.m for l in C.levels) for C in values(d.enclosures))) eigenvalues")
    for n in TABLE_RINGS, g in 1:3
        C = d.enclosures[(g, n)]
        push!(rows, join((Float64(β′), n, g, length(C.levels), sum(l.m for l in C.levels),
            Float64(minimum(l.ρ for l in C.levels)), Float64(C.T), "valid"), ","))
    end
end
write(joinpath(RESULTS, "scan.csv"), join(rows, "\n") * "\n")
