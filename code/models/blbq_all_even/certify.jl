#!/usr/bin/env julia
# Generate all-even (L₀ = 2) certificates for θ = 0, -1/20, -1/10 from the stored
# `blbq_lifted_seed` tables and χ = 40 MPS trial states.
#
# Usage (with OPENBLAS_NUM_THREADS=1):
#     julia --project=code/julia code/models/blbq_all_even/certify.jl [ids...]

include(joinpath(@__DIR__, "src", "BLBQAllEven.jl"))
using .BLBQAllEven

ids = isempty(ARGS) ? collect(POINT_IDS) : ARGS
for id in ids
    id in POINT_IDS || error("unknown point id '$id'; expected one of $(join(POINT_IDS, ", "))")
    t0 = time()
    cert = certify_point(id)
    bs = cert["bridge_summary"]
    println(
        "CERTIFIED $id: L0=$(cert["lengths"]["L0"]), gap >= $(cert["interval_bound_decimal"]), ",
        "short_min=$(round(bs["short_min_gap"]; digits=6)), ",
        "bridge_min=$(round(bs["bridge_min_gap"]; digits=6)) at L=$(bs["bridge_min_L"]) ",
        "($(bs["bridge_count"]) rings, $(round(time() - t0; digits=2)) s)",
    )
end
