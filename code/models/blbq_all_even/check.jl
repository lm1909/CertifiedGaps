#!/usr/bin/env julia
# Standalone checker for the all-even (L₀ = 2) spin-1 Haldane-phase certificates.
#
# Usage (with OPENBLAS_NUM_THREADS=1):
#     julia --project=code/julia code/models/blbq_all_even/check.jl [--full] [ids...]

include(joinpath(@__DIR__, "src", "BLBQAllEven.jl"))
using .BLBQAllEven

full = "--full" in ARGS
ids = filter(a -> a != "--full", ARGS)
isempty(ids) && (ids = collect(POINT_IDS))

for id in ids
    id in POINT_IDS || error("unknown point id '$id'; expected one of $(join(POINT_IDS, ", "))")
    t0 = time()
    res = check_point(id; full)
    println(
        "OK $id (full=$full): L0=$(res.L0), gap >= $(res.target), ",
        "bridge_min=$(round(res.min_bridge_gap; digits=6)) at L=$(res.min_bridge_L) ",
        "($(res.n_bridge) rings, $(round(time() - t0; digits=2)) s)",
    )
end
