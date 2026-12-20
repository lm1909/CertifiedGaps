# Standalone checker for the unconditional staggered-field Heisenberg certificates.
# Verifies model-local source hashes, exact RP and frame equivalence, exact integer ground-state
# residual bounds, exact integer Collatz–Wielandt Loewner bucket inequalities, seed defects,
# interval gap bounds, and exact rational chains. With `--full`, also regenerates fresh witnesses
# independently and verifies that they certify the same parameter points.
#
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia \
#         code/models/staggered_heisenberg_unconditional/check.jl [--full]

include(joinpath(@__DIR__, "src", "StaggeredUnconditional.jl"))
using .StaggeredUnconditional
using CertifiedGaps.Results: read_result, verify_model_metadata
using LinearAlgebra

BLAS.set_num_threads(1)

const FULL = "--full" in ARGS

for p in POINTS
    t0 = time()
    path = certificate_path(p.tag)
    d = read_result(path, Dict{String,Any})
    verify_model_metadata(d["metadata"], MODEL_DIR)
    v = verify_point(path, p)
    if FULL
        fresh = generate_point(p)
        fresh.interval_bound.bound !== nothing || error("--full failed at $(p.tag)")
    end
    dt = round(time() - t0; digits = 2)
    println("OK $(p.tag) (h=$(p.h), β₀=$(p.β), full=$(FULL)): " *
        "εs=$(Float64(v.eps_s)), εt=$(Float64(v.eps_t)), " *
        "interval=$(v.interval_bound), chain=$(Float64(v.chain_bound)) ($(dt) s)")
end
