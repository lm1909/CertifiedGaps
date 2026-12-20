# Generates the exact integer Collatz–Wielandt witnesses, JSON certificates, and Lean 4 data file
# for the unconditional longitudinal-field Ising records on the E8 critical line and paramagnetic
# side (L₀ = 4).
#
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia \
#         code/models/ising_e8_unconditional/certify.jl [--no-lean-data]

include(joinpath(@__DIR__, "src", "IsingE8Unconditional.jl"))
using .IsingE8Unconditional
using CertifiedGaps.Results: model_metadata
using LinearAlgebra

BLAS.set_num_threads(1)

const LEAN_DATA_PATH = normpath(joinpath(MODEL_DIR, "..", "..", "leaderboard", "Leaderboard",
    "Unconditional", "IsingE8Data.lean"))

results = Any[]
for p in POINTS
    t0 = time()
    res = generate_point(p)
    dt = round(time() - t0; digits = 2)
    meta = model_metadata(MODEL_DIR,
        Dict("g" => string(p.g), "h" => string(p.h), "beta0" => string(p.β), "n0" => 4);
        certified = true)
    path = certificate_path(p.tag)
    IsingE8Unconditional.write_certificate(path, res, meta)
    push!(results, res)
    println("CERTIFIED $(p.tag) (g=$(p.g), h=$(p.h), β₀=$(p.β)): " *
        "εs=$(Float64(res.eps_s)), εt=$(Float64(res.eps_t)), " *
        "interval=$(res.interval_bound.bound), chain=$(Float64(res.chain_bound)) ($(dt) s)")
end

if !("--no-lean-data" in ARGS)
    write_lean_data(LEAN_DATA_PATH, results)
    println("Wrote Lean 4 witness data: $(LEAN_DATA_PATH)")
end
