# Checker for the frustrated two-leg spin-1/2 Heisenberg ladder certificates.
#
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia \
#         code/models/frustrated_ladder/check.jl        # fast
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia \
#         code/models/frustrated_ladder/check.jl --full # + fresh 4- and 8-rung spectra
#
# Re-verifies source hashes, stored model, exact physical-basis reflected RP identity, exact
# rational chain, interval bound, and (with --full) complete verified 4- and 8-rung spectra.
include(joinpath(@__DIR__, "src", "FrustratedLadder.jl"))
using .FrustratedLadder, CertifiedGaps.GapCertificates
using LinearAlgebra

BLAS.set_num_threads(1)
const ROOT = @__DIR__
full = "--full" in ARGS

stored = filter(f -> startswith(f, "certificate_"), readdir(joinpath(ROOT, "results")))
listed = [basename(point_path(ROOT, p.Jx, p.Jperp)) for p in POINTS]
Set(stored) == Set(listed) || error("results/ holds certificates $stored, listed $listed")

for p in POINTS
    model = frustrated_ladder(p.Jx, p.Jperp)
    path = point_path(ROOT, p.Jx, p.Jperp)
    fresh = check_point(path, model; n0 = p.n0, β0 = p.β0,
        params = (; Jx = p.Jx, Jperp = p.Jperp), model_dir = ROOT, sources = SOURCES,
        rp = frustrated_ladder_rp(model, p.Jx), spectra = full)
    println(basename(path), ": OK, gap > ", fresh["gap_lower_bound"],
        ", interval bound ", fresh["interval_bound_decimal"],
        full ? " (spectra replayed)" : " (fast)")
    flush(stdout)
end
