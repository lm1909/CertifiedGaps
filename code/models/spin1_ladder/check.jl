# Checker for the two-leg spin-1 Heisenberg ladder certificates (results/certificate_Jp*.json).
#
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia \
#         code/models/spin1_ladder/check.jl        # fast
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia \
#         code/models/spin1_ladder/check.jl --full # + fresh 8-rung Ritz bounds
#
# Re-verifies the exact Gaussian-integer Cartesian-to-Sz frame identity, source hashes, stored
# model, exact reflected RP identity, exact rational chain, interval bound, and fresh 4-rung
# spectrum + stored (or with --full, freshly recomputed) 8-rung selective Ritz bounds.
include(joinpath(@__DIR__, "src", "SpinOneLadder.jl"))
include(joinpath(@__DIR__, "src", "RitzSeeds.jl"))
using .SpinOneLadder, .RitzSeeds, CertifiedGaps.GapCertificates
using CertifiedGaps.VerifiedSpectra: verified_ring_spectrum
using CertifiedGaps.RitzBounds: read_partial_spectrum
using CertifiedGaps.Results: read_result, sha256_file
using LinearAlgebra

BLAS.set_num_threads(1)
const ROOT = @__DIR__
full = "--full" in ARGS

verify_cartesian_frame() || error("exact Gaussian-integer Cartesian-to-Sz identity failed")

stored = filter(f -> startswith(f, "certificate_"), readdir(joinpath(ROOT, "results")))
listed = [basename(ritz_point_path(ROOT, p.Jperp)) for p in RITZ_POINTS]
Set(stored) == Set(listed) || error("results/ holds certificates $stored, listed $listed")

for p in RITZ_POINTS
    model = spin1_ladder(p.Jperp)
    path = ritz_point_path(ROOT, p.Jperp)
    cert = read_result(path)
    record = cert["partial_spectrum"]
    partial = partial_spectrum_path(ROOT, p.Jperp)
    record["path"] == basename(partial) && record["sha256"] == sha256_file(partial) ||
        error("$(basename(partial)) is not the partial spectrum pinned by $(basename(path))")
    large = full ? doubled_ring_bounds(p.Jperp; progress = true) :
        read_partial_spectrum(partial)
    spectra = Dict(p.n0 => verified_ring_spectrum(model, p.n0), 2p.n0 => large)
    fresh = check_point(path, model; n0 = p.n0, β0 = p.β0, params = (; Jperp = p.Jperp),
        model_dir = ROOT, sources = SOURCES, rp = spin1_ladder_rp(model), spectra)
    println(basename(path), ": OK, gap > ", fresh["gap_lower_bound"],
        ", interval bound ", fresh["interval_bound_decimal"],
        ", defect upper ends from ", full ? "fresh" : "stored", " Ritz bounds ",
        "$(fresh["defect_s_upper"]), $(fresh["defect_t_upper"])")
    flush(stdout)
end
