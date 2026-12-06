# Standalone checker for the dimerized SU(3) (purely biquadratic spin-1) chain certificates.
#
# Usage (from repository root):
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/su3_dimerized/check.jl [--full]
#
# Fast mode (default): checks exact biquadratic equivalence, recorded source hashes, model,
# exact reflected RP identity, seed metadata, and exact rational chain. `--full` also replays
# the complete verified spectra of the 2-cell and 4-cell rings from scratch.
include(joinpath(@__DIR__, "src", "SU3Dimerized.jl"))
using .SU3Dimerized
const M = SU3Dimerized

if abspath(PROGRAM_FILE) == @__FILE__
    full = "--full" in ARGS
    paths = M.result_paths()
    expected = sort([basename(M.certificate_path(p.first)) for p in M.ORDERED_POINTS])
    basename.(paths) == expected ||
        error("stored certificates do not match the certified points: got $(basename.(paths))")
    for path in paths
        r = M.check(path; full)
        println(basename(path), ": gap > ", r["gap_lower_bound"], " (interval ",
            r["interval_bound_decimal"], ")", full ? "; fresh defects <= " *
            "$(Float64(r["defect_s_upper"])), $(Float64(r["defect_t_upper"]))" : "")
    end
    println("All $(length(paths)) certificates verified", full ? " (full replay)." : ".")
end
