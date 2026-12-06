# Produce the core-format certificates `results/certificate_d<num>_<den>.json` for the
# dimerized SU(3) (purely biquadratic spin-1) chain.
#
# Usage (from repository root):
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/su3_dimerized/certify.jl
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/su3_dimerized/certify.jl 9/10
include(joinpath(@__DIR__, "src", "SU3Dimerized.jl"))
using .SU3Dimerized, Printf
using CertifiedGaps.ExactArithmetic: parse_rational
const M = SU3Dimerized

function parse_arg_rat(s::AbstractString)
    parts = split(replace(s, "//" => "/"), "/")
    length(parts) == 2 || error("expected rational num/den, got $s")
    return parse(Int, parts[1]) // parse(Int, parts[2])
end

if abspath(PROGRAM_FILE) == @__FILE__
    deltas = isempty(ARGS) ? [p.first for p in M.ORDERED_POINTS] : [parse_arg_rat(a) for a in ARGS]
    for δ in deltas
        cert = M.certify(δ; progress = true)
        s = cert["seed"]
        @printf("delta=%s n0=%s beta0=%s eps_s=%.12g eps_t=%.12g gap > %s (interval %.10g) %.1fs\n",
            M.str(δ), s["n0"], s["beta0"], Float64(parse_rational(s["eps_s"])),
            Float64(parse_rational(s["eps_t"])), cert["gap_lower_bound_decimal"],
            cert["interval_bound_decimal"], cert["metadata"]["config"]["seconds"])
    end
end
