# Core gap certificates for the frustrated two-leg spin-1/2 Heisenberg ladder.
#
# For every point in `FrustratedLadder.POINTS`, computes the complete verified spectra of the
# 4-rung (8-spin) and 8-rung (16-spin) rings via `GapCertificates.certify_point`, certifying a
# unique ground state and uniform spectral gap for every even L ≥ 4 rungs (N ≥ 8 spins, 4 | N).
#
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia \
#         code/models/frustrated_ladder/certify.jl [Jx Jperp]
include(joinpath(@__DIR__, "src", "FrustratedLadder.jl"))
using .FrustratedLadder, CertifiedGaps.GapCertificates
using LinearAlgebra

BLAS.set_num_threads(1)
const ROOT = @__DIR__

pos = filter(a -> !startswith(a, "--"), ARGS)
isempty(pos) || length(pos) == 2 || error("pass either no args or Jx Jperp")
selected(p) = isempty(pos) ||
    (p.Jx == parse(Rational{Int}, pos[1]) && p.Jperp == parse(Rational{Int}, pos[2]))
pts = filter(selected, POINTS)
isempty(pts) && error("no point selected; see FrustratedLadder.POINTS")

decimal(x) = Float64(parse(Rational{BigInt}, x))

for p in pts
    model = frustrated_ladder(p.Jx, p.Jperp)
    path = point_path(ROOT, p.Jx, p.Jperp)
    seconds = @elapsed cert = certify_point(path, model; n0 = p.n0, β0 = p.β0,
        params = (; Jx = p.Jx, Jperp = p.Jperp), model_dir = ROOT, sources = SOURCES,
        rp = frustrated_ladder_rp(model, p.Jx))
    row = certificate_row(cert)
    println(basename(path), ": (Jx, Jperp) = ($(p.Jx), $(p.Jperp)), ",
        "(n0, β0) = ($(p.n0), $(p.β0)), ",
        "εₛ ≤ $(decimal(row["eps_s"])), εₜ ≤ $(decimal(row["eps_t"])), ",
        "gap > $(row["gap_lower_bound_decimal"]), ",
        "interval bound $(row["interval_bound_decimal"]), ",
        "$(round(seconds; digits = 1)) s")
    flush(stdout)
end
