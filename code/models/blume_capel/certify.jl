# Core gap certificates for the spin-1 quantum Blume–Capel chain (BlumeCapel.blume_capel(D, g)).
#
# For every point in `RitzSeeds.RITZ_POINTS`, computes the complete verified spectrum of the
# 6-site ring and rigorous Rayleigh–Ritz upper bounds on the lowest 8 levels of each of the 14
# real symmetric blocks of the 12-site ring (core `RitzBounds`), combines them via
# `GapCertificates.coupled_seed_bounds`, adds a 10⁻⁸ defect pad (valid weakening for platform
# LAPACK variance), and writes `results/certificate_D<n>_<d>_g<n>_<d>_n6.json` and
# `results/partial_D<n>_<d>_g<n>_<d>_L12.json` via `GapCertificates.certify_point`, together
# with the verified `finite_bridge` for L = 4 (covering every even L ≥ 4).
#
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia \
#         code/models/blume_capel/certify.jl [D g] [--reuse-partial]
include(joinpath(@__DIR__, "src", "BlumeCapel.jl"))
include(joinpath(@__DIR__, "src", "RitzSeeds.jl"))
using .BlumeCapel, .RitzSeeds, CertifiedGaps.GapCertificates
using CertifiedGaps.VerifiedSpectra: verified_ring_spectrum
using CertifiedGaps.RitzBounds: write_partial_spectrum, read_partial_spectrum
using CertifiedGaps.Results: sha256_file
using LinearAlgebra

BLAS.set_num_threads(1)
const ROOT = @__DIR__

verify_frame_change() || error("exact Q(√2) frame-change identity failed")

pos = filter(a -> !startswith(a, "--"), ARGS)
isempty(pos) || length(pos) == 2 || error("pass either no positional args or D g")
selected(p) = isempty(pos) ||
    (p.D == parse(Rational{Int}, pos[1]) && p.g == parse(Rational{Int}, pos[2]))
coupled = filter(selected, RITZ_POINTS)
isempty(coupled) && error("no point selected; see RitzSeeds.RITZ_POINTS")

decimal(x) = Float64(parse(Rational{BigInt}, x))
const PAD = big(1) // 10^8
padded(ε) = ceil(BigInt, (ε + PAD) * big(10)^15) // big(10)^15

for p in coupled
    model = blume_capel(p.D, p.g)
    path = ritz_point_path(ROOT, p.D, p.g)
    partial = partial_spectrum_path(ROOT, p.D, p.g)
    reuse = "--reuse-partial" in ARGS && isfile(partial)
    seconds = @elapsed begin
        small = verified_ring_spectrum(model, p.n0)
        large = reuse ? read_partial_spectrum(partial) :
            doubled_ring_bounds(p.D, p.g; progress = true)
    end
    reuse || write_partial_spectrum(partial, large)
    seed = coupled_seed_bounds(model, p.n0, p.β0; small, large)
    seed = merge(seed, (; eps_s = padded(seed.eps_s), eps_t = padded(seed.eps_t)))
    cert = certify_point(path, model; n0 = p.n0, β0 = p.β0, params = (; D = p.D, g = p.g),
        model_dir = ROOT, sources = SOURCES, rp = blume_capel_rp(model), seed,
        record = Dict{String,Any}(
            "spectra_seconds" => seconds,
            "partial_spectrum" => Dict(
                "path" => basename(partial),
                "sha256" => sha256_file(partial),
                "reused" => reuse),
            "defect_padding" => string(PAD),
            "finite_bridge" => finite_bridge(p.D, p.g)))
    bound = max(parse(Rational{BigInt}, cert["gap_lower_bound"]),
        Rational{BigInt}(cert["interval_bound_decimal"]))
    all(b -> parse(Rational{BigInt}, b["gap_lower"]) >= bound, cert["finite_bridge"]) ||
        error("(D, g) = ($(p.D), $(p.g)): a bridged ring has a gap below the certified bound")
    row = certificate_row(cert)
    println(basename(path), ": (D, g) = ($(p.D), $(p.g)), (n0, β0) = ($(p.n0), $(p.β0)), ",
        "εₛ ≤ $(decimal(row["eps_s"])), εₜ ≤ $(decimal(row["eps_t"])), ",
        "gap > $(row["gap_lower_bound_decimal"]), ",
        "interval bound $(row["interval_bound_decimal"]), ",
        "$(round(seconds; digits = 1)) s")
    flush(stdout)
end
