# Refreshes the provenance metadata of stored certificates (results/certificate_<h>.json)
# without changing any certified number.
#
#     julia --project=code/julia \
#         code/models/heisenberg_staggered_field/scripts/refresh_metadata.jl [h ...]
#
# Why: the certificates pin the model-local sources (src/, certify.jl, check.jl) by SHA-256, so
# adding the point h = 1/5 to src/common.jl invalidates the five earlier certificates, yet a
# fresh certify.jl run does not reproduce their numbers bit for bit (the verified radii of LAPACK
# eigenpairs vary between runs and platforms). The repository rule is that a certificate's
# numbers stay identical, so this script reuses the stored seed (εₛ, εₜ, the log Z enclosures
# and spectrum summaries of the original certify.jl run, which `check.jl --full` recomputes and
# compares) and re-derives everything else through the core: `certify_gap(...; seed)`
# re-verifies the exact RP identity and recomputes the model, RP and blocking records, the exact
# rational chain, the gap bound and the interval bound. It requires every value outside
# "metadata" to equal the stored one exactly (parsed with `parse_exact_json`, so integers and
# rationals compare as strings), and only then rewrites the metadata: `Results.model_metadata`
# with the default model-local sources, the original run configuration (`config`, including
# its run time) and, under `metadata_refresh`, the creation time and versions of the original
# run. Same approach as two_leg_tfim/scripts/refresh_metadata.jl.
include(joinpath(@__DIR__, "..", "src", "common.jl"))
using CertifiedGaps.Results: read_result, write_result, model_metadata, parse_exact_json
using JSON3

# The JSON text of `data` as write_result stores it, parsed back exactly.
exact(data) = parse_exact_json(sprint(JSON3.pretty, data))
without_metadata(d) = Dict(k => v for (k, v) in d if k != "metadata")

fields = isempty(ARGS) ? [h for h in FIELDS if h != 1 // 5] : parse_rational.(ARGS)
for h in fields
    path = certificate_path(h)
    stored = read_result(path, Dict{String,Any})   # integers stay integers on rewrite
    s = stored["seed"]
    haskey(s, "route") && error("$(basename(path)): unexpected seed route")
    kw = point(h)
    # The blocking record as the core builds it (the comparison below pins it to the stored one).
    spectral, c = GapCertificates._spectral(site_model(h), kw.blocking)
    seed = (; n0 = kw.n0, β0 = parse_rational(s["beta0"]),
        blocking = GapCertificates._blocking_record(kw.blocking, spectral, c),
        positive_transfer = "", eps_s = parse_rational(s["eps_s"]),
        eps_t = parse_rational(s["eps_t"]), log_partition = stored["log_partition"],
        spectra = stored["spectra"])
    cert = certify_gap(site_model(h); kw.n0, kw.β0, kw.params, kw.rp, kw.blocking, seed)
    exact(cert) == without_metadata(exact(stored)) ||
        error("$(basename(path)): the re-derived certificate differs from the stored one")
    old = stored["metadata"]
    metadata = model_metadata(ROOT, old["config"]; packages = (CertifiedGaps,),
        certified = true)
    metadata["metadata_refresh"] = Dict{String,Any}(
        "script" => "scripts/refresh_metadata.jl",
        "note" => "numbers of the original certify.jl run, unchanged; only the source and " *
                  "core hashes, versions and creation time were refreshed",
        "original_created_utc" => old["created_utc"],
        "original_julia" => old["julia"],
        "original_CertifiedGaps" => old["CertifiedGaps"])
    cert["metadata"] = metadata
    write_result(path, cert)
    without_metadata(exact(read_result(path, Dict{String,Any}))) ==
        without_metadata(exact(stored)) || error("$(basename(path)): rewrite changed a number")
    println(basename(path), ": metadata refreshed (", length(metadata["source_sha256"]),
        " model-local sources); every value outside \"metadata\" is unchanged; gap > ",
        cert["gap_lower_bound_decimal"], ", interval bound ", cert["interval_bound_decimal"])
end
