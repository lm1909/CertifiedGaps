# Screening scan of coupled seeds at n₀ = 10 sites (IDEAS.md, route 5): the verified 10-site
# spectrum, rigorous Rayleigh–Ritz upper bounds on the lowest `k` levels of every block of the
# 20-site ring (`RitzBounds.partial_ring_spectrum` on the site model, written to
# $TMPDIR/ritz20_<h>_k<k>.json.gz and reused), and `coupled_seed_bounds` with the interval bound
# `certified_gap_bound` on the β₀ grid 1/8 from 4 to 10. The defects are rigorous, but the scan
# writes no certificate: it found no field where the coupled seed beats the complete n₀ = 8
# seed (IDEAS.md), so none was certified.
#
#     julia --project=code/julia code/models/heisenberg_staggered_field/scripts/ritz_scan.jl \
#         '1//4' [k = 16]
include(joinpath(@__DIR__, "..", "src", "common.jl"))
using CertifiedGaps.RitzBounds, CertifiedGaps.VerifiedSpectra

h = parse_rational(ARGS[1])
k = parse(Int, get(ARGS, 2, "16"))
model = site_model(h)
small = verified_ring_spectrum(model, 10)
path = joinpath(get(ENV, "TMPDIR", tempdir()), "ritz20_$(tag(h))_k$k.json.gz")
if isfile(path)
    large = read_partial_spectrum(path)
else
    seconds = @elapsed large = partial_ring_spectrum(model, 20; howmany = k, dense_max = 1000,
        progress = true)
    println("20-site Ritz bounds: $(round(seconds; digits = 1)) s")
    write_partial_spectrum(path, large)
end
best = (0.0, 0 // 1)
for β in (4 // 1):(1 // 8):(10 // 1)
    s = coupled_seed_bounds(model, 10, β; small, large)
    b = certified_gap_bound(s.eps_s, s.eps_t, β).bound
    println("β=$β εs=$(Float64(s.eps_s)) εt=$(Float64(s.eps_t)) bound=$b")
    b !== nothing && b > best[1] && (global best = (b, β))
end
println("best coupled seed at h = $h: bound $(best[1]) at β₀ = $(best[2])")
