# Verify the stored certificates; throws on any mismatch.
#
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/blbq_lifted_seed/check.jl
#     ... check.jl --full       # also recomputes the levels of the rings of 10, 12, 14 sites
#     ... check.jl theta_0      # only the named points
#
# The fast check verifies the hashes, the exact reflection-positivity identity, the trial energy,
# the complete spectra of the rings of 4, 6, 8 sites, the tail bounds and traces from the stored
# levels, and every exact condition of the seed.
include(joinpath(@__DIR__, "src", "BLBQLiftedSeed.jl"))
let ids = filter(!startswith("--"), ARGS)
    for id in (isempty(ids) ? sort!(collect(keys(BLBQLiftedSeed.POINTS))) : ids)
        BLBQLiftedSeed.check(id; full = "--full" in ARGS)
    end
end
