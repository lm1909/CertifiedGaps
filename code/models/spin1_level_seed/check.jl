# Verify the stored certificate; throws on any mismatch.
#
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/spin1_level_seed/check.jl
#     ... check.jl --full       # also recomputes the levels of the rings of 10, 12, 14 sites
#
# The fast check verifies the hashes, every rational condition that the Lean kernel checks, the
# Lean data file, and the three hypotheses of the Lean theorem: the traces and window counts of
# the rings of 4, 6, 8 sites from complete verified spectra, the window counts of the rings of
# 10, 12, 14 sites from the stored levels of blbq_lifted_seed, and the trial energy.
include(joinpath(@__DIR__, "src", "Spin1LevelSeed.jl"))
Spin1LevelSeed.check(; full = "--full" in ARGS)
