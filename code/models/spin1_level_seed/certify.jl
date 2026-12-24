# Generate results/certificate.json and code/leaderboard/Leaderboard/SpinOneLevelSeedData.lean.
#
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/spin1_level_seed/certify.jl
include(joinpath(@__DIR__, "src", "Spin1LevelSeed.jl"))
Spin1LevelSeed.certify()
