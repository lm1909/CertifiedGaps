# Generate results/certificate.json and code/leaderboard/Leaderboard/SpinOneShortTableData.lean.
#
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/spin1_short_table/certify.jl
include(joinpath(@__DIR__, "src", "Spin1ShortTable.jl"))
Spin1ShortTable.certify()
