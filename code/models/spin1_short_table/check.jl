# Verify the stored certificate; throws on any mismatch.
#
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/spin1_short_table/check.jl
#     ... check.jl --full       # also recomputes the low levels of the ring of ten sites
#
# The fast check verifies the hashes, every rational condition that the Lean kernel checks, the
# Lean data file, and from complete verified spectra of the rings of 4, 6, 8 sites the hypothesis
# TraceTable3 and the window counts on 6 and 8 sites.
include(joinpath(@__DIR__, "src", "Spin1ShortTable.jl"))
Spin1ShortTable.check(; full = "--full" in ARGS)
