# Recompute the extra partial spectra. Only needed to regenerate levels.json.
include(joinpath(@__DIR__, "..", "..", "blbq_lifted_seed", "src", "BLBQLiftedSeed.jl"))
include(joinpath(@__DIR__, "..", "src", "Sixteen.jl"))
Sixteen.generate()
