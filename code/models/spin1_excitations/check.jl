include(joinpath(@__DIR__, "src", "SpinOneExcitations.jl"))
all(==("--full"), ARGS) || error("expected no arguments or --full")
SpinOneExcitations.check(; full = "--full" in ARGS)
