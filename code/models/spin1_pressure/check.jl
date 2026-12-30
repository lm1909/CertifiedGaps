include(joinpath(@__DIR__, "src", "SpinOnePressure.jl"))
isempty(ARGS) || ARGS == ["--full"] || error("usage: check.jl [--full]")
SpinOnePressure.check(; full = !isempty(ARGS))
