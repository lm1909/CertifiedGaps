"""Additional partial spectra of twisted 16-site rings using the 14-site block code."""
module Sixteen

using ..BLBQLiftedSeed.TwistedRings
using ..BLBQLiftedSeed.TwistedRings: enclose_levels, matrix_error
using CertifiedGaps.ExactArithmetic: RationalBig as Q, parse_rational
using CertifiedGaps.Results: read_exact_json, write_result
using CertifiedGaps.VerifiedSpectra: _gamma
using KrylovKit, Random

const N = 16
const PATH = joinpath(dirname(@__DIR__), "results", "levels.json")

# One or two states in the blocks most important to the traces. All other states
# enter via the mass bound from shorter rings, including entire omitted blocks.
const COMMON = [(0, 0), (0, 8), (1, 8), (0, 7), (1, 0), (1, 7), (2, 0), (0, 1)]
const SELECTION = ([COMMON; (1, 1)], COMMON, [COMMON; (1, 9); (1, 1)])

function solve(t, c, g, M, m, mult)
    A = block(t, c, g, M, m)
    x = randn(MersenneTwister(1000M + m), ComplexF64, size(A, 1))
    k = (M, m) == (0, 0) ? 2 : 1
    vals, vecs, _ = eigsolve(v -> A' * v, x, k, :SR; ishermitian = true,
        krylovdim = 28, tol = 1e-10, maxiter = 40, verbosity = 0)
    V, Λ = hcat(vecs[1:k]...), Float64.(real.(vals[1:k]))
    r = enclose_levels(A, V, Λ, matrix_error(c, N), N * c.absnorm * (1 + _gamma(128)))
    return Levels(Λ, r, mult, M, m, false)
end

"Recompute the selected blocks, with a residual and Gram matrix check on every Ritz list."
function spectra()
    t, c = RingTable(N), Couplings(0 // 1)
    return ntuple(3) do g
        allowed = Dict((a, b) => d for (a, b, d) in block_list(N, g))
        map(SELECTION[g]) do (M, m)
            seconds = @elapsed l = solve(t, c, g, M, m, pop!(allowed, (M, m)))
            println("n=16 g=$g M=$M m=$m E=$(l.center) ± $(Float64(l.radius)) ",
                round(seconds; digits = 1), "s")
            flush(stdout)
            GC.gc()
            l
        end
    end
end

function encode(l)
    return Dict("M" => string(l.M), "m" => string(l.m), "radius" => string(l.radius),
        "centers" => string.(Q.(l.center)))
end

"Write the levels with exact rational centers and radii, deriving multiplicities at read time."
function generate(path = PATH)
    data = spectra()
    write_result(path, [encode.(ls) for ls in data])
    read_levels(path)
    return path
end

"Validate the block selection and recover the binary64 centers without rounding."
function read_levels(path = PATH)
    tables = read_exact_json(path)
    length(tables) == 3 || error("expected three twists")
    return ntuple(3) do g
        allowed = Dict((a, b) => d for (a, b, d) in block_list(N, g))
        levels = map(tables[g]) do row
            M, m = parse(Int, row["M"]), parse(Int, row["m"])
            r = parse_rational(row["radius"])
            v = parse_rational.(row["centers"])
            r >= 0 && !isempty(v) && Q.(Float64.(v)) == v || error("bad level data")
            Levels(Float64.(v), r, pop!(allowed, (M, m)), M, m, false)
        end
        [(l.M, l.m) for l in levels] == SELECTION[g] || error("unexpected blocks")
        levels
    end
end

end
