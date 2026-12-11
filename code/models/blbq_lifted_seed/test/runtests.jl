# Unit and regression tests. From the repository root:
#
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia \
#         code/models/blbq_lifted_seed/test/runtests.jl
using LinearAlgebra, Random, SparseArrays, Test
include(joinpath(@__DIR__, "..", "src", "BLBQLiftedSeed.jl"))
const B = BLBQLiftedSeed
using .BLBQLiftedSeed.TwistedRings, .BLBQLiftedSeed.TraceTable, .BLBQLiftedSeed.TrialEnergy
using .BLBQLiftedSeed: LiftedSeed

const ϑ = -1 // 10
const SEAM = (0.0, Float64(π), 2π / 3)

"Independent dense ring: all bonds by Kronecker products, the twist e^{iθ S^z} on the seam only."
function dense_ring(n, θ)
    s = sqrt(2.0)
    Sp = [0 s 0; 0 0 s; 0 0 0]
    S = (complex((Sp + Sp') / 2), (Sp - Sp') / 2im, complex(diagm([1.0, 0.0, -1.0])))
    at(A, j) = kron(sparse(I, 3^(j - 1), 3^(j - 1)), sparse(A), sparse(I, 3^(n - j), 3^(n - j)))
    U = Diagonal(cis.(θ .* [1, 0, -1]))
    H = spzeros(ComplexF64, 3^n, 3^n)
    for j in 1:n
        X = sum(at(A, j) * at(j == n ? U * A * U' : A, j == n ? 1 : j + 1) for A in S)
        H += cos(float(ϑ)) * X + sin(float(ϑ)) * X * X
    end
    return Matrix(H)
end

const c = Couplings(ϑ)
const FULL = Dict(n => ntuple(g -> full_levels(n, c, g), 3) for n in (4, 6, 8))

@testset "reflection positivity" begin
    w = B.verify_rp(ϑ)
    @test B.inf(w.linear) > 1.04 && B.inf(w.quadratic) > 0.099
    @test_throws ErrorException B.verify_rp(1 // 10)
    X = integer_bond()
    @test eigvals(Symmetric(float(X))) ≈ [-2; fill(-1, 3); fill(1, 5)]
    @test all(i -> i >= 0, eigvals(Hermitian(let h = cos(0.1) * X - sin(0.1) * X^2
        V = [-1 0 1; -im 0 -im; 0 sqrt(2) 0] / sqrt(2)
        hc = kron(V, V) * h * kron(V, V)'
        R = [-hc[3(a-1)+b, 3(a2-1)+b2] for a in 1:3, a2 in 1:3, b in 1:3, b2 in 1:3]
        reshape(R, 9, 9)
    end)) .+ 1e-12)
end

@testset "complete twisted spectra" begin
    for n in (4, 6), g in 1:3
        E = sort!(reduce(vcat, [repeat(l.center, l.multiplicity) for l in FULL[n][g]]))
        @test length(E) == 3^n
        @test E ≈ eigvals(Hermitian(dense_ring(n, SEAM[g]))) atol = 1e-11
        @test maximum(l.radius for l in FULL[n][g]) < 1e-9
    end
end

@testset "partial levels" begin
    partial = ntuple(g -> partial_levels(8, c, g; howmany = M -> 6, Mmax = 2), 3)
    for g in 1:3, l in partial[g]
        exact = only(f for f in FULL[8][g] if (f.M, f.m) == (l.M, l.m))
        @test l.multiplicity == exact.multiplicity
        @test l.center ≈ sort(exact.center)[1:length(l.center)] atol = 1e-10
        @test 0 < l.radius < 1e-7
    end
    # The tail covers the levels left out of the list.
    κ = Q(8, 5)
    shorter = [RingData(n, FULL[n]) for n in (4, 6)]
    ring, complete = RingData(8, partial), RingData(8, FULL[8])
    for β′ in Q.((1, 3 // 2))
        tail = set_tail!(ring, shorter, β′, κ)
        for β in Q.((2, 3, 6)), g in 1:3
            lo, hi = trace_bounds(ring, β, κ)[g]
            l, h = trace_bounds(complete, β, κ)[g]
            @test lo <= h && l <= hi
        end
        exact = sector_bounds(trace_bounds(complete, β′, κ))
        @test all(s -> tail.extrapolated[s][1] <= exact[s][2] &&
                       exact[s][1] <= tail.extrapolated[s][2], 1:3)
    end
    @test_throws ErrorException trace_bounds(ring, Q(1), κ)        # β below β′
    @test_throws ErrorException set_tail!(ring, shorter[1:1], Q(1), κ)
end

@testset "enclosed levels of a random matrix" begin
    rng = MersenneTwister(1)
    A = randn(rng, ComplexF64, 60, 60)
    A = (A + A') / 2
    e = eigen(Hermitian(A))
    V = e.vectors[:, 3:7] .+ 1e-7 .* randn(rng, ComplexF64, 60, 5)
    r = TwistedRings.enclose_levels(sparse(A), V, e.values[3:7], Q(0), Q(opnorm(abs.(A)) + 1))
    @test 1e-8 < r < 1e-3
    shifted = e.values[3:7] .+ 1e-3
    @test TwistedRings.enclose_levels(sparse(A), V, shifted, Q(0), Q(opnorm(abs.(A)) + 1)) >= 1e-3
end

@testset "filters and extrapolation" begin
    λ = [1.0, -0.8, 0.5, 0.3, -0.2]
    moments = Dict(n => (x = Q(sum(λ .^ n)); (x - Q(1, 10^12), x + Q(1, 10^12)))
                   for n in 4:2:10)
    cap = best_cap(moments, 10)
    @test 1 < cap.v < 1.05
    lo, hi = extrapolate(moments, 10, cap.v)
    @test lo <= sum(λ .^ 12) <= hi && hi - lo < 0.05
    p = filter_poly(cap.a, cap.q)
    @test !cap_valid(p, Q(9, 10), pairing_upper(p, moments))
end

@testset "trial energy" begin
    rng = MersenneTwister(2)
    # The AKLT tensor (real in the S^z basis) plus noise.
    aklt = zeros(2, 3, 2)
    aklt[1, 1, 2], aklt[2, 3, 1] = sqrt(2 / 3), -sqrt(2 / 3)
    aklt[1, 2, 1], aklt[2, 2, 2] = -sqrt(1 / 3), sqrt(1 / 3)
    ints = round.(BigInt, vec(aklt .+ 0.1 .* randn(rng, 2, 3, 2)) .* 2.0^TENSOR_BITS)
    A = tensor_from_integers(ints, 2)
    for L in (4, 6)
        ψ = map(CartesianIndices(ntuple(_ -> 3, L))) do s
            tr(prod(A[:, t, :] for t in reverse(Tuple(s))))        # first site slow
        end |> vec
        e = real(dot(ψ, dense_ring(L, 0.0) * ψ)) / dot(ψ, ψ)
        bound = energy_upper(A, c, L)
        @test e <= bound && bound - e < 1e-8
    end
end

@testset "stored certificate $id" for id in keys(B.POINTS)
    cert = B.read_exact_json(B.certificate_path(id))
    table = B.sector_table(B.decode_bounds(cert["traces"]))
    εs, εt = B.parse_rational.((cert["seed"]["eps_s"], cert["seed"]["eps_t"]))
    S = B.decode_seed(cert["lifted_seed"], εs, εt)
    @test isempty(LiftedSeed.check_seed(table, S))
    worse = (εs = εs - 1 // 1000, εt = εt - 1 // 1000, D = S.D * 99 // 100, Rq = S.Rq * 9 // 10,
        cap = (S.cap[1] - 1 // 1000, S.cap[2], S.cap[3]), τ = S.τ * 99 // 100)
    for key in keys(worse)
        @test !isempty(LiftedSeed.check_seed(table, merge(S, NamedTuple{(key,)}((worse[key],)))))
    end
end

@testset "exact traces of the spin-1 certificate" begin
    # 49/4 and κ = 700741/500000 are the parameters of `code/models/spin1`, whose integer
    # calculation shares no code with the spectra here.
    κ, β = Q(700741, 500000), Q(49, 4)
    data, _ = B.rings(B.Point(0 // 1, κ, β, Q[2, 3], 12, 2, 1, 1),
        n -> ntuple(g -> B.read_levels(B.level_path("theta_0", n, g), 0 // 1, n, g), 3))
    file = joinpath(@__DIR__, "..", "..", "..", "..", "data", "models", "spin1", "source1.json")
    rows = B.read_exact_json(file)["certificates"]
    compared = 0
    for ring in data
        z = trace_bounds(ring, β, κ)
        for g in 1:3
            row = filter(r -> (B.int(r["n"]), B.int(r["twist"])) == (ring.n, g - 1), rows)
            isempty(row) && continue
            lo, hi = B.parse_rational.((only(row)["lower"], only(row)["upper"]))
            @test z[g][1] <= hi && lo <= z[g][2]
            @test z[g][2] - z[g][1] < 1e-3
            compared += 1
        end
    end
    @test compared >= 10
end

@testset "level files" begin
    mktempdir() do dir
        levels = partial_levels(6, c, 1; howmany = M -> 3, Mmax = 1)
        path = B.write_levels(joinpath(dir, "x.json.gz"), ϑ, 6, 1, levels)
        @test length(B.read_levels(path, ϑ, 6, 1)) == length(levels)
        @test_throws ErrorException B.read_levels(path, ϑ, 6, 2)
        @test_throws ErrorException B.read_levels(path, 0 // 1, 6, 1)
        @test_throws ErrorException B.write_levels(path, ϑ, 6, 1, [levels; levels[1]])
    end
end
