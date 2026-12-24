# Unit and regression tests. From the repository root:
#
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia \
#         code/models/spin1_level_seed/test/runtests.jl
using LinearAlgebra, Random, SparseArrays, Test
include(joinpath(@__DIR__, "..", "src", "Spin1LevelSeed.jl"))
const M = Spin1LevelSeed
using .Spin1LevelSeed.Spin1ShortTable.Rules
const R = Spin1LevelSeed.Spin1ShortTable.Rules

const SEAM = (0.0, Float64(π), 2π / 3)

"Independent dense ring: all bonds by Kronecker products, the twist e^{iθ S^z} on the seam only."
function dense_ring(n, θ)
    s = sqrt(2.0)
    Sp = [0 s 0; 0 0 s; 0 0 0]
    spin = (complex((Sp + Sp') / 2), (Sp - Sp') / 2im, complex(diagm([1.0, 0.0, -1.0])))
    at(A, j) = kron(sparse(I, 3^(j - 1), 3^(j - 1)), sparse(A), sparse(I, 3^(n - j), 3^(n - j)))
    U = Diagonal(cis.(θ .* [1, 0, -1]))
    H = spzeros(ComplexF64, 3^n, 3^n)
    for j in 1:n
        H += sum(at(A, j) * at(j == n ? U * A * U' : A, j == n ? 1 : j + 1) for A in spin)
    end
    return Matrix(H)
end

@testset "fixed-point exponentials" begin
    S = big(10)^13
    setprecision(BigFloat, 512) do
        for (bn, bd) in ((29, 2), (2, 1), (3, 1), (4, 1)), e in big.([-27586206896551, -5 * 10^12,
                -1, 0, 1, 123456789012, 7 * 10^13, 27586206896551, 3 * 10^14, 10^16])
            y = -BigFloat(bn) / bd * BigFloat(e) / S
            y <= 40 || continue
            w = BigFloat(WSCALE) * exp(y)
            lo, hi = w_lo(bn, bd, S, e), w_hi(bn, bd, S, e)
            @test lo <= w <= hi
            # tight for moderate exponents (the Taylor remainder grows with |y|); below −40
            # the lower bound is 0
            abs(y) <= 10 && @test hi - lo <= 4 + w * big"1e-18"
            y < -40 && @test lo == 0
        end
    end
    # e^0 = 1 within three units, and the two recursions bracket the Taylor polynomial
    @test WSCALE - 3 <= w_lo(1, 1, S, big(0)) <= WSCALE <= w_hi(1, 1, S, big(0)) <= WSCALE + 3
    @test R.lo_aux(big(1), big(1), 40, WSCALE) <= R.hi_aux(big(1), big(1), 40, 2WSCALE)
end

"A list of levels in the layout of `TwistedRings.Levels`, for the window functions."
fake(E, radius, mult) = (; center = E, radius = Q(radius), multiplicity = mult)

@testset "windows and counts" begin
    levels = [fake([-3.0, -2.5, -2.5 + 2e-12, -1.0], 1 // 10^11, 2), fake([-2.75], 1 // 10^12, 1)]
    w = M.windows(levels)
    @test [x.m for x in w] == [2, 1, 4, 2]             # the two close levels share a window
    @test all(w[i].hi <= w[i+1].lo for i in 1:length(w)-1)
    @test all(M.verified_count(levels, x) == x.m for x in w)
    # a window that cuts an enclosure counts nothing from it
    @test M.verified_count(levels, Window(w[1].lo + 150, w[1].hi, 2)) == 0
end

@testset "enclosure on a synthetic spectrum" begin
    rng = MersenneTwister(5)
    E = sort!(vcat([-3.0, -2.2, -2.2, -2.2, -1.4], -1.0 .+ 6 .* rand(rng, 400)))
    n = 2
    Z(b) = sum(e -> exp(-BigFloat(b) * (BigFloat(e) + BigFloat(M.KAPPA * n))), E)
    levels = [fake(E[1:40], 1 // 10^11, 1)]
    wins = M.windows(levels)
    U = M.round_up(Q(Z(3)), 9)
    C = M.enclose(wins, n, Q(29, 2), Q(3), U)
    @test valid(C)
    @test C.lo <= Z(29 // 2) <= C.hi
    @test (C.p, C.q) == (29, 6)
    @test wins[2].m == 3
    bad(T) = FixedEnclosure(C.windows, C.S, C.shift, C.bn, C.bd, C.bn′, C.bd′, C.p, C.q, C.U, T,
        C.lo, C.hi)
    @test !valid(bad(C.T / 2))
    swapped = FixedEnclosure(reverse(C.windows), C.S, C.shift, C.bn, C.bd, C.bn′, C.bd′, C.p, C.q,
        C.U, C.T, C.lo, C.hi)
    @test !valid(swapped)                        # the windows must be in increasing order
    wrong = FixedEnclosure(C.windows, C.S, C.shift, C.bn, C.bd, C.bn′, C.bd′, 4, 1, C.U, C.T, C.lo,
        C.hi)
    @test !valid(wrong)                          # p/q must be β/β′
end

@testset "stored certificate" begin
    cert = M.read_exact_json(M.CERTIFICATE)
    d = M.decode(cert)
    @test M.verify_rules(d)
    @test M.lean_data(d) == read(M.LEAN_DATA, String)
    @test sum(length, values(d.windows)) == 3010
    # The seed of the record `partial_spectra`: (56, 667/32) with defects below the record's.
    S = M.stored_seed()
    @test 2 * S.q * S.r == 56 && M.BETA0 * S.l // S.j == 667 // 32
    @test S.εs <= 83823633 // big(10)^10 && S.εt <= 16132177 // big(10)^9
    # The rings of 4 and 6 sites against an independent dense diagonalization.
    for n in (4, 6), g in 1:3
        E = eigvals(Hermitian(dense_ring(n, SEAM[g])))
        for b in M.SHORT_BETAS
            z = sum(e -> exp(-b * (e + Float64(M.KAPPA) * n)), E)
            @test abs(z - Float64(d.short[(b, n)][g])) < 1e-7 * max(1, z)
        end
        for w in d.windows[(g, n)]
            @test count(e -> w.lo - 100 < e * 1e13 < w.hi + 100, E) == w.m
        end
        z0 = sum(e -> exp(-14.5 * (e + Float64(M.KAPPA) * n)), E)
        C = d.final[n][g]
        @test Float64(C.lo) < z0 < Float64(C.hi)
    end
    # A changed window breaks the rules.
    w = d.windows[(1, 14)][1]
    d.windows[(1, 14)][1] = Window(w.lo, w.hi, w.m + 1)
    @test_throws ErrorException M.verify_rules(d)
end
