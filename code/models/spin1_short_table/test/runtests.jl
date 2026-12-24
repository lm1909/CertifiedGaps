# Unit and regression tests. From the repository root:
#
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia \
#         code/models/spin1_short_table/test/runtests.jl
using LinearAlgebra, Random, SparseArrays, Test
include(joinpath(@__DIR__, "..", "src", "Spin1ShortTable.jl"))
const S = Spin1ShortTable
using .Spin1ShortTable.Rules, .Spin1ShortTable.Design
const R = Spin1ShortTable.Rules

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

@testset "exponential enclosures" begin
    # The enclosures are far tighter than 256 bits near 0: compare at 4096 bits.
    setprecision(BigFloat, 4096) do
        for y in Q[-40, -31, -20, -7 // 3, -1 // 10^6, 0, 1 // 3, 5, 20, 40]
            e = exp(BigFloat(y))
            @test exp_lo(y) <= e <= exp_hi(y)
        end
    end
    @test exp_hi(Q(1, 2)) - exp_lo(Q(1, 2)) < 1 // big(10)^40
    # Far out the bounds are loose but stay positive and ordered.
    @test 0 <= exp_lo(Q(-40)) && exp_hi(Q(-40)) < 1 // big(10)^17
end

@testset "polynomials" begin
    f = filter_poly(2, Q[-1 // 3, 0, 1])
    v, x = Q(7, 5), Q(-4, 9)
    @test peval(f, x) == x^4 * (x^2 - 1 // 3)^2
    @test peval(upper_poly(v, f, 10), x) == x^10 + (v^2 - x^2) * peval(f, x)
    @test upper_poly(v, f, 10)[11] == 0          # the coefficient of X^10 cancels
    h = filter_poly(3, Q[2 // 7, 0, 1])
    @test peval(lower_poly(h, 10), x) == peval(h, x) - x^10
    @test lower_poly(h, 10)[11] == 0
    # pairing_bound: the right side of every coefficient, `nothing` when it is missing
    lo(k) = k == 1 ? Q(2) : nothing
    hi(k) = k <= 1 ? Q(3) : nothing
    @test pairing_bound(Q[1, -1], lo, hi) == 3 - 2
    @test pairing_bound(Q[-1, 0], lo, hi) === nothing
    @test pairing_bound(Q[0, 5, 0], lo, hi) == 15
    @test lin_bound((1, -2), [Q(0), Q(1)], [Q(4), nothing]) == 4 - 2
    @test lin_bound((1, 2), [Q(0), Q(1)], [Q(4), nothing]) === nothing
end

@testset "cap check" begin
    p = filter_poly(2, Q[-1 // 4, 0, 1])         # x⁴(x² − 1/4)², roots 0 and ±1/2
    B = Q(1, 100)
    v = Q(8, 10)
    @test cap_check(p, v, B)
    @test all(peval(p, Q(s * (8 + k), 10)) > B for s in (-1, 1), k in 0:40)
    @test !cap_check(p, Q(6, 10), B)             # p(0.6) < B
    @test !cap_check(p, Q(3, 10), Q(-1))         # inside the largest root: a derivative is negative
end

@testset "next length on synthetic sectors" begin
    rng = MersenneTwister(7)
    x = [Q[9 // 10, 1 // 3, -1 // 5, 1 // 20], Q[2 // 5, -3 // 10, 1 // 8],
        Q[7 // 10, -3 // 5, 1 // 4]]
    moment(s, n) = sum(y -> y^n, x[s])
    trace(g, n) = sum(COEFF[g][s] * moment(s, n) for s in 1:3)
    @test all(sum(INV[s][g] * COEFF[g][t] for g in 1:3) == (s == t) for s in 1:3, t in 1:3)
    center = Dict((g, n) => round_to(Float64(trace(g, n)), 9) for n in (4, 6, 8) for g in 1:3)
    C = propose_next(centered_table(center, Q(1, 10^8)), [4, 6, 8], 10)
    @test valid(C)
    for s in 1:3
        @test sector_lo(C, s, 6) <= moment(s, 6) <= sector_hi(C, s, 6)
        @test sector_hi(C, s, 5) === nothing
        @test all(abs(y) < C.cap[s] for y in x[s])
        @test R.next_lo(C, s) <= moment(s, 10) <= R.next_hi(C, s)
    end
    @test all(trace_lo(C, g) <= trace(g, 10) <= trace_hi(C, g) for g in 1:3)
    # A cap below the largest eigenvalue is rejected.
    bad = NextLength(C.bounds, C.lengths, C.next, C.cap_filter, (Q(8, 10), C.cap[2], C.cap[3]),
        C.upper, C.lower)
    @test !valid(bad)
end

@testset "tail enclosure on a synthetic spectrum" begin
    rng = MersenneTwister(11)
    E = sort!(vcat([-3.0, -2.2, -2.2, -2.2, -1.4], -1.0 .+ 6 .* rand(rng, 400)))
    β, β′, shift = Q(21, 2), Q(3), Q(3)
    Z(b) = sum(e -> exp(-BigFloat(b) * (BigFloat(e) + BigFloat(shift))), E)
    U = round_up(Q(Z(β′)), 9)
    C = propose_enclosure(E, β, β′, 7, 2, shift, U, Q(Z(β)) - 1 // 10^5, Q(Z(β)) + 1 // 10^5)
    @test valid(C)
    @test C.lo <= listed_lo(C, β) <= Z(β) <= listed_hi(C, β) + C.T <= C.hi
    @test C.levels[2].m == 3
    # every listed window holds its eigenvalues
    @test all(count(e -> abs(Q(e) - l.c) < l.ρ, E) >= l.m for l in C.levels)
    smaller(T) = LevelEnclosure(C.levels, β, β′, 7, 2, shift, U, T, C.lo, C.hi)
    @test !valid(smaller(C.T / 2))
    overlap = LevelEnclosure([C.levels; Level(C.levels[1].c, C.levels[1].ρ, 1)], β, β′, 7, 2,
        shift, U, C.T, C.lo, C.hi)
    @test !valid(overlap)                        # windows must be separated
    @test !valid(LevelEnclosure(C.levels, β, β′, 3, 1, shift, U, C.T, C.lo, C.hi))
end

@testset "stored certificate" begin
    cert = S.read_exact_json(S.CERTIFICATE)
    d = S.decode(cert)
    @test S.verify_rules(d)
    @test S.lean_data(d) == read(S.LEAN_DATA, String)
    @test sum(length(C.levels) for C in values(d.enclosures)) == 51
    # The rings of 4 and 6 sites against an independent dense diagonalization.
    for n in (4, 6), g in 1:3
        E = eigvals(Hermitian(dense_ring(n, SEAM[g])))
        z = sum(e -> exp(-3 * (e + Float64(S.KAPPA) * n)), E)
        @test abs(z - Float64(d.center[(g, n)])) < 1e-6
        n == 6 || continue
        C = d.enclosures[(g, n)]
        @test all(count(e -> abs(e - Float64(l.c)) < Float64(l.ρ), E) == l.m for l in C.levels)
        z60 = sum(e -> exp(-10.5 * (e + Float64(S.KAPPA) * n)), E)
        @test Float64(C.lo) < z60 < Float64(C.hi)
    end
    # Verified counts: the stored windows pass, an inflated multiplicity fails.
    levels = ntuple(g -> S.ring_levels(6, g), 3)
    @test all(all(k .>= [l.m for l in d.enclosures[(g, 6)].levels])
              for (g, k) in enumerate(S.verify_counts(d, levels, 6)))
    w = d.enclosures[(1, 6)].levels[1]
    @test S.verified_count(levels[1], Level(w.c, w.ρ, w.m)) == 1
    @test S.verified_count(levels[1], Level(w.c + 1 // 100, w.ρ, w.m)) == 0
end
