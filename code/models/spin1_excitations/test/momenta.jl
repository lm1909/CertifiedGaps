using LinearAlgebra

# Direct product-basis calculation for the test only. Use integer tensors
# so the overlap and energy at each separation can be compared exactly.
function direct_correlations(a, b, n)
    term = M.integer_bond()
    trial = zeros(eltype(a[1]), 3^n, n)
    # Cyclicity puts the insertion first. Reuse pairs for the full-size tensor.
    ba = [x * y for x in b, y in a]
    aa = [x * y for x in a, y in a]
    for k in 0:3^n-1
        sites = digits(k; base = 3, pad = n) .+ 1
        for j in 1:n
            if n == 4
                p, q, r, s = circshift(sites, 1 - j)
                v = dot(ba[p, q]', aa[r, s])
            else
                v = tr(prod((i == j ? b : a)[sites[i]] for i in 1:n))
            end
            iszero(v) || sum(2 .- sites) == 1 || error("trial charge differs")
            trial[k+1, j] = v
        end
    end
    h = zeros(eltype(trial), 3^n)
    for k in 0:3^n-1, i in 1:n
        j = mod1(i + 1, n)
        x, y = k ÷ 3^(i-1) % 3, k ÷ 3^(j-1) % 3
        for u in 0:2, v in 0:2
            m = k + (u - x) * 3^(i-1) + (v - y) * 3^(j-1)
            h[m+1] += term[3u+v+1, 3x+y+1] * trial[k+1, 1]
        end
    end
    return trial' * trial[:, 1], trial' * h
end

@testset "stored trial against exact four-site amplitudes" begin
    data = read_exact_json(M.PATH)
    function matrices(key)
        t = reshape(parse.(BigInt, data[key]), 24, 3, 24)
        return [t[:, s, :] for s in 1:3]
    end
    w, h = direct_correlations(matrices("A"), matrices("B"), 4)
    norm, energy = M.correlations(M.read_trial(), S.SHIFT, [4])[4]
    scale = big(2)^(2 * 4 * 30)
    @test w[1] > 0
    for i in eachindex(norm)
        a = w[i] // scale
        b = h[i] // scale + 4 * S.SHIFT * a
        @test Q(inf(norm[i])) <= a <= Q(sup(norm[i]))
        @test Q(inf(energy[i])) <= b <= Q(sup(energy[i]))
    end
end

@testset "shifted matrix elements of a charged insertion" begin
    a = [[0 0; 1 0], [1 0; 0 -2], [0 -1; 0 0]]
    b = [[1 0; 0 2], [0 -1; 0 0], zeros(Int, 2, 2)]
    input = ([Float64.(v) for v in a], [Float64.(v) for v in b], [0, 1])
    shift = Q(5, 4)
    t = M.correlations(input, shift, [4, 6])
    for n in (4, 6)
        weights, energies = direct_correlations(a, b, n)
        for i in 1:n÷2+1
            u, v = t[n][1][i], t[n][2][i]
            @test inf(u) <= weights[i] <= sup(u)
            @test inf(v) <= energies[i] + shift*n*weights[i] <= sup(v)
            @test max(radius(u), radius(v)) < 1e-5
        end
        for l in 1:n÷2-1
            # At these lengths twice every cosine is integral.
            c = round.(Int, [2cospi((1 + 2l / n) * d) for d in 0:n-1])
            z = dot(c, energies) // dot(c, weights) + n * shift
            y = M.rayleigh(t, n, l)
            @test inf(y) <= z <= sup(y)
        end
    end
    @test_throws ErrorException M.rayleigh(t, 6, 0)
    @test_throws ErrorException M.rayleigh(t, 6, 3)
end
