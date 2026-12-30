using LinearAlgebra

# Direct product-basis calculation for the test only. Use small integer tensors
# so the overlap and energy at each separation can be compared exactly.
function direct_correlations(a, b, n)
    term = M.integer_bond()
    trial = zeros(Int, 3^n, n)
    for k in 0:3^n-1
        sites = digits(k; base = 3, pad = n) .+ 1
        for j in 1:n
            v = tr(prod((i == j ? b : a)[sites[i]] for i in 1:n))
            iszero(v) || sum(2 .- sites) == 1 || error("trial charge differs")
            trial[k+1, j] = v
        end
    end
    h = zeros(Int, 3^n)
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
