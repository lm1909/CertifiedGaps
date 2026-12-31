# Compare the two contractions of a small torus over integers. Drop the
# scalar of the heat gate and the factors 1/2 on all pair symmetrizers.
function matching(gate, count; offset = false)
    v = foldl(kron, fill(gate, count))
    offset || return v
    d = 4^count
    p = [1 + (2i % d) + i ÷ (d ÷ 2) for i in 0:d-1]
    return v[p, p]
end

function spin_raise(m)
    d = 4^m
    a = zeros(Int, d, d)
    for i in 0:d-1, j in 0:2m-1
        mask = 1 << j
        # The Marshall sign changes the raising operator on alternate bits.
        if (i & mask) == 0
            a[i+mask+1, i+1] = (-1)^j
        end
    end
    return a
end

@testset "spatial triplet on a finite Trotter torus" begin
    swap = [1 0 0 0; 0 0 1 0; 0 1 0 0; 0 0 0 1]
    v = [0, 1, 1, 0]
    j = v * v'
    for m in 1:3, c in (1, 2, 3)
        k = matching(j + c*I, m)
        w = matching(j + swap, m; offset = true)
        t = k * w
        for n in (2, 4)
            r = matching(I + c*j, n; offset = true)
            p = matching(I + swap, n)
            @test tr((p * r)^m) == tr(t^n)
        end
        a = spin_raise(m)
        @test t^2 * a == a * t^2
        # Numerical diagnostic of the multiplicity, independent of the
        # polynomial proof. The factors give a symmetric similar matrix.
        u = sqrt(Symmetric(Float64.(k)))
        vals = sort(abs.(eigvals(Symmetric(u * w * u))); rev = true)
        @test vals[1] > vals[2] > 0
        @test vals[2] ≈ vals[4]
    end
end
