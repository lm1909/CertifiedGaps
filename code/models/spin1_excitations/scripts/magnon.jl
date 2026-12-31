# Optional floating-point search for the variational tensors. Write a candidate
# to a new file. The certificate uses the stored tensors and needs no search.
include(joinpath(@__DIR__, "..", "..", "blbq_lifted_seed", "src", "BLBQLiftedSeed.jl"))
using .BLBQLiftedSeed: read_trial, integer_bond
using CertifiedGaps.Results: write_result
using LinearAlgebra

transfer(A, W) = sum(a * W * a' for a in A)

# Solve the least squares problem [Q,A^s] = m_s A^s with Tr Q = 0.
# Discard tiny forbidden entries after diagonalizing the virtual generator.
function charge_basis(A)
    w = size(A[1], 1)
    g = Matrix(1.0I, w, w)
    D, b = zeros(w^2, w^2), zeros(w, w)
    for (s, a) in enumerate(A)
        D .+= kron(g, a' * a) + kron(a * a', g) - kron(a, a) - kron(a', a')
        b .+= (2 - s) * (a * a' - a' * a)
    end
    D .+= vec(g) * vec(g)'
    m = reshape(Symmetric(D) \ vec(b), w, w)
    e = eigen(Symmetric((m + m') / 2))
    q = round.(Int, e.values .+ 0.5)
    bmat = [e.vectors' * a * e.vectors for a in A]
    return [bmat[s] .* ((q .- q') .== 2 - s) for s in 1:3], q
end

function fixed_points(A, count, rescale = normalize)
    w = size(A[1], 1)
    L = R = Matrix(1.0I, w, w)
    for _ in 1:count
        R = rescale(transfer(A, R))
        L = rescale(transfer(transpose.(A), L))
    end
    return L, R
end

function background(w)
    T = read_trial("theta_0")
    A, q = charge_basis([T[:, s, :] for s in 1:3])
    L, R = fixed_points(A, 250, x -> x / norm(x))
    # Both fixed points approximate the Schmidt matrix in this gauge.
    U = eigen(Symmetric(R + 0.05L)).vectors[:, end:-1:1]
    r = round.(Int, diag(U' * Diagonal(q) * U))[1:w]
    C = [(U' * a * U)[1:w, 1:w] for a in A]
    C = [C[s] .* ((r .- r') .== 2 - s) for s in 1:3]
    V = E = sum(kron(a, a) for a in C)
    for _ in 1:8
        V = V * V
    end
    return C / sqrt(tr(E * V) / tr(V)), r
end

function energy_matrix(A, h)
    p = [a * b for a in A for b in A]
    return sum(kron(p[s], sum(h[s, t] * p[t] for t in 1:9)) for s in 1:9)
end

# Optimize one real insertion at a representative momentum. For the search
# only, replace the far environment by fixed points of the infinite transfer.
function insertion(A, q, angle)
    w = length(q)
    E = sum(kron(a, a) for a in A)
    L, R = fixed_points(A, 210)
    v, u = vec(L), vec(R)
    v /= dot(v, u)
    L = reshape(v, w, w)
    bond = Float64.(integer_bond())
    e = dot(v, energy_matrix(A, bond) * u)
    h = bond - e * I
    K = energy_matrix(A, h)
    D = inv(I - E + u * v')
    ML = reshape(D' * (K' * v), w, w)
    MR = reshape(D * (K * u), w, w)
    h4(s, t, i, j) = h[3s-3+t, 3i-3+j]

    # One coordinate per allowed matrix element of the charged tensor.
    ix = [(i, s, j) for i in 1:w, s in 1:3, j in 1:w if q[i] - q[j] == 1 - s]
    n = length(ix)
    N, C, F = [zeros(n, n) for _ in 1:3]
    LA, AR = [L * a for a in A], [a * R for a in A]
    X, Y, P, Z, T, G = [zeros(n, w^2) for _ in 1:6]
    for s in 1:3, t in 1:3
        # N and C are the overlap and energy at separation zero.
        # F contains the bond joining two adjacent insertions.
        M = sum(h4(a, s, b, t) * (A[a]' * L * A[b]) for a in 1:3, b in 1:3)
        W = sum(h4(s, a, t, b) * (A[a] * R * A[b]') for a in 1:3, b in 1:3)
        for (c, (i, b, j)) in enumerate(ix), (d, (k, g, l)) in enumerate(ix)
            b == s && g == t || continue
            if s == t
                N[c, d] = L[i, k] * R[j, l]
                C[c, d] = ML[i, k] * R[j, l] + L[i, k] * MR[j, l]
            end
            C[c, d] += M[i, k] * R[j, l] + L[i, k] * W[j, l]
            F[c, d] = sum(h4(s, a, b, t) * LA[b][i, k] * AR[a][j, l] for a in 1:3, b in 1:3)
        end
    end
    aa = [L * A[a] * A[b] for a in 1:3, b in 1:3]
    bb = [A[a] * A[b] * R for a in 1:3, b in 1:3]
    triples = Iterators.product(1:3, 1:3, 1:3)
    for s in 1:3
        p = ML * A[s] + sum(h4(a, s, b, c) * A[a]' * L * A[b] * A[c] for (a, b, c) in triples)
        z = A[s] * MR + sum(h4(a, b, s, c) * A[a] * A[b] * R * A[c]' for (a, b, c) in triples)
        for (c, (i, b, j)) in enumerate(ix)
            b == s || continue
            for k in 1:w, l in 1:w
                d = (k - 1) * w + l
                X[c, d] = (j == k) * LA[s][i, l]
                Y[c, d] = (l == i) * AR[s][k, j]
                P[c, d] = (j == k) * p[i, l]
                Z[c, d] = (l == i) * z[k, j]
                T[c, d] = sum(h4(s, a, t, f) * A[a][j, k] * aa[t, f][i, l]
                    for (a, t, f) in triples)
                G[c, d] = sum(h4(t, f, a, s) * A[a][l, i] * bb[t, f][k, j]
                    for (a, t, f) in triples)
            end
        end
    end
    # Sum all positive separations by the resolvent and include the transpose.
    z = -cis(angle)
    S = inv(I - z * E)
    V = real.(z * X * S * Y')
    J = real.(z * (F + (P + z * T) * S * Y' + X * S * (Z' + z * G') + z^2 * X * S * K * S * Y'))
    x = eigen(Symmetric(C + J + J'), Symmetric(N + V + V')).vectors[:, 1]
    B = [zeros(w, w) for _ in 1:3]
    for ((i, s, j), r) in zip(ix, x)
        B[s][i, j] = r
    end
    return B
end

function main(path)
    ispath(path) && error("choose a new path")
    A, q = background(24)
    B = insertion(A, q, 0.065)
    encode(T) = string.(round.(Int, vec(permutedims(cat(T...; dims = 3), (1, 3, 2))) .* 2.0^30))
    write_result(path, Dict("A" => encode(A), "B" => encode(B), "charge" => string.(q));
        compact = true)
end

main(only(ARGS))
