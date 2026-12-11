# Floating-point search for the trial tensor of a point: a uniform matrix-product state from the
# variational algorithm VUMPS (Zauner-Stauber et al., 2018), brought to the gauge
# A = S^{-1/2} A_L S^{1/2} (S the Schmidt values) and rounded to multiples of 2^-30.
#
#     julia --project=code/julia code/models/blbq_lifted_seed/scripts/trial_state.jl \
#         <id> <numerator> <denominator> <bond dimension>
#
# Nothing here is trusted: `TrialEnergy.energy_upper` bounds the energy of the stored tensor.
include(joinpath(@__DIR__, "..", "src", "BLBQLiftedSeed.jl"))
using .BLBQLiftedSeed: Couplings, TENSOR_BITS, trial_path, write_result
using KrylovKit, LinearAlgebra, Random

left(A) = reshape(A, size(A, 1) * size(A, 2), size(A, 3))
right(A) = reshape(A, size(A, 1), size(A, 2) * size(A, 3))
polar(M) = (F = svd(M); F.U * F.Vt)
symmetric(M) = (M + M') / 2

"Σ_s A^s† x A^s and Σ_s A^s x A^s†."
from_left(x, A) = left(A)' * reshape(x * right(A), :, size(A, 3))
from_right(x, A) = right(reshape(left(A) * x, size(A))) * right(A)'

"The isometries A_L, A_R closest to A_C = A_L C = C A_R."
function isometries(AC, C)
    u = polar(C)
    return reshape(polar(left(AC)) * u', size(AC)), reshape(u' * polar(right(AC)), size(AC))
end

"One-site-cell VUMPS for the two-site term h (first site slow) at bond dimension χ."
function vumps(h, χ; tol = 1e-9, maxiter = 300)
    d = 3
    h4 = permutedims(reshape(h, d, d, d, d), (2, 1, 4, 3))
    hmat = reshape(permutedims(h4, (3, 4, 1, 2)), d^2, d^2)
    two(A, B) = permutedims(reshape(left(A) * right(B), χ, d, d, χ), (1, 4, 2, 3))
    apply(W) = reshape(reshape(W, χ^2, d^2) * hmat, χ, χ, d, d)
    AC, C = randn(χ, d, χ), randn(χ, χ)
    AC ./= norm(AC)
    C ./= norm(C)
    AL, AR = isometries(AC, C)
    energy, err = 0.0, 1.0
    identity_matrix = Matrix{Float64}(I, χ, χ)
    for _ in 1:maxiter
        fixed(f, x0) = (x = symmetric(real(eigsolve(f, x0, 1, :LM; tol = err / 100)[2][1]));
            x ./ tr(x))
        r, l = fixed(x -> from_right(x, AL), C * C'), fixed(x -> from_left(x, AR), C' * C)
        WL, WR = two(AL, AL), two(AR, AR)
        hL, hR = apply(WL), apply(WR)
        HL = sum(WL[:, :, s, t]' * hL[:, :, s, t] for s in 1:d, t in 1:d)
        HR = sum(hR[:, :, s, t] * WR[:, :, s, t]' for s in 1:d, t in 1:d)
        eL, eR = dot(HL, r), dot(HR, l)
        energy = (eL + eR) / 2
        HL -= eL * I
        HR -= eR * I
        solve(f, b) = symmetric(linsolve(f, b, b; tol = err / 100)[1])
        EL = solve(x -> x - from_left(x, AL) + dot(x, r) * identity_matrix, HL)
        ER = solve(x -> x - from_right(x, AR) + dot(x, l) * identity_matrix, HR)
        function center(x)
            z = reshape(EL * right(x), χ, d, χ) + reshape(left(x) * ER, χ, d, χ)
            U, W = apply(two(AL, x)), apply(two(x, AR))
            for s in 1:d, t in 1:d
                z[:, t, :] .+= AL[:, s, :]' * U[:, :, s, t]
                z[:, s, :] .+= W[:, :, s, t] * AR[:, t, :]'
            end
            return z
        end
        function bond(c)
            W = apply(two(reshape(left(AL) * c, χ, d, χ), AR))
            return EL * c + c * ER +
                   sum(AL[:, s, :]' * W[:, :, s, t] * AR[:, t, :]' for s in 1:d, t in 1:d)
        end
        lowest(f, x) = normalize(eigsolve(f, x, 1, :SR; ishermitian = true, tol = err / 10,
            krylovdim = 12, maxiter = 3)[2][1])
        AC, C = lowest(center, AC), lowest(bond, C)
        AL, AR = isometries(AC, C)
        if dot(left(AC), left(AL) * C) < 0
            C = -C
            AL, AR = isometries(AC, C)
        end
        err = clamp(max(norm(left(AC) - left(AL) * C), norm(right(AC) - C * right(AR))),
            1e-14, 0.1)
        err < tol && break
    end
    return (; AL, C, energy, err)
end

function main(id, ϑ, χ)
    h = Couplings(ϑ).h
    runs = map(1:2) do seed
        Random.seed!(seed)
        vumps(h, χ)
    end
    best = argmin(r -> r.energy, runs)
    println("χ = $χ: energy per site $(best.energy), gradient $(best.err)")
    F = svd(best.C)
    A = similar(best.AL)
    for s in 1:3
        A[:, s, :] = Diagonal(F.S .^ -0.5) * (F.U' * best.AL[:, s, :] * F.U) * Diagonal(F.S .^ 0.5)
    end
    entries = round.(BigInt, vec(A) .* 2.0^TENSOR_BITS)
    write_result(trial_path(id), Dict("format" => "uniform MPS, entries x 2^-bits, (left, spin, " *
            "right) column-major", "angle" => string(ϑ), "bits" => string(TENSOR_BITS),
        "chi" => string(χ), "entries" => string.(entries)); compact = true)
end

main(ARGS[1], parse(Int, ARGS[2]) // parse(Int, ARGS[3]), parse(Int, ARGS[4]))
