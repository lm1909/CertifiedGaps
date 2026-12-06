# Diagnostic floating-point scan of the dimerized SU(3) chain at n0 = 2 (L = 2, 4 cells).
# Not part of any certificate; used only to pick β0 and locate the n0 = 2 certification frontier.
include(joinpath(@__DIR__, "..", "src", "SU3Dimerized.jl"))
using .SU3Dimerized, LinearAlgebra, Printf
using CertifiedGaps.VerifiedSpectra: ring_blocks
using CertifiedGaps.Recurrence: certified_gap_bound
const M = SU3Dimerized

function block_spectrum(model, L::Int)
    evals = Float64[]
    mults = Int[]
    ring_blocks(model, L) do B, _err, mult, _label
        vals = eigvals(Symmetric(Matrix{Float64}(B)))
        append!(evals, vals)
        append!(mults, fill(mult, length(vals)))
    end
    return evals, mults
end

function logZ(evals, mults, β::Real)
    e0 = minimum(evals)
    return log(sum(mults[i] * exp(-β * (evals[i] - e0)) for i in eachindex(evals))) - β * e0
end

for δ in M.SCAN_DELTAS
    model = M.su3_dimerized(δ)
    ev2, mu2 = block_spectrum(model, 2)
    ev4, mu4 = block_spectrum(model, 4)
    # Collect lowest distinct levels on L = 4 with multiplicities
    ord4 = sortperm(ev4)
    e0_4 = ev4[ord4[1]]
    e1_4 = ev4[ord4[2]]
    gap4 = e1_4 - e0_4
    best_g = -1.0
    best_b = 0//1
    best_es = 1.0
    best_et = 1.0
    for k in 8:64
        β = k // 16
        l2 = logZ(ev2, mu2, Float64(β))
        l4 = logZ(ev4, mu4, Float64(β))
        l4_2 = logZ(ev4, mu4, Float64(2β))
        es = 1 - exp(l4 - 2l2)
        et = 1 - exp(l4_2 - 2l4)
        gb = certified_gap_bound(es + 1e-10, et + 1e-10, Float64(β))
        if gb.bound !== nothing && gb.bound > best_g
            best_g = gb.bound
            best_b = β
            best_es = es
            best_et = et
        end
    end
    @printf("delta=%-6s gap4=%.6f best_beta=%-6s eps_s=%.6f eps_t=%.6f bound=%s\n",
        M.str(δ), gap4, M.str(best_b), best_es, best_et,
        best_g > 0 ? @sprintf("%.6f", best_g) : "none")
end
