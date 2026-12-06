"""
    RitzSeeds

Coupled half-length seeds for the two-leg spin-1 Heisenberg ladder at n₀ = 4 rungs (N = 8
spins): the complete verified spectrum of the 4-rung ring (core `verified_ring_spectrum`,
55 real blocks, max dim 127) and rigorous Rayleigh–Ritz upper bounds on 6 key symmetry blocks
in the S^z = 0 sector of the 8-rung ring (core `RitzBounds.partial_ring_spectrum`, max dim
163,129), combined by `GapCertificates.coupled_seed_bounds`:

    εₛ ≥ 1 − Z₈(β₀)⁻ / Z₄(β₀)²,    εₜ ≥ 1 − Z₈(2β₀)⁻ / Z₄(β₀)⁴.

Omitting the remaining sectors and levels of the 8-rung ring only lowers Z₈⁻ and preserves full
rigor while keeping peak memory below 2.8 GB and replay time around 2.5–3 min per point.
Every bound covers every even L ≥ 4 rungs (N ≥ 8 spins, 4 | N) with no finite bridge needed.

The certified points are listed in `src/ritz_points.jl` (`RITZ_POINTS`), outside the hash-pinned
sources (`SOURCES`), so adding a point leaves existing certificates valid.
"""
module RitzSeeds

using CertifiedGaps.RitzBounds: partial_ring_spectrum
using ..SpinOneLadder: spin1_ladder

export RITZ_N0, RITZ_POINTS, SOURCES, ritz_levels, doubled_ring_bounds, ritz_point_path,
    partial_spectrum_path

"Seed length (rungs) of the coupled seeds; the doubled ring has 2n₀ = 8 rungs (16 spin-1 sites)."
const RITZ_N0 = 4

include("ritz_points.jl")

"""
Model-local sources pinned by every certificate of this directory (`src/ritz_points.jl` is
deliberately not pinned so adding a point leaves existing certificates valid).
"""
const SOURCES = (dirs = (), files = ("src/SpinOneLadder.jl", "src/RitzSeeds.jl", "certify.jl",
    "check.jl"))

"""
    ritz_levels(label) -> Int

Selective Ritz level schedule in the S^z = 0 sector of the 8-rung ring:
  - 4 levels in the ground-state block (`momentum = 0`, `flip_parity = +1`, `parities = [+1]`),
  - 2 levels in each of the 5 one-magnon S^z = 0 triplet blocks (`flip_parity = −1`,
    `parities = [−1]`, `momentum = 0..4`),
  - 0 (skipped) for all other blocks.
"""
function ritz_levels(label)
    fp = label["flip_parity"]
    par = label["parities"]
    m = label["momentum"]
    if m == 0 && fp == 1 && par == [1]
        return 4
    elseif fp == -1 && par == [-1]
        return 2
    end
    return 0
end

"""
    doubled_ring_bounds(Jperp; progress = false) -> Vector{PartialBlock}

Rigorous Rayleigh–Ritz upper bounds on the 6 key S^z = 0 blocks of the 8-rung two-leg spin-1
Heisenberg ladder at rung coupling `Jperp`.
"""
doubled_ring_bounds(Jperp; progress = false) = partial_ring_spectrum(spin1_ladder(Jperp),
    2RITZ_N0; charges = [0], howmany = ritz_levels, dense_max = 500, tol = 1e-8,
    krylovdim = 24, progress)

_tag(Jp) = "Jp$(numerator(Jp))_$(denominator(Jp))"

"Certificate file of the coupled seed at Jperp (results/certificate_Jp<num>_<den>_n4.json)."
ritz_point_path(root, Jp) = joinpath(root, "results", "certificate_$(_tag(Jp))_n4.json")

"Stored Ritz bounds of the 8-rung ring at Jperp (results/partial_Jp<num>_<den>_L8.json)."
partial_spectrum_path(root, Jp) = joinpath(root, "results", "partial_$(_tag(Jp))_L8.json")

end
