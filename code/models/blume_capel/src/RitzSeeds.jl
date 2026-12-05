"""
    RitzSeeds

Coupled half-length seeds for the spin-1 quantum Blume–Capel chain at n₀ = 6 sites: the complete
verified spectrum of the 6-site ring (core `verified_ring_spectrum`) and rigorous Rayleigh–Ritz
upper bounds on the lowest 8 levels of each of the 14 real symmetric blocks of the 12-site ring
(core `RitzBounds.partial_ring_spectrum`), combined by `GapCertificates.coupled_seed_bounds`:

    εₛ ≥ 1 − Z₁₂(β₀)⁻ / Z₆(β₀)²,    εₜ ≥ 1 − Z₁₂(2β₀)⁻ / Z₆(β₀)⁴.

Every certificate also stores `finite_bridge` covering L = 4, extending every certified bound
to every even L ≥ 4 sites (where each undirected bond appears once).

The certified points are listed in `src/ritz_points.jl` (`RITZ_POINTS`), outside the hash-pinned
sources (`SOURCES`), so adding a point leaves existing certificates valid.
"""
module RitzSeeds

using CertifiedGaps.RitzBounds: partial_ring_spectrum
using CertifiedGaps.VerifiedSpectra: verified_ring_spectrum, spectral_gap_enclosure
using ..BlumeCapel: blume_capel

export RITZ_N0, RITZ_POINTS, SOURCES, ritz_levels, doubled_ring_bounds, ritz_point_path,
    partial_spectrum_path, BRIDGE_LENGTHS, finite_bridge

"Seed length (sites) of the coupled seeds; the doubled ring has 2n₀ = 12 sites."
const RITZ_N0 = 6

include("ritz_points.jl")

"""
Model-local sources pinned by every certificate of this directory (`src/ritz_points.jl` is
deliberately not pinned so adding a point leaves existing certificates valid).
"""
const SOURCES = (dirs = (), files = ("src/BlumeCapel.jl", "src/RitzSeeds.jl", "certify.jl",
    "check.jl"))

"Number of low levels bounded per symmetry block of the 12-site ring."
ritz_levels(::Any) = 8

"""
    doubled_ring_bounds(D, g; progress = false) -> Vector{PartialBlock}

Rigorous Rayleigh–Ritz upper bounds on the lowest `ritz_levels` eigenvalues of each of the 14
real symmetric blocks (mod-2 parity × momentum, with ±k merged by lattice reflection) of the
12-site quantum Blume–Capel ring at parameters (D, g).
"""
doubled_ring_bounds(D, g; progress = false) = partial_ring_spectrum(blume_capel(D, g), 2RITZ_N0;
    howmany = ritz_levels, dense_max = 1000, tol = 1e-8, krylovdim = 36, progress)

"Even ring lengths below n₀ = 6 covered by `finite_bridge`, extending bounds to every even L ≥ 4."
const BRIDGE_LENGTHS = (4,)

"""
    finite_bridge(D, g) -> Vector{Dict}

Outward-rounded exact rational bounds `gap_lower ≤ E₁ − E₀ ≤ gap_upper` on the spectral gap of
the L-site ring for every L ∈ `BRIDGE_LENGTHS` from its complete verified spectrum.
"""
function finite_bridge(D, g)
    map(collect(BRIDGE_LENGTHS)) do L
        lo, hi = spectral_gap_enclosure(verified_ring_spectrum(blume_capel(D, g), L))
        grid = big(10)^15
        lo, hi = floor(BigInt, lo * grid) // grid, ceil(BigInt, hi * grid) // grid
        Dict{String,Any}("L" => L, "gap_lower" => string(lo), "gap_upper" => string(hi),
            "gap_lower_decimal" => Float64(lo, RoundDown))
    end
end

_rat_tag(q) = "$(numerator(q))_$(denominator(q))"
_tag(D, g) = "D$(_rat_tag(D))_g$(_rat_tag(g))"

"Certificate file of the coupled seed at (D, g) (results/certificate_D<n>_<d>_g<n>_<d>_n6.json)."
ritz_point_path(root, D, g) = joinpath(root, "results", "certificate_$(_tag(D, g))_n6.json")

"Stored Ritz bounds of the 12-site ring at (D, g) (results/partial_D<n>_<d>_g<n>_<d>_L12.json)."
partial_spectrum_path(root, D, g) = joinpath(root, "results", "partial_$(_tag(D, g))_L12.json")

end
