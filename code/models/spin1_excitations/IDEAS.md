# Spin-1 Heisenberg ring with resolved excitations

The existing twisted trace calculation through 14 sites has two losses.
A cap on the leading spatial eigenvalue sets a ceiling on the pressure at
moderate inverse temperature. At a fixed length, estimating the largest
excited thermal weight by a third of the entire excited mass then charges
every momentum to the lowest triplet.

## Candidate routes

1. Tighten the spatial cap. Try moment filters that also use odd lengths of the
   self-adjoint one-site transfer operator. Odd lengths can constrain its spectrum
   even though the gap conclusion is for even lengths only. Try the next even
   length with a small number of certified low levels and a tail from the shorter
   lengths. The expensive part grows exponentially in the longest *input* ring,
   independently of the seed size. The filters are small polynomial calculations.
2. Bound the contributions of nonzero relative momenta from below, through
   Rayleigh quotients on translated spin insertions in a matrix-product state.
   A known weight away from the first triplet reduces the mass it can carry.
   One needs disjoint subspaces, controlled norms and an upper bound on the
   absolute energies. A fixed tensor makes transfer powers reusable for many
   lengths. A poor dispersion or a loose extensive energy error could erase
   the gain at low temperature.
3. Prove a multiplicity result for spatial excitations. This would require new
   information about the transfer spectrum. Even assuming threefold degeneracy
   in both directions gives only a modest gain in a preliminary floating-point
   test, so concentrate on the first two alternatives.

Use a finite pressure comparison over a mesh of lengths and temperatures.
Power sums in both directions bound the shifted traces once one has upper
bounds on the two leading rates. A maximum argument can verify both lists
simultaneously. With geometric spacing the number of grid points grows as the
product of the logarithms of seed length and inverse temperature. Use the
ordinary two-purity doubling criterion at the resulting seed.

## Outcome

Investigation in progress. No improved bound claimed here yet.
