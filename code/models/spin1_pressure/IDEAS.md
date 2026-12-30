# A finite rectangle for the spin-1 Heisenberg chain

The partial spectra in [blbq_lifted_seed](../blbq_lifted_seed/METHOD.md) already give a
useful trace bound at inverse temperature $29/2$. Its excess over one grows with length,
even after shifting away the ground energy. Raising the whole excess to a power to
reach a lower temperature therefore gets expensive on long rings.

## Routes

- Extending the partial spectra by two sites multiplies the dimension by about nine.
  The cost grows roughly as $3^n$ up to symmetry and iteration factors. Even with
  perfect short traces at one temperature, the thermal weight still grows with length.
- A single application of the triplet theorem (Theorem 1 of the general-spin note)
  reduces the cost of a temperature lift by a factor $3^{r-1}$ for a lift by $r$.
  It leaves that length dependence intact.
- Compare several lengths and temperatures before starting the spacetime bootstrap.
  Normalize by the per-site ground energy of one finite end ring. Its largest
  thermal weight is then exactly one, and reflection positivity controls all smaller
  even rings. Bound each power sum using both a total mass on a shorter side and an
  individual weight cap on a longer side. Repeated passes in both directions may
  separate the bulk contribution from the remainder. This is related to the adjacent
  scale comparison for projected traces in the spin-2 work. Here the ordinary trace
  suffices, and the final two purities still feed the standard doubling recurrence.

## Choice

Try the finite comparison. Use the existing verified levels and recheck the same
matrix-product tensor at the end length. At fixed bond dimension this last contraction
needs logarithmically many matrix products in the length. On a grid with $m$ lengths
and $k$ temperatures, a direct search over shorter sides costs $O(mk(m+k))$ per
pass. Only the selected comparisons need rigorous verification. Aim to recover a
large part of the predicted gap without computing any new eigenvectors.

## Outcome

The initial floating-point test supports this route. Certification is pending.
