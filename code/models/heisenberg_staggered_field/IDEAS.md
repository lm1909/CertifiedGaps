# Candidate routes: spin-1/2 Heisenberg chain in a staggered field

Although the staggered longitudinal field $-h \sum_j (-1)^j S_j^z$ has a two-site spatial period in
the physical basis, rotating every odd spin by $\pi$ about the $y$-axis ($U = 2i S^y$) makes the
Hamiltonian translation-invariant with a single-spin unit cell on any even ring $L$. Consequently,
the seed length $n_0$ must be an even integer and counts individual spins. In the physical basis,
total magnetization $S^z$ and translation by two sites commute with $H_L$, decomposing the
$2^L$-dimensional Hilbert space into $(S^z, k)$ symmetry blocks.

1. **Verified dense diagonalization in $(S^z, k)$ symmetry blocks:** The largest symmetry block
   at $S^z = 0$ has dimension $\approx \binom{L}{L/2}/(L/2)$ ($20$ at $L = 8$ and $1{,}620$ at
   $L = 16$), with $O(d^3)$ eigensolve cost and $O(d^2)$ storage per block. This easily covers
   $n_0 = 8$ ($2n_0 = 16$ sites) across all five staggered fields $`h \in \{1, 3/4, 1/2, 7/20, 1/4\}`$,
   using interval enclosures for the momentum-block matrix entries and a priori IEEE binary64
   rounding bounds on the eigenvector residual and orthogonality defects. At $n_0 = 10$ ($2n_0 = 20$
   sites), the largest block reaches dimension $18{,}504$, making full dense verification
   memory-intensive. **Chosen route for $n_0 = 8$.**
2. **Large-field perturbation around the Néel product state:** Perturbation theory around $h = \infty$
   scales independently of chain length $L$, but $h \le 1$ is not in the weak-coupling regime
   relative to the unit Heisenberg exchange.
3. **Convergent cluster expansion:** A low-temperature polymer expansion around the staggered Néel
   state could bound $\log Z_L(\beta)$ uniformly in $L$ at large $h$, but deriving explicit
   rigorous convergence thresholds down to $h = 1/4$ is unnecessary when $n_0 = 8$ already lies
   well inside the admissible region.
4. **Partial Krylov spectra (`KrylovKit`):** Useful for numerical seed exploration at $L = 20$
   ($n_0 = 10$) and weaker fields ($`h \in \{1/5, 3/20, 1/10\}`$), but cannot certify partition
   functions without a rigorous lower bound on all omitted eigenvalues.
5. **Coupled seeds at $n_0 = 10$ from Rayleigh–Ritz bounds (added 2026-12-04):** Route 4 needs
   no bound on the omitted eigenvalues once the thermal defect goes through the coupling identity

   ```math
   P_\tau(2n_0, \beta_0) = P_{\mathrm{s}}(n_0, 2\beta_0)\,P_\tau(n_0, \beta_0)^2 / P_{\mathrm{s}}(n_0, \beta_0)^2 .
   ```

   With $`P_{\mathrm{s}}(n_0, \beta_0) \le 1`$ (reflection positivity, even $n_0$), both defects
   at $(n_0, \beta_0)$ are bounded by the complete spectrum of the ring of $n_0$ sites and *lower*
   bounds on $`Z_{2n_0}(\beta_0)`$ and $`Z_{2n_0}(2\beta_0)`$
   (`GapCertificates.coupled_seed_bounds`).
   Lower bounds on $Z$ follow from rigorous Rayleigh–Ritz upper bounds on the lowest levels of
   any subset of symmetry blocks (`RitzBounds.partial_ring_spectrum`, Courant–Fischer: omitted
   levels only lower the bound). The core runs this route on the site model without cell
   blocking, so the 20-site ring is split by $S^z$ parity, momentum and the lattice reflection
   into sparse real blocks of about 13,000 states, and Lanczos bounds the lowest 16 levels of
   each. The 10-site spectrum is complete (1,024 states). The price is the dropped factor
   $`P_{\mathrm{s}}(n_0, \beta_0)^{-2} \ge 1`$, which adds about $2\varepsilon_{\mathrm{s}}$ to
   $\varepsilon_\tau$, plus the truncation of the 20-site sums. Cost: one Lanczos sweep over the
   20-site blocks per field, reused for every $\beta_0$. At $n_0 = 12$ the 24-site blocks have
   about 200,000 states (an hour or more per field on this machine), so $n_0 = 10$ comes first.

## Outcome

Route 1 certified all five target fields $`h \in \{1, 3/4, 1/2, 7/20, 1/4\}`$ at seed length
$n_0 = 8$ from complete verified 8- and 16-site spectra. The certificates were first produced by a
model-local block builder and enclosure (two-site translation momentum and $S^z$ blocks). They are
now produced by the shared core pipeline (`GapCertificates.certify_gap`) on the one-site
rotated-frame model. The seed spectra are split by blocking into two-site cells, where the
rotated frame conserves the U(1) cell charge $S^z_a - S^z_b$; this is the same reduction as
route 1. Exploratory 20-site scans ($n_0 = 10$), with partial Krylov spectra for large blocks,
identified stronger numerical candidate seeds down to $h = 3/20$.

**Route 5 (2026-12-04): negative.** Floating-point screen of the interval bound over $\beta_0$ on
the grid $1/8$, with the rigorous Rayleigh–Ritz bounds of the 20-site ring (16 levels in each of
the 40 parity and momentum blocks of about 26,000 states; 47 s per field) and the verified
10-site spectrum:

| $h$ | coupled seed $(10, \beta_0)$: best bound | complete seed $(8, \beta_0)$: best bound |
|---|---:|---:|
| $1/4$ | $0.2048$ at $\beta_0 = 7$ ($\varepsilon_{\mathrm{s}} = 0.028$, $\varepsilon_\tau = 0.082$) | $0.2145$ (stored certificate) |
| $1/5$ | $0.0873$ at $\beta_0 = 61/8$ ($\varepsilon_{\mathrm{s}} = 0.055$, $\varepsilon_\tau = 0.136$) | $0.1088$ at $\beta_0 = 27/4$ |
| $3/20$ | none admissible | none admissible |

The coupling identity drops $`P_{\mathrm{s}}(10, \beta_0)^{-2}`$; at these fields the ground
energies of the 10- and 20-site rings do not double ($\delta(10) = 0.004$ at $h = 1/4$, $0.007$
at $h = 1/5$), so the dropped factor adds about $2\varepsilon_{\mathrm{s}}$ to $\varepsilon_\tau$
and the gain of the longer ring is lost. The thermal defect is the one the asymmetric recurrence
tolerates least, so the coupled seed is weaker than the complete $n_0 = 8$ seed at both fields.
The complete-spectrum route 1 instead gives a new point: **$h = 1/5$ is certified at
$(n_0, \beta_0) = (8, 27/4)$.** A seed at $h = 3/20$ needs a complete 20-site spectrum
(METHOD.md, numerical candidate $0.119$ at $n_0 = 10$) or another route.
