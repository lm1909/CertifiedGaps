# Spin-1 bilinear–biquadratic chain from twisted traces

This model certifies a uniform spectral gap of the spin-1 bilinear–biquadratic ring at
$\theta = -1/10$, inside the Haldane phase between the Heisenberg point $\theta = 0$ and the critical point
$\theta = -\pi/4$. The seed is at 84 sites and needs no spectrum beyond 14 sites: complete spectra of the
rings of 4, 6, 8 sites, a few verified low levels on 10, 12, 14 sites, and one matrix-product trial state.
A trace bound from reflection positivity covers every level that is not listed.

| parameter | seed (n₀, β₀) | certified gap ≥ | lengths covered |
|---|---|---:|---|
| $\theta = -1/10$ | $(84, 28)$ | $0.049541$ | even $L \ge 84$ |

The numerical value of the gap is about 0.338
([`code/models/blbq_haldane`](../blbq_haldane/README.md)).

## Model

On a periodic ring of $L$ spin-1 sites,

```math
H_L = \sum_{j=1}^{L} \bigl(\cos\theta\, X_{j,j+1} + \sin\theta\, X_{j,j+1}^2\bigr), \qquad
X_{j,j+1} = \mathbf{S}_j \cdot \mathbf{S}_{j+1}, \qquad \mathbf{S}_{L+1} = \mathbf{S}_1 .
```

The unit cell is one site, lengths count sites, and there is no on-site term. The angle is the rational
number $-1/10$ in radians; its sine and cosine are enclosed in interval arithmetic.

## Reflection positivity

Let $G_\alpha$ be the real antisymmetric generators in the Cartesian basis, $S^\alpha = -i G_\alpha$, and
$Q_{\alpha\beta} = -\frac12 (G_\alpha G_\beta + G_\beta G_\alpha)$. Then

```math
-h = \bigl(\cos\theta - \tfrac12 \sin\theta\bigr) \sum_\alpha G_\alpha \otimes G_\alpha
     - \sin\theta \sum_{\alpha\beta} Q_{\alpha\beta} \otimes Q_{\alpha\beta}, \qquad o = 0,
```

with nonnegative weights at this angle. `verify_rp` in [`src/BLBQLiftedSeed.jl`](src/BLBQLiftedSeed.jl)
checks the operator identity $`X^2 = \frac12 \sum G \otimes G + \sum Q \otimes Q`$ over the rationals, the sign of
both weights in interval arithmetic, and the unitary equivalence of this bond with the $S^z$-basis matrix
of the spectra. The factors are real with $o = 0$, so each bond has the form
$`-h = \sum_a C_a \otimes \overline{C_a}`$.

## Seeds and certified bounds

[`METHOD.md`](METHOD.md) contains the derivation. The steps are:

1. **Traces.** For the twists $g = 1$, $P = R_z(\pi)$, $C = R_z(2\pi/3)$ and even $n \le 14$, enclose
   $`Z(n, g; \beta_0) = e^{-\beta_0 \kappa n}\,\mathrm{Tr}\,e^{-\beta_0 H_n(g)}`$ at $\beta_0 = 14$ with the shift
   $\kappa = 1.634876$ per site. On 10, 12, 14 sites the weight of the missed levels is bounded at
   $\beta' = 2, 3, 4$ from the traces of the shorter rings, and then raised to the power $\beta_0/\beta'$.
2. **Caps.** Polynomial filters bound the shifted transfer eigenvalues in the three symmetry sectors by
   1.00107319 ($I$), 0.77624226 ($O$), and 0.91225501 ($N$).
3. **Lift.** Powers of these caps bound the traces at length $k = 42$, which are lifted from $\beta_0 = 14$ to
   $\beta = 28$.
4. **Trial state.** A matrix-product state of bond dimension 40 proves
   $E_0(H_{168}) < -168\,\kappa$.

The result, rounded up, is:

| $\theta$ | $n_0$ | $\beta$ | $\varepsilon_{\mathrm{s}}$ | $\varepsilon_\tau$ | interval bound | rational chain |
|---|---:|---:|---:|---:|---:|---:|
| $-1/10$ | 84 | 28 | 0.047310140947 | 0.073643753913 | 0.049541 | 0.049485 |

The interval bound is `certified_gap_bound`, the rational chain is `rational_gap_chain`. Both hold for every
even $L \ge 84$.

Rings of at most 12 sites admit no seed in our scan. Two more sites make the difference, because the cap
of the $I$ sector must exceed 1 only slightly.

## Reproduce

From the repository root, with `OPENBLAS_NUM_THREADS=1`:

```sh
julia --project=code/julia code/models/blbq_lifted_seed/check.jl
julia --project=code/julia code/models/blbq_lifted_seed/check.jl --full
julia --project=code/julia code/models/blbq_lifted_seed/test/runtests.jl
julia --project=code/julia code/models/blbq_lifted_seed/certify.jl
```

Measured on a shared two-core aarch64 machine: `check.jl` 2 min 13 s, `julia -t 2 check.jl --full` 20 min
37 s, the tests 6 min 36 s, and `certify.jl` from the stored levels 3 min. Most of this is waiting for the
processor; the processor times are 38 s, 7 min 37 s, 58 s, and 44 s. Computing the levels for a new
point takes about 10 minutes.

## What is rigorous

- **Exact:** the reflection-positivity identity, the filters and their caps, every condition of the Lean
  predicate `LiftedSeed.Valid` (`check_seed`), and the rational doubling chain.
- **Interval arithmetic:** $\cos\theta$ and $\sin\theta$, the Boltzmann weights, the powers of the tail
  bounds, and `certified_gap_bound`.
- **IEEE binary64 with a priori rounding bounds:** the spectra (`verified_eigen` of the core for complete
  blocks, `enclose_levels` for the Lanczos levels) and the trial energy. This uses the model of
  `CertifiedGaps.VerifiedSpectra`: round to nearest, gradual underflow, and the bound $\gamma_n$ for sums and dot
  products in any order.
- **Proved in Lean 4:** the implication from the trace table and the trial state to the two purities
  (`CertifiedGaps.LiftedSeed.purities`) and the doubling argument. No Lean theorem instantiates
  them for this model; the trace table, the tail bound of `METHOD.md`, Section 3, and the gap bound rest
  on this directory.
- **Not trusted:** the Lanczos vectors, the trial tensor, and the search for the seed parameters
  (`scripts/`). Their output enters only as data that the checker verifies.

The stored table is widened by $10^{-7}$, so that a replay with another BLAS library falls inside it.

## Layout

| path | content |
|---|---|
| `certify.jl`, `check.jl` | generator and checker |
| `src/BLBQLiftedSeed.jl` | pipeline, storage, reflection positivity; `src/points.jl` the parameters |
| `src/TwistedRings.jl` | symmetry blocks of the twisted rings, enclosed levels |
| `src/TraceTable.jl` | trace bounds, filters, tail bound |
| `src/TrialEnergy.jl` | upper bound on the energy of the matrix-product state |
| `src/LiftedSeed.jl` | the two defects from the trace table |
| `scripts/trial_state.jl`, `scripts/scan_seed.jl` | floating-point searches for the trial tensor and the seed |
| `test/runtests.jl` | unit tests and perturbed certificates |
| `results/certificate_theta_m1_10.json` | certificate |
| `results/levels_theta_m1_10_n*_g*.json.gz` | enclosed levels per ring and twist ($g = 1, 2, 3$ for $1, P, C$) |
| `results/trial_theta_m1_10.json` | trial tensor, integers in units of $2^{-30}$ |
