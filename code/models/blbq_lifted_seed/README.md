# Spin-1 bilinear–biquadratic chain from twisted traces

This model certifies uniform spectral gaps of the spin-1 bilinear–biquadratic ring at three points of the
Haldane phase: the Heisenberg chain $\theta = 0$, $\theta = -1/20$, and $\theta = -1/10$. The seeds are at 56 and 84 sites
and need no spectrum beyond 14 sites: complete spectra of the rings of 4, 6, 8 sites, a few verified low
levels on 10, 12, 14 sites, and one matrix-product trial state.
A trace bound from reflection positivity covers every level that is not listed.

| parameter | seed (n₀, β₀) | certified gap ≥ | lengths covered |
|---|---|---:|---|
| $\theta = 0$ | $(56, 667/32)$ | $0.150148$ | even $L \ge 56$ |
| $\theta = -1/20$ | $(84, 30)$ | $0.103210$ | even $L \ge 84$ |
| $\theta = -1/10$ | $(84, 28)$ | $0.049541$ | even $L \ge 84$ |

The numerical values of the gaps at $\theta = 0$ and $-1/10$ are 0.41048 (Todo and Kato) and about 0.338
([`code/models/blbq_haldane`](../blbq_haldane/README.md)). At $\theta = 0$, the certificate of
[`code/models/spin1`](../spin1/README.md) gives 0.0729 and also covers $36 \le L \le 54$.

## Model

On a periodic ring of $L$ spin-1 sites,

```math
H_L = \sum_{j=1}^{L} \bigl(\cos\theta\, X_{j,j+1} + \sin\theta\, X_{j,j+1}^2\bigr), \qquad
X_{j,j+1} = \mathbf{S}_j \cdot \mathbf{S}_{j+1}, \qquad \mathbf{S}_{L+1} = \mathbf{S}_1 .
```

The unit cell is one site, lengths count sites, and there is no on-site term. The angle is a rational
number of radians; its sine and cosine are enclosed in interval arithmetic.

## Reflection positivity

Let $G_\alpha$ be the real antisymmetric generators in the Cartesian basis, $S^\alpha = -i G_\alpha$, and
$Q_{\alpha\beta} = -\frac12 (G_\alpha G_\beta + G_\beta G_\alpha)$. Then

```math
-h = \bigl(\cos\theta - \tfrac12 \sin\theta\bigr) \sum_\alpha G_\alpha \otimes G_\alpha
     - \sin\theta \sum_{\alpha\beta} Q_{\alpha\beta} \otimes Q_{\alpha\beta}, \qquad o = 0,
```

with nonnegative weights at these angles (the second one vanishes at $\theta = 0$). `verify_rp` in
[`src/BLBQLiftedSeed.jl`](src/BLBQLiftedSeed.jl) checks the operator identity $`X^2 = \frac12 \sum G \otimes G + \sum Q \otimes Q`$ over the rationals, the sign of
both weights in interval arithmetic, and the unitary equivalence of this bond with the $S^z$-basis matrix
of the spectra. The factors are real with $o = 0$, so each bond has the form
$`-h = \sum_a C_a \otimes \overline{C_a}`$.

## Seeds and certified bounds

[`METHOD.md`](METHOD.md) contains the derivation. The steps are:

1. **Traces.** For the twists $g = 1$, $P = R_z(\pi)$, $C = R_z(2\pi/3)$ and even $n \le 14$, enclose
   $`Z(n, g; \beta_0) = e^{-\beta_0 \kappa n}\,\mathrm{Tr}\,e^{-\beta_0 H_n(g)}`$ at one $\beta_0$ with a shift
   $\kappa$ per site. On 10, 12, 14 sites the weight of the missed levels is bounded at
   $\beta' = 2, 3, 4$ from the traces of the shorter rings, and then raised to the power $\beta_0/\beta'$.
2. **Caps.** Polynomial filters bound the shifted transfer eigenvalues in the three symmetry sectors by
   $v_I, v_O, v_N$.
3. **Lift.** Powers of these caps bound the traces at length $k = n_0/2$, which are lifted from $\beta_0$ to
   $\beta$.
4. **Trial state.** A matrix-product state of bond dimension 40 proves
   $E_0(H_{2n_0}) < -2 n_0 \kappa$.

| $\theta$ | $\kappa$ | $\beta_0$ | $v_I$ | $v_O$ | $v_N$ | $k$ |
|---|---:|---:|---:|---:|---:|---:|
| $0$ | 1.401483 | 29/2 | 1.00030956 | 0.70425524 | 0.86509060 | 28 |
| $-1/20$ | 1.519173 | 15 | 1.00052496 | 0.74775062 | 0.89326483 | 42 |
| $-1/10$ | 1.634876 | 14 | 1.00107319 | 0.77624226 | 0.91225501 | 42 |

The results, with the defects rounded up, are:

| $\theta$ | $n_0$ | $\beta$ | $\varepsilon_{\mathrm{s}}$ | $\varepsilon_\tau$ | interval bound | rational chain |
|---|---:|---:|---:|---:|---:|---:|
| $0$ | 56 | 667/32 | 0.008382363290 | 0.016132176178 | 0.150148 | 0.149996 |
| $-1/20$ | 84 | 30 | 0.008484995187 | 0.016777951754 | 0.103210 | 0.103104 |
| $-1/10$ | 84 | 28 | 0.047310140947 | 0.073643753913 | 0.049541 | 0.049485 |

The interval bound is `certified_gap_bound`, the rational chain is `rational_gap_chain`. Both hold for every
even $L \ge n_0$. The column $\beta$ is the inverse temperature of the seed, $\beta_0$ in the first table.

At $\theta = -1/10$, rings of at most 12 sites admit no seed in our scan. Two more
sites make the difference, because the cap of the $I$ sector must exceed 1 only slightly.

## Reproduce

From the repository root, with `OPENBLAS_NUM_THREADS=1`:

```sh
julia --project=code/julia code/models/blbq_lifted_seed/check.jl
julia --project=code/julia code/models/blbq_lifted_seed/check.jl --full
julia --project=code/julia code/models/blbq_lifted_seed/test/runtests.jl
julia --project=code/julia code/models/blbq_lifted_seed/certify.jl
```

Measured on a shared two-core aarch64 machine: `certify.jl` from the stored levels 4 min 55 s and `check.jl`
2 min 29 s for the three points; `julia -t 2 check.jl --full theta_m1_20` 15 min 33 s for one point; the tests
with the first two points 4 min 49 s. Most of this is waiting for the processor; the processor times are 67 s, 55 s, 7 min 50 s, and
56 s. `check.jl` accepts the names of points, for example `check.jl --full theta_0`.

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
  (`CertifiedGaps.LiftedSeed.purities`) and the doubling argument. The records
  `Leaderboard.Records.SpinOneHeisenberg.partial_spectra`,
  `Leaderboard.Records.BilinearBiquadratic.theta_m1_20`, and
  `Leaderboard.Records.BilinearBiquadratic.theta_m1_10` prove the gap from the two seed inequalities,
  which they take as hypotheses. The sector decomposition of the traces, the trace table and the tail
  bound (`METHOD.md`, Sections 1 to 3) are not formalized for these points.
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
| `test/runtests.jl` | unit tests, perturbed certificates, and a comparison with the exact traces of `code/models/spin1` |
| `results/certificate_<id>.json` | certificates; `<id>` is `theta_0`, `theta_m1_20`, or `theta_m1_10` |
| `results/levels_<id>_n*_g*.json.gz` | enclosed levels per ring and twist ($g = 1, 2, 3$ for $1, P, C$) |
| `results/trial_<id>.json` | trial tensor, integers in units of $2^{-30}$ |
