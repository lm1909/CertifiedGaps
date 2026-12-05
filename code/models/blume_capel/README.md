# Spin-1 quantum Blume–Capel chain

**Certified at 12 parameter points $(D, g)$ across the gapped paramagnetic and crystal-field
phase:** for every even ring length $L \ge 4$ sites, the ground state is unique and the spectral
gap satisfies $\Delta_L \ge \Delta_{\mathrm{cert}}$ (from `0.043292` at $D = 0, g = 2$ and
`0.081579` at $D = 1, g = 1/2$ near the tricritical Ising point up to `1.312742` at
$D = 3/2, g = 2$). Every bound uses a coupled half-length seed at $n_0 = 6$ sites (complete
verified spectrum of the 6-site ring combined with rigorous Rayleigh–Ritz upper bounds on the
lowest 8 levels of each of the 14 real symmetric blocks of the 12-site ring via core
`RitzBounds`), padded by $10^{-8}$ in each defect, together with a verified `finite_bridge` at
$L = 4$. All bounds are rounded **down**; exact rationals are stored in `results/`.

| Parameter $(D, g)$ | Seed $(n_0, \beta_0)$ | Certified gap $\Delta_L \ge$ | Lengths covered |
|---|---|---:|---|
| $D = 0,\ g = 5/2$ | $(6, 15/4)$, coupled | $0.537675$ | every even $L \ge 4$ sites |
| $D = 0,\ g = 2$ | $(6, 11/2)$, coupled | $0.043292$ | every even $L \ge 4$ sites |
| $D = 1/2,\ g = 5/2$ | $(6, 7/2)$, coupled | $0.883495$ | every even $L \ge 4$ sites |
| $D = 1/2,\ g = 2$ | $(6, 17/4)$, coupled | $0.483042$ | every even $L \ge 4$ sites |
| $D = 1,\ g = 2$ | $(6, 4)$, coupled | $0.890709$ | every even $L \ge 4$ sites |
| $D = 1,\ g = 3/2$ | $(6, 19/4)$, coupled | $0.556332$ | every even $L \ge 4$ sites |
| $D = 1,\ g = 1$ | $(6, 13/2)$, coupled | $0.263517$ | every even $L \ge 4$ sites |
| $D = 1,\ g = 1/2$ | $(6, 25/2)$, coupled | $0.081579$ | every even $L \ge 4$ sites |
| $D = 3/2,\ g = 2$ | $(6, 15/4)$, coupled | $1.312742$ | every even $L \ge 4$ sites |
| $D = 3/2,\ g = 1$ | $(6, 23/4)$, coupled | $0.875178$ | every even $L \ge 4$ sites |
| $D = 3/2,\ g = 1/2$ | $(6, 35/4)$, coupled | $0.933544$ | every even $L \ge 4$ sites |
| $D = 3/2,\ g = 1/4$ | $(6, 25/2)$, coupled | $1.100157$ | every even $L \ge 4$ sites |

## Model

The spin-1 quantum Blume–Capel chain (transverse-field spin-1 Ising chain with crystal-field
anisotropy $D$) on a periodic ring of $L$ single-spin sites ($c = 1$, $d = 3$, lengths $L$ and
$n_0$ count sites):

```math
H_L = -\sum_{j=1}^L S_j^z S_{j+1}^z + D \sum_{j=1}^L (S_j^z)^2 - g \sum_{j=1}^L S_j^x,
\qquad \mathbf{S}_j^2 = 2I,
```

with $S^z = \mathrm{diag}(1, 0, -1)$ and $`S^x = \tilde{X}/\sqrt{2}`$ where
$`\tilde{X} = \begin{psmallmatrix}0 & 1 & 0\\ 1 & 0 & 1\\ 0 & 1 & 0\end{psmallmatrix}`$.
At $D = 0$ the chain reduces to the spin-1 transverse-field Ising model (Ising critical point
$g_c \approx 1.326$); at $g = 0$ it has a classical first-order transition at $D_c = 1$; between
them lies a tricritical Ising point ($c = 7/10$) near $(D_t, g_t) \approx (0.91, 0.42)$.

**Rotated frame.** Conjugating every spin by the real symmetric orthogonal involution

```math
W = \frac{1}{2}\begin{pmatrix}
  1 & \sqrt{2} & 1 \\
  \sqrt{2} & 0 & -\sqrt{2} \\
  1 & -\sqrt{2} & 1
\end{pmatrix}
```

swaps $S^z \leftrightarrow S^x$ and eliminates all irrationals, producing the exact rational
ring Hamiltonian $H_L^{\mathrm{rot}} = \sum_j h_{j,j+1} + \sum_j o_j$ with

```math
h = -\frac{1}{2}\,\tilde{X} \otimes \tilde{X}, \qquad
o = \frac{D}{2}\,\tilde{X}^2 - g\,S^z, \qquad
\tilde{X}^2 = \begin{pmatrix} 1 & 0 & 1 \\ 0 & 2 & 0 \\ 1 & 0 & 1 \end{pmatrix}.
```

`verify_frame_change()` in `src/BlumeCapel.jl` checks $W^\top = W$, $W^2 = I$, $W S^z W = S^x$,
$W S^x W = S^z$, $W (S^z)^2 W = \frac{1}{2}\tilde{X}^2$, and
$W\,\mathrm{antidiag}(1, 1, 1)\,W = \mathrm{diag}(1, -1, 1)$ exactly in $\mathbb{Q}(\sqrt{2})$
over `Rational{BigInt}`, proving unitary equivalence for every $L$ (also cross-checked against
dense diagonalization of the physical $S^z$-basis Hamiltonian at $L = 2, 4, 6$ in
`test/runtests.jl`). In the rotated frame, the $\mathbb{Z}_2$ spin-flip symmetry is the diagonal
additive mod-2 charge `charge = [0, 1, 0]`, `modulus = 2`, and trivial lattice reflection
`reflection = I` makes every momentum block real symmetric.

## Reflection positivity

In the rotated $S^x$ frame, the bond has an exact rank-1 rational reflection-positivity
factorization with no constant shift and trivial internal reflection ($F = I$):

```math
-h = \frac{1}{2}\,\tilde{X} \otimes \tilde{X},
```

with real symmetric on-site term $o = \frac{D}{2}\tilde{X}^2 - g S^z$. `blume_capel_rp` builds
this certificate with `factors = [X_TILDE]` and `weights = [1//2]`; `RingModels.verify_rp`
verifies the identity exactly in `certify.jl`, `check.jl`, and `test/runtests.jl`.

## Seeds and certified bounds

Every certificate uses a coupled seed at $n_0 = 6$ sites (complete 6-site spectrum, 8 blocks,
max dim 68; 12-site Rayleigh–Ritz upper bounds on 8 levels per block across all 14 real
symmetric blocks, max dim $22{,}218$) with a $10^{-8}$ defect pad (rounded up on the $10^{-15}$
grid) and a verified $L = 4$ `finite_bridge` (every $L = 4$ gap lower bound clears the certified
bound, covering every even $L \ge 4$ sites; $L = 2$ is excluded because its repeated periodic
bond $-2 S_1^z S_2^z$ artificially suppresses $\Delta_2$ at $D > 1$, small $g$).

| $(D, g)$ | $\beta_0$ | $\varepsilon_{\mathrm{s}}$ | $\varepsilon_\tau$ | gap $\ge$ (interval) | gap $>$ (chain) | $\Delta_4 \ge$ |
|---|---|---|---:|---:|---:|---:|
| $(0, 5/2)$ | $15/4$ | `14195083464273//10^15` | `51203166692191//10^15` | $0.537675$ | $0.537252$ | $1.384781$ |
| $(0, 2)$ | $11/2$ | `17493195947689//250000000000000` | `81068666010537//500000000000000` | $0.043292$ | $0.043256$ | $0.863520$ |
| $(1/2, 5/2)$ | $7/2$ | `4205029181471//10^15` | `19136718553163//10^15` | $0.883495$ | $0.882590$ | $1.741228$ |
| $(1/2, 2)$ | $17/4$ | `14074905557617//10^15` | `24699439216353//500000000000000` | $0.483042$ | $0.482669$ | $1.234728$ |
| $(1, 2)$ | $4$ | `2792944079169//10^15` | `12061427457559//10^15` | $0.890709$ | $0.889917$ | $1.654704$ |
| $(1, 3/2)$ | $19/4$ | `7098383361997//10^15` | `14568666522181//500000000000000` | $0.556332$ | $0.555665$ | $1.193766$ |
| $(1, 1)$ | $13/2$ | `5144197854497//250000000000000` | `65804346627179//10^15` | $0.263517$ | $0.263274$ | $0.755434$ |
| $(1, 1/2)$ | $25/2$ | `12202082437463//250000000000000` | `106233973835557//10^15` | $0.081579$ | $0.081516$ | $0.342428$ |
| $(3/2, 2)$ | $15/4$ | `526973261807//10^15` | `805799801081//250000000000000` | $1.312742$ | $1.311052$ | $2.104094$ |
| $(3/2, 1)$ | $23/4$ | `31995651093//62500000000000` | `2876842525543//10^15` | $0.875178$ | $0.874077$ | $1.394672$ |
| $(3/2, 1/2)$ | $35/4$ | `19646970171//10^15` | `63266808639//500000000000000` | $0.933544$ | $0.932820$ | $1.304678$ |
| $(3/2, 1/4)$ | $25/2$ | `14096097//250000000000000` | `481345531//10^15` | $1.100157$ | $1.099144$ | $1.408767$ |

## Reproduce

Run from the repository root with Julia 1.12 in the shared core environment:

```sh
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/blume_capel/certify.jl
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/blume_capel/check.jl
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/blume_capel/check.jl --full
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/blume_capel/test/runtests.jl
```

Measured wall times (2-core ARM Linux, `OPENBLAS_NUM_THREADS=1`):
- `certify.jl` (all 12 points): 5 min 58 s (peak RSS 1.40 GB).
- `check.jl` (fast verification against stored Ritz spectra): 32.2 s (peak RSS 0.97 GB).
- `check.jl --full` (full spectral + 12-site Ritz replay): 5 min 42 s (peak RSS 1.56 GB).
- `test/runtests.jl` (48 assertions): 38.2 s (peak RSS 1.02 GB).

## What is rigorous

- **Exact rational arithmetic:** the rotated-frame Hamiltonian, the $\mathbb{Q}(\sqrt{2})$ frame
  equivalence (`verify_frame_change`), the reflection-positivity identity
  $`-h = \frac{1}{2}\tilde{X} \otimes \tilde{X}`$, the mod-2 parity charge and lattice
  reflection symmetries, and the exact rational doubling chain (`rational_gap_chain`).
- **IEEE binary64 + BLAS rounding model (`VerifiedSpectra`, `RitzBounds`):** complete 4- and
  6-site spectral enclosures (`verified_eigen`) and rigorous 12-site Rayleigh–Ritz eigenvalue
  upper bounds (`ritz_upper_bounds`) with explicit a priori dot-product rounding bounds
  (round-to-nearest, gradual underflow, $\gamma_K$ bound valid for any summation order and FMA).
  `KrylovKit` Lanczos is used only to propose trial subspaces and is never trusted.
- **Interval arithmetic:** partition-function enclosures (`log_partition_enclosure`,
  `log_partition_lower`), coupled seed defects (`coupled_seed_bounds`), and the 48-step interval
  doubling bound (`certified_gap_bound`).
- **Diagnostics only (not used in any proof):** `scripts/scan.jl`, the choice of $\beta_0$,
  and the 12-site Krylov reference gaps quoted in `records.yml`.

## Layout

Stored results live in [`data/models/blume_capel/`](../../../data/models/blume_capel/); this
directory's `results/` is a relative symlink to that canonical location.

- `IDEAS.md`: route analysis memo written before computing.
- `README.md`: model overview, bounds, and reproduction instructions.
- `certify.jl`: certificate generator (core `certify_point`, `coupled_seed_bounds`, `RitzBounds`).
- `check.jl`: standalone checker (fast by default, `--full` replays all 12-site Ritz bounds).
- `src/BlumeCapel.jl`: exact rotated-frame `RingModel`, RP certificate, exact $\mathbb{Q}(\sqrt{2})$
  frame check, and physical-basis reference Hamiltonian.
- `src/RitzSeeds.jl`: coupled $n_0 = 6$ Ritz driver, $L = 4$ finite bridge, and hash-pinned
  `SOURCES` (`src/BlumeCapel.jl`, `src/RitzSeeds.jl`, `certify.jl`, `check.jl`).
- `src/ritz_points.jl`: certified parameter list (deliberately outside `SOURCES`).
- `scripts/scan.jl`: exploratory 2D $(D, g)$ scan (diagnostic only).
- `test/runtests.jl`: unit and regression tests (frame change, RP, full spectral comparison
  against the physical Hamiltonian at $L = 2, 4, 6$, real blocks, Ritz bounds, finite bridge).
- `results/certificate_D<n>_<d>_g<n>_<d>_n6.json`: 12 core-format certificates.
- `results/partial_D<n>_<d>_g<n>_<d>_L12.json`: 12 hash-pinned 12-site Ritz partial spectra.
