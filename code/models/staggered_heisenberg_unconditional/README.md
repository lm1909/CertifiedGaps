# Spin-1/2 Heisenberg chain in a staggered field (unconditional Lean 4)

**Certified unconditionally in Lean 4 at $h = 1$ and $h = 3/4$: a unique ground state and a
uniform spectral gap $\Delta_L > 0.331877$ ($h = 1$) and $\Delta_L > 0.063239$ ($h = 3/4$) for
every even chain length $L \ge 4$ sites.** Both the finite $(n_0, \beta_0)$ purity seeds and the
14-step doubling recurrence are proved inside the Lean 4 kernel (`decide +kernel`, zero `sorry`,
zero `native_decide`, standard axioms only) using a Collatz–Wielandt stoquastic sum-of-squares
Loewner bound (`Leaderboard.Unconditional.CollatzWielandt` and
`Leaderboard.Unconditional.StaggeredHeisenberg`), lowering the certified length threshold from
$L_0 = 8$ to $L_0 = 4$. The route analysis is in [`IDEAS.md`](IDEAS.md).

| Staggered field $h$ | Seed $(n_0, \beta_0)$ | Certified gap $\Delta_L \ge$ | Lengths covered |
|---|---|---:|---|
| $1$ | $(4, 4)$ | $0.331877$ (Lean unconditional; $0.331891$ interval) | every even $L \ge 4$ sites |
| $3/4$ | $(4, 19/4)$ | $0.063239$ (Lean unconditional; $0.063251$ interval) | every even $L \ge 4$ sites |

## Model

We consider the periodic spin-1/2 antiferromagnetic Heisenberg chain in a staggered longitudinal
magnetic field $h$:
```math
H_L = \sum_{j=1}^L \mathbf{S}_j \cdot \mathbf{S}_{j+1} - h \sum_{j=1}^L (-1)^j S_j^z, \qquad \mathbf{S}_{L+1} \equiv \mathbf{S}_1,
```
with unit exchange coupling and $\mathbf{S}_j = \frac{1}{2}\boldsymbol{\sigma}_j$. After the
sublattice rotation below, the Hamiltonian is translation invariant with a **one-spin unit cell**
on every even ring. Ring lengths $L$ and $n_0$ therefore count sites. In Lean 4, the physical-frame
spectrum is `CertifiedGaps.StaggeredHeisenberg.physicalSpectrum h`, and the rotated-frame
reflection-positive ring is `CertifiedGaps.StaggeredHeisenberg.model h`.

## Reflection positivity

Let $X = S^x$, $G_y = i S^y$ (real antisymmetric), and $Z = S^z$, and let
$U = 2 G_y = e^{i\pi S^y}$. Applying the exact unitary $V_L = \bigotimes_{j\ \mathrm{odd}} U_j$
on every even ring maps $H_L$ to the one-site ring
```math
V_L H_L V_L^\dagger = \sum_{j=1}^L h_{j,j+1} + \sum_{j=1}^L o_j, \qquad
h = -(X \otimes X + G_y \otimes G_y + Z \otimes Z), \qquad o = -h Z.
```
Thus $`-h = \sum_{C \in \{X, G_y, Z\}} C \otimes \overline{C}`$ with real factors and real
symmetric on-site term $o = -h Z$. Both the exact RP identity (`RingModels.verify_rp`) and the
exact two-site cell unitary frame change (`RingModels.is_frame_change`) are verified in
`src/StaggeredUnconditional.jl` and `test/runtests.jl`, and in Lean 4 by
`CertifiedGaps.StaggeredHeisenberg.model` and `physicalSpectrum_eq`.

In the computational basis $(\uparrow, \downarrow)$, the off-diagonal terms of
$-(X \otimes X + G_y \otimes G_y)$ cancel on antiparallel pairs
$(\uparrow\downarrow \leftrightarrow \downarrow\uparrow)$ and equal $-1/2$ on parallel pairs
$(\uparrow\uparrow \leftrightarrow \downarrow\downarrow)$. At $h = m / 4$ ($m \in \{4, 3\}$), the
scaled matrix $8 H_L$ is exact-integer, real symmetric, and **stoquastic** (all off-diagonal
entries nonpositive).

## Seeds and certified bounds

For each ring length $L \in \{4, 8\}$ (Hilbert space dimensions $16$ and $256$), the certificate
stores:

1. an integer ground trial vector $u$ (scaled by $S = 2^{40}$) and integer eigenvalue estimate
   $\lambda$, enclosing a ground eigenvalue $E_0(L) \in [a_L, b_L]$ within radius $10^{-7}$ on
   the grid $10^{-8}$ via `CertifiedGaps.Spectral.exists_eigenvalue_near`;
2. a positive integer Collatz–Wielandt weight vector $w$ on
   $`B^{\mathrm{c}} = \{1, \dots, 2^L - 1\}`$ (excluding only the all-up classical Néel state
   $s_0 = 0$) and integer buckets $k(s) \in [16, 240]$ certifying
   ```math
   \beta_0 \bigl(\mu_L(s) - a_L\bigr) \ge \frac{k(s)}{16}, \qquad
   \mu_L(s) = \frac{(H_L|_{B^{\mathrm{c}}} w)(s)}{w(s)}.
   ```

By the stoquastic sum-of-squares Loewner inequality
(`Leaderboard.Unconditional.stoquastic_qform_ge`) and eigenvalue-count comparison
(`trace_le_of_ground_and_stoquastic`),
```math
e^{-\beta' b_L} \le Z_L(\beta') \quad (\beta' \ge 0), \qquad
Z_L(\beta_0) \le e^{-\beta_0 a_L}\bigl(1 + T_L\bigr), \qquad
T_L = \sum_{s=1}^{2^L - 1} \frac{\mathrm{pow16}[k(s)]}{10^{10}},
```
using $e^{-1/16} \le 93941307 / 10^8$ and the cubic lower bound
$e^{-x} \ge 1 - x + x^2/2 - x^3/6$ ($x \ge 0$) on $x_{\mathrm{s}} = \beta_0(b_8 - 2 a_4)$ and
$x_\tau = 2\beta_0(b_8 - a_8)$.

| $h$ | Seed $(n_0, \beta_0)$ | $\varepsilon_{\mathrm{s}}$ | $\varepsilon_\tau$ | Lean 14-step $\Delta_L >$ | Interval bound $\Delta_L \ge$ | 9-step exact chain $\Delta_L >$ |
|---|---|---:|---:|---:|---:|---:|
| $1$ | $(4, 4)$ | `9148698 / 10^8` | `2962645 / 10^8` | `log(9429087/2500000) / 4 ≥ 0.331877` | `0.331891` | `0.331495161` |
| $3/4$ | $(4, 19/4)$ | `17539962 / 10^8` | `5112751 / 10^8` | `log(13503833/10000000) / (19/4) ≥ 0.063239` | `0.063251` | `0.062918037` |

The corresponding unconditional Lean 4 theorems for the physical Hamiltonian are:

- `Leaderboard.Records.StaggeredHeisenberg.h_1_unconditional`
- `Leaderboard.Records.StaggeredHeisenberg.h_3_4_unconditional`

## Reproduce

Run all commands from the repository root:

```sh
# Regenerate JSON certificates and Lean witness data (~3 s):
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/staggered_heisenberg_unconditional/certify.jl

# Verify stored certificates in exact arithmetic (~4 s):
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/staggered_heisenberg_unconditional/check.jl
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/staggered_heisenberg_unconditional/check.jl --full

# Run unit and regression tests (~6 s):
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/staggered_heisenberg_unconditional/test/runtests.jl

# Build and audit the unconditional Lean 4 theorems (17 s incremental build, 5 s audit,
# 42 s independent per-module leanchecker on a 2-core aarch64 machine):
lake build Leaderboard leaderboard_audit
lake exe leaderboard_audit home_page/_data/lean_records.json
for mod in \
  Leaderboard.Unconditional.CollatzWielandt \
  Leaderboard.Unconditional.StaggeredHeisenbergData \
  Leaderboard.Unconditional.StaggeredHeisenberg \
  Leaderboard.Chains.StaggeredHeisenberg \
  Leaderboard.Records.StaggeredHeisenberg; do
  LEAN_NUM_THREADS=1 lake env leanchecker "$mod"
done
```

## What is rigorous

- **Lean 4 unconditional theorems
  (`Leaderboard.Records.StaggeredHeisenberg.{h_1,h_3_4}_unconditional`):** Proved completely
  inside the Lean 4 kernel (`decide +kernel`) with no external seed hypotheses, no `sorry`, no
  `native_decide`, and only the three standard Lean axioms (`Classical.choice`, `Quot.sound`,
  `propext`). The Julia witness generator is untrusted search code; Lean verifies the exact
  integer ground residual, Collatz–Wielandt bucket inequalities, power table, seed purity bounds,
  14-step doubling chain, and physical-frame equivalence.
- **Standalone Julia certificates (`results/certificate_{h1,h3_4}.json`):**
  Every witness inequality (`verify_ring_witness`), reflection-positivity identity, frame change,
  purity defect, and 9-step gap chain (`rational_gap_chain`) is checked in exact `BigInt` /
  `Rational{BigInt}` arithmetic. The companion `interval_bound_decimal` uses outward-rounded
  `IntervalArithmetic` (`certified_gap_bound`).
- **Floating-point search only:** Dense `Float64` `eigen` and gradient descent in
  `optimize_cw_weights` are used solely to find candidate integer vectors `u` and `w`; they do not
  enter the proof or the checker.

## Layout

- `IDEAS.md`: route analysis memo and outcome.
- `README.md`: this summary.
- `certify.jl`: generates `results/certificate_{h1,h3_4}.json` and
  `code/leaderboard/Leaderboard/Unconditional/StaggeredHeisenbergData.lean`.
- `check.jl`: standalone exact-arithmetic checker (`--full` performs the full exact replay).
- `src/StaggeredUnconditional.jl`: exact integer Hamiltonian, RP and frame checks, convex
  Collatz–Wielandt optimizer, exact witness verifier, and Lean data exporter.
- `test/runtests.jl`: unit tests for Hamiltonian matrix entries, RP/frame checks, power table,
  and stored certificates.
- `results/`: symlink to `../../../data/models/staggered_heisenberg_unconditional/` holding
  `certificate_h1.json` and `certificate_h3_4.json`.
