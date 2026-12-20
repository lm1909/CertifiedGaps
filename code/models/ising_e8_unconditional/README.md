# Longitudinal-field Ising chain on the $E_8$ critical line and paramagnetic side (unconditional Lean 4)

**Certified unconditionally in Lean 4 on the $E_8$ quantum critical line ($g = 1$, $h \in \{1, 1/2, 1/4\}$)
and in the paramagnetic phase ($g = 2, h = 1$): a unique ground state and uniform spectral gaps
$\Delta_L > 2.517422$, $1.242198$, $0.486842$, and $0.885955$ for every even chain length
$L \ge 4$ sites.** Both the finite $(n_0, \beta_0)$ purity seeds and the 14-step doubling
recurrence are proved inside the Lean 4 kernel (`decide +kernel`, zero `sorry`, zero
`native_decide`, standard axioms only) using the Collatz–Wielandt stoquastic sum-of-squares
Loewner bound (`Leaderboard.Unconditional.CollatzWielandt` and `Leaderboard.Unconditional.IsingE8`),
lowering the certified length threshold from $L_0 = 6$ to $L_0 = 4$ with $16\times$ fewer states than
`SeedKernel.Ising`. The route analysis is in [`IDEAS.md`](IDEAS.md).

| Fields $(g, h)$ | Seed $(n_0, \beta_0)$ | Certified gap $\Delta_L \ge$ | Lengths covered |
|---|---|---:|---|
| $(1, 1)$ ($E_8$ line) | $(4, 3)$ | $2.517422$ (Lean unconditional; $2.517440$ interval) | every even $L \ge 4$ sites |
| $(1, 1/2)$ ($E_8$ line) | $(4, 7/2)$ | $1.242198$ (Lean unconditional; $1.242214$ interval) | every even $L \ge 4$ sites |
| $(1, 1/4)$ ($E_8$ line) | $(4, 9/2)$ | $0.486842$ (Lean unconditional; $0.486854$ interval) | every even $L \ge 4$ sites |
| $(2, 1)$ (paramagnetic) | $(4, 4)$ | $0.885955$ (Lean unconditional; $0.885969$ interval) | every even $L \ge 4$ sites |

## Model

We consider the periodic spin-1/2 Ising chain in transverse field $g$ and longitudinal field $h$:
```math
H_L = -\sum_{j=1}^L Z_j Z_{j+1} - g \sum_{j=1}^L X_j - h \sum_{j=1}^L Z_j, \qquad Z_{L+1} \equiv Z_1,
```
with Pauli matrices $X, Z$ and a **one-spin unit cell**. Ring lengths $L$ and $n_0$ count sites.
In Lean 4, the physical-basis reflection-positive ring is `CertifiedGaps.IsingLongitudinal.model g h`.

## Reflection positivity

In the physical computational basis, the bond term is $h_{\mathrm{bond}} = -Z \otimes Z$ and the
on-site term is $o = -g X - h Z$, so $`-h_{\mathrm{bond}} = Z \otimes \overline{Z}`$ with real
symmetric factor $Z$, trivial cell reflection $F = I_2$, and real symmetric on-site term $o$ — no
basis change is required. The exact RP identity is checked by `RingModels.verify_rp` in
`src/IsingE8Unconditional.jl` and `test/runtests.jl`, and formalized in
`CertifiedGaps.IsingLongitudinal.model`.

At $g = m_g / 4 \ge 0$ and $h = m_h / 4$, the scaled matrix $4 H_L$ is exact-integer, real
symmetric, and **stoquastic** (every off-diagonal entry equals $-m_g \le 0$ on single-spin flips).

## Seeds and certified bounds

For each ring length $L \in \{4, 8\}$ (Hilbert space dimensions $16$ and $256$), the certificate
stores:

1. an integer ground trial vector $u$ (scaled by $S = 2^{40}$) and integer eigenvalue estimate
   $\lambda$, enclosing a ground eigenvalue $E_0(L) \in [a_L, b_L]$ within radius $10^{-7}$ on the
   grid $10^{-8}$ via `CertifiedGaps.Spectral.exists_eigenvalue_near`;
2. a positive integer Collatz–Wielandt weight vector $w$ on
   $`B^{\mathrm{c}} = \{1, \dots, 2^L - 1\}`$ (excluding only the all-up classical state $s_0 = 0$)
   and integer buckets $k(s) \in [16, 255]$ certifying
   ```math
   \beta_0 \bigl(\mu_L(s) - a_L\bigr) \ge \frac{k(s)}{16}, \qquad
   \mu_L(s) = \frac{(H_L|_{B^{\mathrm{c}}} w)(s)}{w(s)}.
   ```

By `Leaderboard.Unconditional.trace_le_of_ground_and_stoquastic` with
$e^{-1/16} \le 93941307 / 10^8$ and the cubic lower bound
$e^{-x} \ge 1 - x + x^2/2 - x^3/6$ ($x \ge 0$):

| $(g, h)$ | Seed $(n_0, \beta_0)$ | $\varepsilon_{\mathrm{s}}$ | $\varepsilon_\tau$ | Lean 14-step $\Delta_L >$ | Interval bound $\Delta_L \ge$ |
|---|---|---:|---:|---:|---:|
| $(1, 1)$ | $(4, 3)$ | `14294 / 10^8` | `16799 / 10^8` | `log(19050553/10000) / 3 ≥ 2.517422` | `2.517440` |
| $(1, 1/2)$ | $(4, 7/2)$ | `341070 / 10^8` | `417843 / 10^8` | `log(77300003/1000000) / (7/2) ≥ 1.242198` | `1.242214` |
| $(1, 1/4)$ | $(4, 9/2)$ | `3725435 / 10^8` | `2279341 / 10^8` | `log(89422749/10000000) / (9/2) ≥ 0.486842` | `0.486854` |
| $(2, 1)$ | $(4, 4)$ | `901544 / 10^8` | `772166 / 10^8` | `log(3459897/100000) / 4 ≥ 0.885955` | `0.885969` |

The corresponding unconditional Lean 4 theorems are:

- `Leaderboard.Records.IsingLongitudinal.g_1_h_1_unconditional`
- `Leaderboard.Records.IsingLongitudinal.g_1_h_1_2_unconditional`
- `Leaderboard.Records.IsingLongitudinal.g_1_h_1_4_unconditional`
- `Leaderboard.Records.IsingLongitudinal.g_2_h_1_unconditional`

## Reproduce

Run all commands from the repository root:

```sh
# Regenerate JSON certificates and Lean witness data (~8 s):
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/ising_e8_unconditional/certify.jl

# Verify stored certificates in exact arithmetic (~15 s):
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/ising_e8_unconditional/check.jl
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/ising_e8_unconditional/check.jl --full

# Run unit and regression tests (~15 s):
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/ising_e8_unconditional/test/runtests.jl

# Build, audit, and independently kernel-check the unconditional Lean 4 theorems:
lake build Leaderboard leaderboard_audit
lake exe leaderboard_audit home_page/_data/lean_records.json
for mod in \
  Leaderboard.Unconditional.IsingE8Data \
  Leaderboard.Unconditional.IsingE8 \
  Leaderboard.Chains.IsingLongitudinal \
  Leaderboard.Records.IsingLongitudinal; do
  LEAN_NUM_THREADS=1 lake env leanchecker "$mod"
done
```

## What is rigorous

- **Lean 4 unconditional theorems
  (`Leaderboard.Records.IsingLongitudinal.{g_1_h_1,g_1_h_1_2,g_1_h_1_4,g_2_h_1}_unconditional`):**
  Proved completely inside the Lean 4 kernel (`decide +kernel`) with no external seed hypotheses,
  no `sorry`, no `native_decide`, and only the three standard Lean axioms (`Classical.choice`,
  `Quot.sound`, `propext`). The Julia witness generator is untrusted search code; Lean verifies
  the exact integer ground residual, Collatz–Wielandt bucket inequalities, power table, seed
  purity bounds, and 14-step doubling chains directly against `CertifiedGaps.IsingLongitudinal.model`.
- **Standalone Julia certificates (`results/certificate_*.json`):** Every witness inequality
  (`verify_ring_witness`), reflection-positivity identity, purity defect, and 9-step exact gap
  chain is checked in exact `BigInt` / `Rational{BigInt}` arithmetic. The companion
  `interval_bound_decimal` uses outward-rounded `IntervalArithmetic` (`certified_gap_bound`).
- **Floating-point search only:** Dense `Float64` `eigen` and gradient descent in
  `optimize_cw_weights` are used solely to find candidate integer vectors `u` and `w`; they do not
  enter the proof or the checker.

## Layout

- `IDEAS.md`: route analysis memo and outcome.
- `README.md`: this summary.
- `certify.jl`: generates `results/certificate_*.json` and
  `code/leaderboard/Leaderboard/Unconditional/IsingE8Data.lean`.
- `check.jl`: standalone exact-arithmetic checker (`--full` replays witness generation as well).
- `src/IsingE8Unconditional.jl`: exact integer Hamiltonian, RP check, convex Collatz–Wielandt
  optimizer, exact witness verifier, and Lean data exporter.
- `test/runtests.jl`: unit and regression tests.
- `results/`: symlink to `../../../data/models/ising_e8_unconditional/` holding the four
  `certificate_*.json` files.
