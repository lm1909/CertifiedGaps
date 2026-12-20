# Spin-1 bilinear–biquadratic chain for every even ring length

This model extends the three Haldane-phase spectral gap certificates of
[`code/models/blbq_lifted_seed`](../blbq_lifted_seed/README.md) from their asymptotic thresholds
($L \ge 56$ at $\theta = 0$ and $L \ge 84$ at $\theta = -1/20, -1/10$) down to **every even ring
length $L \ge 2$** ($L_0 = 2$) while preserving their full record bounds. Short rings
$`L \in \{2, 4, 6, 8\}`$ are enclosed by complete verified spectra, and every intermediate even ring
$`L \in \{10, 12, \dots, n_0 - 2\}`$ is certified by a direct trace-and-trial bridge combining exact
rational fractional capped-mass trace lifting from $q = 14$ with the stored $\chi = 40$ MPS trial
state.

| parameter | seed (n₀, β₀) | certified gap ≥ | lengths covered |
|---|---|---:|---|
| $\theta = 0$ (spin-1 Heisenberg) | $(56, 667/32)$ | $0.150148$ | even $L \ge 2$ |
| $\theta = -1/20$ | $(84, 30)$ | $0.103210$ | even $L \ge 2$ |
| $\theta = -1/10$ | $(84, 28)$ | $0.049541$ | even $L \ge 2$ |

At $\theta = 0$, this covers the 17 previously uncertified short even rings
$`L = 2, 4, \dots, 34`$ and raises $`L = 36, \dots, 54`$ from $0.0729$ (`code/models/spin1`) to
$0.150148$ (versus Todo–Kato QMC $0.41048$). At $\theta = -1/20$ and $\theta = -1/10$, it covers
all 41 previously uncertified even rings $`L = 2, 4, \dots, 82`$.

## Model

On a periodic ring of $L$ spin-1 sites,

```math
H_L = \sum_{j=1}^{L} \bigl(\cos\theta\, X_{j,j+1} + \sin\theta\, X_{j,j+1}^2\bigr), \qquad
X_{j,j+1} = \mathbf{S}_j \cdot \mathbf{S}_{j+1}, \qquad \mathbf{S}_{L+1} = \mathbf{S}_1 .
```

The unit cell is one site, lengths $L$ count sites, and there is no on-site term ($o = 0$). The
angle $\theta$ is an exact rational number of radians whose sine and cosine are enclosed in
interval arithmetic.

## Reflection positivity

With Cartesian spin-1 generators $G_\alpha = i S^\alpha$ and
$`Q_{\alpha\beta} = -\frac12(G_\alpha G_\beta + G_\beta G_\alpha)`$,

```math
-h = \bigl(\cos\theta - \tfrac12 \sin\theta\bigr) \sum_\alpha G_\alpha \otimes G_\alpha
     - \sin\theta \sum_{\alpha\beta} Q_{\alpha\beta} \otimes Q_{\alpha\beta}, \qquad o = 0,
```

with nonnegative weights at $`\theta \in \{0, -1/20, -1/10\}`$. `BLBQLiftedSeed.verify_rp` checks
the exact rational operator identity, the sign of both weights in interval arithmetic, and the
unitary equivalence to the $S^z$-basis Hamiltonian. This implies self-adjointness and positive
semidefiniteness of the two-site transfer operator $X_{\beta_0}^2$, which underpins both the
spacetime bootstrap for even $L \ge n_0$ and the sector capped-mass trace lifting for even
$`16 \le L \le n_0 - 2`$.

## Seeds and certified bounds

For each point, three regimes combine to cover every even $L \ge 2$ with a unique ground state:

1. **Asymptotic regime (even $L \ge n_0$):** Replays the stored `blbq_lifted_seed` certificate
   (`BLBQLiftedSeed.check`) and recomputes `certified_gap_bound` from its seed defects
   $(\varepsilon_{\mathrm{s}}, \varepsilon_\tau)$ at $(n_0, \beta_0)$:

| $\theta$ | $n_0$ | $\beta_0$ | $\varepsilon_{\mathrm{s}}$ | $\varepsilon_\tau$ | asymptotic gap ≥ |
|---|---:|---:|---:|---:|---:|
| $0$ | $56$ | $667/32$ | $838236329/10^{11}$ | $8066088089/(5\cdot 10^{11})$ | $0.15014871$ |
| $-1/20$ | $84$ | $30$ | $8484995187/10^{12}$ | $8388975877/(5\cdot 10^{11})$ | $0.10321054$ |
| $-1/10$ | $84$ | $28$ | $47310140947/10^{12}$ | $73643753913/10^{12}$ | $0.04954158$ |

2. **Short rings ($`L \in \{2, 4, 6, 8\}`$):** Complete verified spectra via
   `BLBQLiftedSeed.TwistedRings.full_levels` enclose $E_0(L)$ and $E_1(L)$ directly.
3. **Intermediate bridge rings ($`L \in \{10, 12, \dots, n_0 - 2\}`$):** At the table temperature
   $\beta_{\mathrm{tab}}$ and shift $\kappa$ of `blbq_lifted_seed`, any shifted trace upper bound
   $`Z_L^+ \ge \mathrm{Tr}\,e^{-\beta_{\mathrm{tab}}(H_L + \kappa L)}`$ and variational ground-state
   upper bound $E_{\mathrm{trial}}(L) \ge E_0(L)$ imply

```math
1 + e^{-\beta_{\mathrm{tab}}(E_1(L) - E_0(L))} \le
  e^{\beta_{\mathrm{tab}}(E_{\mathrm{trial}}(L) + \kappa L)}\, Z_L^+ ,
```

   yielding $\Delta_L = E_1(L) - E_0(L) \ge -\beta_{\mathrm{tab}}^{-1}\log(\delta_L)$ whenever
   $`\delta_L = e^{\beta_{\mathrm{tab}}(E_{\mathrm{trial}}(L) + \kappa L)} Z_L^+ - 1 \in (0, 1)`$.
   For $`L \in \{10, 12, 14\}`$, $Z_L^+$ is read directly from the verified untwisted trace table.
   For every even $`L = 2m \in \{16, 18, \dots, n_0 - 2\}`$, the $A_4$-sector masses $M_s(14)$ and
   polynomial-filter spectral caps $v_s$ ($`s \in \{I, O, N\}`$) at $q = 14$ give an exact rational
   upper bound $Z_L^+$ by fractional capped-mass lifting (`sum_rpow_le_of_sum_le` /
   `sum_rpow_le_capped`) at exponent $r = L/14 = m/7 > 1$, checked over $\mathbb{Q}$ via
   $B_s^7 \ge M_s(14)^m$ (or $C_s^7 \ge (M_s(14) - v_s^{14})^m$, $B_s = v_s^L + C_s$).
   The trial upper bound $E_{\mathrm{trial}}(L)$ comes from the stored $\chi = 40$ MPS tensor via
   `BLBQLiftedSeed.TrialEnergy`, accelerated by precomputing binary powers of the $1600\times 1600$
   transfer matrix (`PreparedTrial`, verified to agree bit-for-bit with `TrialEnergy.energy_upper`).

| $\theta$ | $\beta_{\mathrm{tab}}$ | $\kappa$ | $\min_{L \le 8} \Delta_L$ | bridge $L$ | $\min_{\mathrm{bridge}} \Delta_L$ (at $L$) | all-even gap ≥ |
|---|---:|---:|---:|---|---:|---:|
| $0$ | $29/2$ | $1.401483$ | $0.593555$ ($L = 8$) | $10..54$ (23 rings) | $0.184125$ ($L = 20$) | $0.150148$ |
| $-1/20$ | $15$ | $1.519173$ | $0.610327$ ($L = 8$) | $10..82$ (37 rings) | $0.126574$ ($L = 20$) | $0.103210$ |
| $-1/10$ | $14$ | $1.634876$ | $0.632110$ ($L = 8$) | $10..82$ (37 rings) | $0.103075$ ($L = 22$) | $0.049541$ |

Every intermediate ring clears the asymptotic record bound with comfortable margin (smallest ratio
$0.1841 / 0.1501 \approx 1.23$ at $\theta = 0$, $0.1266 / 0.1032 \approx 1.23$ at $\theta = -1/20$,
and $0.1031 / 0.0495 \approx 2.08$ at $\theta = -1/10$).

## Reproduce

From the repository root, with `OPENBLAS_NUM_THREADS=1`:

```sh
julia --project=code/julia code/models/blbq_all_even/check.jl
julia --project=code/julia code/models/blbq_all_even/check.jl --full
julia --project=code/julia code/models/blbq_all_even/test/runtests.jl
julia --project=code/julia code/models/blbq_all_even/certify.jl
```

Run times measured on a shared two-core aarch64 machine:

- `check.jl`: 27 s wall (verifies SHA-256 hashes of the immutable `blbq_lifted_seed` inputs,
  replays `BLBQLiftedSeed.check`, verifies exact rational fractional capped-mass lifting and
  interval trace-and-trial bounds on all 97 bridge rings and 12 short rings).
- `check.jl --full`: 4 min 10 s wall (additionally recomputes all 12 short-ring spectra for
  $`L \in \{2, 4, 6, 8\}`$ and all 97 live $\chi = 40$ MPS Frobenius-ball trial energies).
- `test/runtests.jl`: 50 s wall (16/16 tests pass).
- `certify.jl`: 3 min 27 s wall for all three points.

Both `check.jl` and `certify.jl` accept optional point names (`theta_0`, `theta_m1_20`,
`theta_m1_10`).

## What is rigorous

- **Exact arithmetic ($\mathbb{Q}$):** the reflection-positivity identity, SHA-256 input checks,
  the `LiftedSeed.Valid` predicate, every fractional capped-mass lifting witness ($B_s^7 \ge
  M_s(14)^m$ or $C_s^7 \ge (M_s(14) - v_s^{14})^m$), and the comparison between stored upper/lower
  rational enclosures and the target gap.
- **Interval arithmetic (`IntervalArithmetic`):** $\cos\theta$, $\sin\theta$, the Boltzmann
  factors in $e^{\beta_{\mathrm{tab}}(E_{\mathrm{trial}}(L) + \kappa L)} Z_L^+ - 1$, the
  logarithmic gap lower bound $-\beta_{\mathrm{tab}}^{-1}\log(\delta_L)$, and
  `certified_gap_bound`.
- **IEEE binary64 with a priori rounding bounds (`VerifiedSpectra` and `TrialEnergy`):** complete
  spectra for $`L \in \{2, 4, 6, 8\}`$ (and the upstream `blbq_lifted_seed` spectra for $L \le 14$)
  and Frobenius-ball MPS trial energies for $`L \in \{10, 12, \dots, n_0 - 2\}`$, under the
  standard round-to-nearest, gradual-underflow, $\gamma_n$ dot-product model. Stored short-ring
  spectral endpoints and MPS trial energies are padded outward by $10^{-9}$ so full replays across
  different BLAS libraries stay strictly inside the stored bounds.
- **Proved in Lean 4:** `Leaderboard.FiniteBridge`
  (`code/leaderboard/Leaderboard/FiniteBridge.lean`) proves the direct trace-and-trial gap theorem
  (`gapGT_of_shifted_trace_and_trial`), the fractional capped-mass sector bound
  (`sector_rpow_bound`), and the bridge combiner (`uniformGap_of_finite_bridge`) with only the
  standard Lean axioms. The asymptotic doubling chains are formalized in
  `Leaderboard.Records.SpinOneHeisenberg.partial_spectra`,
  `Leaderboard.Records.BilinearBiquadratic.theta_m1_20`, and
  `Leaderboard.Records.BilinearBiquadratic.theta_m1_10`.
- **Not trusted:** the stored $\chi = 40$ MPS tensor weights in `data/models/blbq_lifted_seed/`
  enter solely as variational trial states whose energy upper bounds are rigorously certified.

## Layout

- `IDEAS.md`: route analysis memo and outcome summary.
- `README.md`: this file.
- `src/BLBQAllEven.jl`: short-ring spectral enclosure, exact rational fractional capped-mass
  lifting, precomputed-power MPS trial evaluator (`PreparedTrial`), direct trace-and-trial
  certificate generator, and checker.
- `certify.jl`: regenerates all three certificates under `results/`.
- `check.jl`: fast rational/interval checker (default) and `--full` spectral + trial replay.
- `test/runtests.jl`: unit and regression tests.
- `results/` (symlink to `../../../data/models/blbq_all_even/`): stored certificates
  `certificate_theta_0.json`, `certificate_theta_m1_20.json`, and `certificate_theta_m1_10.json`.
