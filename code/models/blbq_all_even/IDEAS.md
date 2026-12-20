# All-even-length certified gaps for the spin-1 Haldane phase ($L_0 = 2$): route analysis

The strongest certified spectral gaps in the Haldane phase of the spin-1 bilinear–biquadratic ring,

```math
H_L = \sum_{j=1}^L \bigl(\cos\theta\,\mathbf{S}_j \cdot \mathbf{S}_{j+1} +
  \sin\theta\,(\mathbf{S}_j \cdot \mathbf{S}_{j+1})^2\bigr),
```

live in `code/models/blbq_lifted_seed` at $\theta = 0$ (the spin-1 Heisenberg chain, $\Delta_L \ge
0.150148$ for even $L \ge 56$), $\theta = -1/20$ ($\Delta_L \ge 0.103210$ for even $L \ge 84$), and
$\theta = -1/10$ ($\Delta_L \ge 0.049541$ for even $L \ge 84$). Even combining all prior spin-1
Heisenberg certificates leaves all 17 short even rings $L = 2, 4, \dots, 34$ uncovered at any
positive certified gap, and leaves $L = 36, \dots, 54$ only at $0.072930$ instead of $0.150148$;
at $\theta = -1/20$ and $-1/10$, all 41 even lengths $L = 2, 4, \dots, 82$ are uncovered.

Our goal is to lower the certified threshold all the way to **$L_0 = 2$ (every even ring length)**
for all three Haldane-phase points while preserving their full record gap bounds.

## Candidate routes

1. **Direct exact diagonalization or Lanczos up to $L = 54$ or $82$.**
   Infeasible: $3^{20} \approx 3.5 \times 10^9$ already exhausts dense/Lanczos memory on rings well
   below $L = 54$, let alone $L = 82$.
2. **A shorter spacetime-bootstrap seed at $n_0 = 2$ or $n_0 = 16$.**
   Fails: the correlation length of the spin-1 Heisenberg chain is $\xi \approx 6.03$, so the
   spatial purity $P_{\mathrm{s}}(n_0, \beta_0)$ is outside the admissible doubling region for
   small $n_0$, and temperature lifting at $n_0 = 36$ only reaches $0.072930$ (still leaving
   $L \le 34$ uncovered).
3. **Direct trace-and-trial finite-length bridge (chosen).**
   For any Hermitian Hamiltonian $H_L$ with eigenvalues $E_0 \le E_1 \le \dots$, any $\beta_0 > 0$,
   and shift $\kappa$:
   ```math
   e^{-\beta_0(E_0 + \kappa L)} + e^{-\beta_0(E_1 + \kappa L)} \le
     Z_L^{\mathrm{shift}}(\beta_0) = \mathrm{Tr}\,e^{-\beta_0(H_L + \kappa L)} \le Z_L^+.
   ```
   Given any variational trial upper bound $E_0(L) \le E_{\mathrm{trial}}(L)$, multiplying by
   $e^{\beta_0(E_0 + \kappa L)} \le e^{\beta_0(E_{\mathrm{trial}}(L) + \kappa L)}$ gives
   ```math
   1 + e^{-\beta_0(E_1 - E_0)} \le e^{\beta_0(E_{\mathrm{trial}}(L) + \kappa L)} Z_L^+,
   ```
   ```math
   \Delta_L = E_1 - E_0 \ge
     -\frac{1}{\beta_0} \log\bigl(e^{\beta_0(E_{\mathrm{trial}}(L) + \kappa L)} Z_L^+ - 1\bigr),
   ```
   whenever the right-hand argument lies in $(0, 1)$, which simultaneously proves uniqueness of the
   ground state ($E_1 > E_0$).
   - **For $`L \in \{2, 4, 6, 8\}`$:** Complete verified spectra (`TwistedRings.full_levels`)
     enclose $E_0(L)$ and $E_1(L)$ directly in seconds.
   - **For $`L \in \{10, 12, 14\}`$:** $Z_L^+$ is read directly from the verified untwisted trace
     table of `blbq_lifted_seed` at $\beta_0$.
   - **For every even $`L \in \{16, 18, \dots, n_0 - 2\}`$:** The verified $A_4$-sector traces
     $M_s(14)$ and polynomial-filter spectral caps $v_s$ ($`s \in \{I, O, N\}`$) at $q = 14$ give
     an exact rational upper bound $Z_L^+ \ge Z_L^{\mathrm{shift}}(\beta_0)$ via fractional
     capped-mass lifting (`CertifiedGaps.sum_rpow_le_of_sum_le` /
     `CertifiedGaps.sum_rpow_le_capped`) at real exponent $r = L / 14 = (L / 2) / 7 > 1$, verified
     purely over $\mathbb{Q}$ by checking $B_s^7 \ge M_s(14)^{L/2}$ (or
     $C_s^7 \ge (M_s(14) - v_s^{14})^{L/2}$).
   - **For every even $`L \in \{10, 12, \dots, n_0 - 2\}`$:** The already-stored $\chi = 40$
     translation-invariant MPS tensor from `data/models/blbq_lifted_seed/trial_*.json` gives a
     rigorous Frobenius-ball upper bound $E_{\mathrm{trial}}(L) \ge E_0(L)$ (`TrialEnergy`) in
     seconds using precomputed binary powers of the $1600 \times 1600$ transfer matrix $E$.

## Screening results

A quick read-only screen against the stored `blbq_lifted_seed` tables and $\chi = 40$ MPS trial
states confirmed that every single intermediate even ring clears the asymptotic record bound with
substantial margin:

- $\theta = 0$ (target $\ge 0.150148$, $n_0 = 56$): $\Delta_2, \Delta_4, \Delta_6, \Delta_8 \ge
  0.5935$; minimum direct trace-and-trial gap over even $L = 10..54$ is $0.184126$ (at $L = 20$).
- $\theta = -1/20$ (target $\ge 0.103210$, $n_0 = 84$): $\Delta_2, \Delta_4, \Delta_6, \Delta_8 \ge
  0.6103$; minimum direct trace-and-trial gap over even $L = 10..82$ is $0.126575$ (at $L = 20$).
- $\theta = -1/10$ (target $\ge 0.049541$, $n_0 = 84$): $\Delta_2, \Delta_4, \Delta_6, \Delta_8 \ge
  0.6321$; minimum direct trace-and-trial gap over even $L = 10..82$ is $0.103076$ (at $L = 22$).

## Chosen route

Implement the direct trace-and-trial bridge in `code/models/blbq_all_even/` (reusing the verified
`blbq_lifted_seed` library and immutable input data without modifying any existing certificate),
formalize the core bridge inequality `gapGT_of_trace_upper_and_trial` in Lean 4 under
`code/leaderboard/Leaderboard/FiniteBridge.lean`, and add $L_0 = 2$ certified rows to
`home_page/_data/records.yml` for $\theta = 0, -1/20, -1/10$.

## Outcome

Succeeded on all three Haldane-phase points (`theta_0`, `theta_m1_20`, `theta_m1_10`), lowering
the certified threshold from $L_0 = 56$ ($\theta = 0$) and $L_0 = 84$ ($\theta = -1/20, -1/10$)
all the way to **$L_0 = 2$ (every even ring length)** while keeping the full record gap bounds:

- $\theta = 0$ (spin-1 Heisenberg): $\Delta_L \ge 0.150148$ for every even $L \ge 2$ (short-ring
  min $0.593555$ at $L = 8$; 23 bridge rings $L = 10..54$ have min $0.184125$ at $L = 20$).
- $\theta = -1/20$: $\Delta_L \ge 0.103210$ for every even $L \ge 2$ (short-ring min $0.610327$ at
  $L = 8$; 37 bridge rings $L = 10..82$ have min $0.126574$ at $L = 20$).
- $\theta = -1/10$: $\Delta_L \ge 0.049541$ for every even $L \ge 2$ (short-ring min $0.632110$ at
  $L = 8$; 37 bridge rings $L = 10..82$ have min $0.103075$ at $L = 22$).

The general bridge inequality, fractional capped-mass sector bound, and finite-bridge combiner
were formalized in Lean 4 in `code/leaderboard/Leaderboard/FiniteBridge.lean` and kernel-checked
with `leanchecker`. No existing certificates or files under `data/models/blbq_lifted_seed/`
were modified.
