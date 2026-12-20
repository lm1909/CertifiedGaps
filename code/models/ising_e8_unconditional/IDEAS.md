# Ideas: Unconditional Lean 4 gap proofs for the longitudinal-field Ising chain on the $E_8$ critical line and paramagnetic side

## Goal

Prove unconditional Lean 4 spectral gap theorems (`Leaderboard.Record.Unconditional`, tier
`lean-unconditional`) for the non-integrable longitudinal-field Ising chain
```math
H_L = -\sum_{j=1}^L Z_j Z_{j+1} - g \sum_{j=1}^L X_j - h \sum_{j=1}^L Z_j
```
(`CertifiedGaps.IsingLongitudinal.model g h`) on the **$E_8$ quantum critical line** $g = g_c = 1$
($h \in \{1, 1/2, 1/4\}$) and on the **paramagnetic side** $g = 2 > g_c$ ($h = 1$), at the
minimal seed length $n_0 = 4$ (lowering the certified length threshold from $L_0 = 6$ to
$L_0 = 4$).

Currently, the only `lean-unconditional` theorem in `CertifiedGaps` for the Ising family is
`ising-g-1-4-h-1-20` ($g = 1/4, h = 1/20$, deep inside the ferromagnetic ordered phase $g \ll 1$,
at $L_0 = 6$). Its kernel proof (`SeedKernel.Ising.Seed`) uses $L = 6, 12$ ($64$ and $4096$
states) and requires roughly 9 GB of memory in `leanchecker`.

## Candidate routes

### Route A: Reuse the `SeedKernel.Ising` dense/chunked trace-bound pipeline at $n_0 = 6$

- *Idea:* Generate a `SeedKernel.Ising`-style witness at $L = 6, 12$ ($4096$ states) for
  $(g, h) = (1, 1)$ or $(1, 1/2)$.
- *Cost and obstacle:* Scales with $2^{12} = 4096$ basis states and dense/chunked spectral
  enclosures; exceeds our 3.5 GB worker memory cap during `lake build` and `leanchecker`, and
  keeps $L_0 = 6$.

### Route B (chosen): Collatz–Wielandt stoquastic Loewner trace bounds at $n_0 = 4$ ($L = 4, 8$)

- *Idea:* In the physical computational basis, $4 H_L$ at $g = m_g / 4$, $h = m_h / 4$ is an exact
  integer real symmetric **stoquastic** matrix (all off-diagonal entries equal $-m_g \le 0$ on
  single-spin flips). No basis change is needed; `CertifiedGaps.IsingLongitudinal.model g h` is
  already reflection positive in the physical basis.
- Applying `Leaderboard.Unconditional.trace_le_of_ground_and_stoquastic` (excluding only the
  all-up state $B = \{0\}$) on $L = 4$ ($16$ states) and $L = 8$ ($256$ states) requires only one
  packed integer ground vector $u$ and one packed positive integer Collatz–Wielandt weight vector
  $w$ per ring, checked in milliseconds by `decide +kernel`.
- *Cost:* $16\times$ fewer states than $n_0 = 6$ ($256$ vs $4096$), zero chunking, seconds to
  build and verify in `leanchecker` under 1 GB RAM, and lowers the threshold length from $L_0 = 6$
  to $L_0 = 4$.
- *Feasibility screen (convex optimization of $\log w$):*
  - $(g = 1, h = 1)$, $\beta_0 = 3$: $\varepsilon_{\mathrm{s}} \approx 1.42 \times 10^{-4}$,
    $\varepsilon_\tau \approx 1.31 \times 10^{-4}$, $\Delta_L \ge 2.56$ for all even $L \ge 4$.
  - $(g = 1, h = 1/2)$, $\beta_0 = 7/2$: $\varepsilon_{\mathrm{s}} \approx 3.39 \times 10^{-3}$,
    $\varepsilon_\tau \approx 4.19 \times 10^{-3}$, $\Delta_L \ge 1.24$ for all even $L \ge 4$.
  - $(g = 1, h = 1/4)$, $\beta_0 = 9/2$: $\varepsilon_{\mathrm{s}} \approx 3.70 \times 10^{-2}$,
    $\varepsilon_\tau \approx 2.20 \times 10^{-2}$, $\Delta_L \ge 0.49$ for all even $L \ge 4$.
  - $(g = 2, h = 1)$, $\beta_0 = 4$: $\varepsilon_{\mathrm{s}} \approx 9.01 \times 10^{-3}$,
    $\varepsilon_\tau \approx 8.24 \times 10^{-3}$, $\Delta_L \ge 0.87$ for all even $L \ge 4$.
  - $(g = 2, h = 1/2)$: inadmissible at $n_0 = 4$ with $|B| = 1$ because $T_8 \ge 0.62$ (strong
    transverse mixing requires a larger excluded set $B$ or $n_0 = 6$).

## Outcome

Route B succeeded on all four target points ($(1, 1)$, $(1, 1/2)$, $(1, 1/4)$ on the $E_8$
critical line and $(2, 1)$ in the paramagnetic phase), producing four `Record.Unconditional` Lean 4
theorems at $L_0 = 4$ verified inside the Lean 4 kernel (`decide +kernel`, standard axioms only)
alongside exact standalone JSON certificates.
