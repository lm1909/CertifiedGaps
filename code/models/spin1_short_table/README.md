# Spin-1 Heisenberg ring: the trace table at β = 21/2 from short rings at β′ = 3

No new gap certificate. This model is a Lean 4 reduction of the hypothesis `TraceTable60` behind
the spin-1 gap theorem `SpinOneHeisenberg.gap_sixty_chain_of_table`
($`\Delta_L > \log(1.16321)/(105/4) \approx 0.00576`$ for every even $`L \ge 60`$) to two smaller
hypotheses, with no eigenvalue count below a threshold (no *counting anchor*), together with a
Julia certificate in interval arithmetic that the two hypotheses hold. The theorem is **not**
unconditional: the two hypotheses are not proved in Lean.

| statement | where | status |
|---|---|---|
| `TraceTable3` ∧ `LevelCounts` ⟹ `TraceTable60` | `Leaderboard.SpinOneShortTable.traceTable60_of_short` | Lean 4 theorem, axioms `propext`, `Classical.choice`, `Quot.sound` |
| `TraceTable3` ∧ `LevelCounts` ⟹ gap $`> 0.00576`$, even $`L \ge 60`$ | `Leaderboard.SpinOneShortTable.gap_sixty_of_short` | Lean 4 theorem, same axioms |
| `TraceTable3`: nine traces at $`\beta' = 3`$, rings of 4, 6, 8 sites, within $`10^{-5}`$ | `check.jl` | verified spectra, interval arithmetic (Julia); hypothesis in Lean |
| `LevelCounts`: 51 eigenvalue windows, 115 eigenvalues, rings of 6, 8, 10 sites | `check.jl`, `check.jl --full` | verified spectra, interval arithmetic (Julia); hypothesis in Lean |

## Model

The periodic spin-1 Heisenberg ring of $`n`$ sites (lengths count sites),
$`H_n = \sum_{j=1}^{n} \mathbf{S}_j \cdot \mathbf{S}_{j+1}`$, with the closing bond twisted by a
rotation about the $`z`$ axis by $`0`$, $`\pi`$ or $`2\pi/3`$ (twists $`g = 1, P, C`$). The
shifted traces are $`e^{-\beta \kappa n} Z_n(\beta, g)`$ with
$`Z_n(\beta, g) = \mathrm{Tr}\, e^{-\beta H_n(g)}`$ and $`\kappa = 700741/500000`$, as in OpenAI's
table and in `CertifiedGaps/Heisenberg/Seed60.lean`. In Lean the three Hamiltonians are
`hamiltonian n`, `twistedHamiltonian n` and `cTwistedHamiltonian n` (Cartesian basis); the Julia
code uses the $`S^z`$ basis with the twist spread over all bonds by a diagonal gauge
(`TwistedRings` of [`code/models/blbq_lifted_seed`](../blbq_lifted_seed/), at $`\vartheta = 0`$).

## Reflection positivity

Unchanged from the spin-1 record: in the Cartesian basis
$`-\mathbf{S}_j \cdot \mathbf{S}_{j+1} = \sum_\alpha G_{\alpha,j} \otimes G_{\alpha,j+1}`$ with
the real antisymmetric $`G_\alpha = i S^\alpha`$ and $`o = 0`$. Nothing is re-verified here; the
Lean theorem inherits it through `gap_sixty_chain_of_table`.

## Result

**The reduction (Lean).** Two facts replace the direct evaluation of the nine traces at
$`\beta = 21/2`$:

1. *Tail bound* (`Leaderboard/TailEnclosure.lean`, `Leaderboard/LevelEnclosure.lean`). For a
   Hermitian $`H`$, $`0 < \beta' \le \beta`$, pairwise separated windows $`(c_j - \rho_j, c_j +
   \rho_j)`$ holding at least $`m_j`$ eigenvalues, and $`U \ge \mathrm{Tr}\, e^{-\beta' H}`$,
   ```math
   \sum_j m_j e^{-\beta(c_j + \rho_j)} \le \mathrm{Tr}\, e^{-\beta H} \le
   \sum_j m_j e^{-\beta(c_j - \rho_j)} +
   \Bigl(U - \sum_j m_j e^{-\beta'(c_j + \rho_j)}\Bigr)^{\beta/\beta'} .
   ```
   Nothing is assumed about the eigenvalues outside the windows. A window count follows from
   $`m`$ vectors $`Z`$ with $`\rho^2 Z^\dagger Z - W^\dagger W`$ positive definite,
   $`W = HZ - cZ`$ (`card_le_card_window`, `residual_lt_of_posDef`).
2. *One more length* (`Leaderboard/NextLength.lean`). At fixed $`\beta'`$ the twisted traces are
   combinations of the power sums $`M_s(n) = \sum_i x_i^n`$ of the transfer eigenvalues in the
   sectors $`s = I, O, N`$. With a cap $`|x_i| \le v`$ from a polynomial filter,
   $`\sum_i (v^2 - x_i^2)\, x_i^4 (x_i^2 + t)^2 \ge 0`$ and $`\sum_i x_i^6 (x_i^2 + u)^2 \ge 0`$
   bound $`M_s(10)`$ from both sides by $`M_s(4), M_s(6), M_s(8)`$. So the ring of ten sites
   needs no trace of its own at $`\beta'`$.

With $`\beta' = 3`$, $`\beta/\beta' = 7/2`$, the hypotheses of `traceTable60_of_short` are

- `TraceTable3`: $`|e^{-3\kappa n} Z_n(3, g) - c_3(g, n)| \le 10^{-5}`$ for $`n = 4, 6, 8`$, with
  centers (units $`10^{-6}`$; columns $`1, P, C`$)

  | $`n`$ | $`1`$ | $`P`$ | $`C`$ |
  |---:|---:|---:|---:|
  | 4 | 3753211 | 745394 | 1208648 |
  | 6 | 2542017 | 1099646 | 1406359 |
  | 8 | 2274592 | 1384375 | 1594141 |

- `LevelCounts`: each listed window holds at least its listed number of eigenvalues of the
  twisted ring Hamiltonian:

  | $`n`$ | twist | windows | eigenvalues | smallest radius | tail bound $`T`$ |
  |---:|---|---:|---:|---:|---:|
  | 6 | $`1`$ | 2 | 4 | $`6.6 \times 10^{-9}`$ | $`3.30 \times 10^{-6}`$ |
  | 6 | $`P`$ | 3 | 6 | $`1.2 \times 10^{-7}`$ | $`3.96 \times 10^{-6}`$ |
  | 6 | $`C`$ | 4 | 5 | $`3.2 \times 10^{-8}`$ | $`4.74 \times 10^{-6}`$ |
  | 8 | $`1`$ | 4 | 15 | $`8.0 \times 10^{-9}`$ | $`1.57 \times 10^{-6}`$ |
  | 8 | $`P`$ | 5 | 11 | $`4.3 \times 10^{-8}`$ | $`3.60 \times 10^{-6}`$ |
  | 8 | $`C`$ | 7 | 11 | $`1.7 \times 10^{-8}`$ | $`5.50 \times 10^{-6}`$ |
  | 10 | $`1`$ | 5 | 21 | $`1.0 \times 10^{-8}`$ | $`3.56 \times 10^{-6}`$ |
  | 10 | $`P`$ | 10 | 24 | $`1.7 \times 10^{-8}`$ | $`6.57 \times 10^{-6}`$ |
  | 10 | $`C`$ | 11 | 18 | $`1.1 \times 10^{-8}`$ | $`8.08 \times 10^{-6}`$ |

  51 windows and 115 eigenvalues in all; the windows are in
  `code/leaderboard/Leaderboard/SpinOneShortTableData.lean` and `results/certificate.json`.

The upper bounds on $`e^{-30\kappa} Z_{10}(3, g)`$ from the shorter rings are $`2.243591`$,
$`1.661790`$, $`1.795985`$ for $`g = 1, P, C`$; the true values are $`2.239670`$, $`1.652149`$,
$`1.795832`$ (floating point), so the slack is $`3.9 \times 10^{-3}`$, $`9.6 \times 10^{-3}`$,
$`1.5 \times 10^{-4}`$.

**What the reduction changes.** Before, the open input of the Lean theorem was the table at
$`b_0 = 21/2`$ on rings up to ten sites, which `code/lean` reduces further to nine integer totals
of a floored Horner recursion (`HornerTotals60`) that the kernel cannot evaluate at these sizes.
After, the open inputs are the table at $`\beta' = 3`$ on rings up to **eight** sites and 51
window counts. The same Horner formalism at $`\beta' = 3`$ would need a Taylor degree of about 93
on $`3^8`$ columns instead of about 362 on $`3^{10}`$ (floating-point estimates of the degree for
which $`3^n \rho^{N+1}/(N+1)!`$ drops below half the tolerance, $`\rho`$ half the spectral width
times $`\beta`$).

**What it does not do.** Neither hypothesis is checked by the Lean kernel. No kernel run time
or memory was measured for them, so "cheaper" is an estimate of work, not a measured fact. The
window radii are small (down to $`6.6 \times 10^{-9}`$), so kernel Ritz certificates need
residuals below that; the $`C`$ twist needs complex arithmetic. The gap bound itself is the one
already stated in `code/lean` and is weaker than the certified $`0.1501`$ of the root `README.md`.

**Scan over β′** (`scripts/scan.jl`, `results/scan.csv`): the same design at other temperatures;
window counts are certified only at $`\beta' = 3`$.

| $`\beta'`$ | $`\beta/\beta'`$ | windows | eigenvalues | outcome |
|---:|---:|---:|---:|---|
| 2 | 21/4 | 157 | 406 | valid design |
| 5/2 | 21/5 | 78 | 184 | valid design |
| 3 | 7/2 | 51 | 115 | valid design (the certificate) |
| 7/2 | 3 | 46 | 103 | valid design |
| 4 | 21/8 | – | – | no design with at most 200 windows per ring |

A smaller $`\beta'`$ makes the traces cheaper and the list of windows longer. The scan does not
say why $`\beta' = 4`$ fails; it was not investigated.

## Reproduce

From the repository root (Julia 1.12, `OPENBLAS_NUM_THREADS=1`; times on a 2-core aarch64
machine, other jobs running):

```sh
julia --project=code/julia code/models/spin1_short_table/certify.jl       # 2 min 50 s
julia --project=code/julia code/models/spin1_short_table/check.jl         # 40 s to 1 min 35 s
julia --project=code/julia code/models/spin1_short_table/check.jl --full  # 50 s
julia --project=code/julia code/models/spin1_short_table/test/runtests.jl # 1 min 50 s
julia --project=code/julia code/models/spin1_short_table/scripts/scan.jl  # 6 min 30 s
lake build Leaderboard.SpinOneShortTable    # Lean: data file 67 s, theorem 20 s, cached deps
```

`certify.jl` rewrites `results/certificate.json` and
`code/leaderboard/Leaderboard/SpinOneShortTableData.lean`; `check.jl` fails if the Lean data file
differs from the certificate by one byte.

## What is rigorous

- **Lean 4 kernel:** the implication from `TraceTable3` and `LevelCounts` to `TraceTable60` and
  to the gap, including every rational condition (caps, filters, separation of the windows,
  Taylor enclosures of the exponentials, $`D^7 \le T^2`$ for the tail), by `decide +kernel`.
  No `sorry`, no `native_decide`, no new axiom.
- **Julia, exact rational arithmetic:** `src/Rules.jl` mirrors the Lean definitions and
  re-checks the same conditions; it guards the generator and is not part of the proof.
- **Julia, interval arithmetic** (not Lean): the two hypotheses. Complete spectra of the rings
  of 4, 6, 8 sites come from `CertifiedGaps.VerifiedSpectra.verified_eigen` on every momentum and
  $`S^z`$ block; the low levels of the ring of ten sites from Lanczos vectors (untrusted) and the
  residual and polar-factor bound `TwistedRings.enclose_levels`. Trusted base: IEEE binary64,
  round to nearest, BLAS with the $`\gamma_n`$ dot-product bound, as stated in
  `CertifiedGaps.VerifiedSpectra`; `IntervalArithmetic` for the sums. A window count is the
  number of enclosed eigenvalue indices whose whole enclosure lies inside the open window.
  The Julia matrices are the $`S^z`$-basis rings; their unitary equivalence to the Lean
  matrices is standard but is not re-proved here. As a consistency check, the verified traces
  at $`\beta = 21/2`$ on the complete rings of 6 and 8 sites lie within $`10^{-5}`$ of OpenAI's
  centers.
- **Floating point only:** `src/Design.jl` (proposals), `scripts/scan.jl`, the "true values" and
  Taylor-degree estimates quoted above.
- **Platform:** the stored interval bounds were generated on aarch64 Linux; `check.jl` recomputes
  the spectra and compares only against the exact rational data, so last-digit differences of
  LAPACK do not matter.

## Layout

| entry | content |
|---|---|
| `IDEAS.md` | route analysis |
| `certify.jl`, `check.jl` | generator and checker (`--full` recomputes the ring of ten sites) |
| `src/Spin1ShortTable.jl` | parameters, verified spectra, verification of both hypotheses |
| `src/Rules.jl` | exact mirror of the Lean definitions |
| `src/Design.jl` | floating-point proposals of filters, caps, windows and tails |
| `src/LeanData.jl` | text of the Lean data file |
| `src/Certificate.jl` | certificate encoding, `certify`, `check` |
| `scripts/scan.jl` | design scan over $`\beta'`$ |
| `test/runtests.jl` | unit and regression tests |
| `results/certificate.json` | rational data, verified trace bounds and window counts |
| `results/scan.csv` | output of the scan |

The spectra code is shared, not copied: `src/Spin1ShortTable.jl` includes `TwistedRings.jl` and
`TraceTable.jl` of `code/models/blbq_lifted_seed/src`, and the certificate records their hashes
under `borrowed_sha256` as provenance (not enforced: `check.jl` reruns their arithmetic). The
Lean side is in `code/leaderboard/Leaderboard/`: `TailEnclosure.lean`, `NextLength.lean`,
`LevelEnclosure.lean`, `SpinOneShortTable.lean` and the generated `SpinOneShortTableData.lean`.
