# Spin-1 Heisenberg ring: the seed at 56 sites from eigenvalue windows of rings up to 14 sites

No new gap certificate. This model is a Lean 4 reduction of the two seed hypotheses of the best
spin-1 record, `Leaderboard.Records.SpinOneHeisenberg.partial_spectra`
($`\Delta_L > \log(22.864973)/(667/32) \approx 0.1501`$ for every even $`L \ge 56`$), to three
finite statements about eigenvalues of twisted rings of at most 14 sites and one ring of 112
sites, together with a Julia certificate in interval arithmetic that the three statements hold.
The theorem is **not** unconditional: the three hypotheses are not proved in Lean.

| statement | where | status |
|---|---|---|
| `ShortTables` ∧ `LevelCounts` ∧ `Trial` ⟹ seed inequalities at $`(56, 667/32)`$ | `Leaderboard.SpinOneLevelSeed.seedBounds_of_levels` | Lean 4 theorem, axioms `propext`, `Classical.choice`, `Quot.sound` |
| `ShortTables` ∧ `LevelCounts` ∧ `Trial` ⟹ gap $`> 0.1501`$, even $`L \ge 56`$ | `Leaderboard.SpinOneLevelSeed.gap_fiftysix_of_levels` | Lean 4 theorem, same axioms |
| `ShortTables`: 27 traces at $`\beta = 2, 3, 4`$, rings of 4, 6, 8 sites, within $`10^{-8}`$ | `check.jl` | verified spectra, interval arithmetic (Julia); hypothesis in Lean |
| `LevelCounts`: 3010 eigenvalue windows, 8855 eigenvalues, rings of 4, …, 14 sites | `check.jl`, `check.jl --full` | verified spectra, interval arithmetic (Julia); hypothesis in Lean |
| `Trial`: an eigenvalue of the ring of 112 sites below $`-112\kappa`$ | `check.jl` | matrix-product state, interval arithmetic (Julia); hypothesis in Lean |

## Model

The periodic spin-1 Heisenberg ring of $`n`$ sites (lengths count sites),
$`H_n = \sum_{j=1}^{n} \mathbf{S}_j \cdot \mathbf{S}_{j+1}`$, with the closing bond twisted by a
rotation about the $`z`$ axis by $`0`$, $`\pi`$ or $`2\pi/3`$ (twists $`g = 1, P, C`$). The
shifted traces are $`e^{-\beta \kappa n} Z_n(\beta, g)`$ with
$`Z_n(\beta, g) = \mathrm{Tr}\, e^{-\beta H_n(g)}`$ and $`\kappa = 1401483/10^6`$, the shift of
[`code/models/blbq_lifted_seed`](../blbq_lifted_seed/) at `theta_0`. In Lean the three
Hamiltonians are `hamiltonian n`, `twistedHamiltonian n` and `cTwistedHamiltonian n` (Cartesian
basis); the Julia code uses the $`S^z`$ basis with the twist spread over all bonds by a diagonal
gauge (`TwistedRings` of `blbq_lifted_seed`).

## Reflection positivity

Unchanged from the spin-1 record: in the Cartesian basis
$`-\mathbf{S}_j \cdot \mathbf{S}_{j+1} = \sum_\alpha G_{\alpha,j} \otimes G_{\alpha,j+1}`$ with
the real antisymmetric $`G_\alpha = i S^\alpha`$ and $`o = 0`$. Nothing is re-verified here; the
Lean theorem inherits it through the record `partial_spectra`.

## Result

**Before.** The record is a Lean theorem from the two seed inequalities
$`1 - P_{\mathrm{s}}(56, 667/32) \le 0.0083823633`$ and
$`1 - P_\tau(112, 667/32) \le 0.016132177`$. They are certified by `blbq_lifted_seed` in Julia,
and the argument from spectra to the inequalities (sector decomposition, one more length, tail
bound, lifted seed) is a paper proof in its `METHOD.md`.

**After.** That argument is a Lean theorem, instantiated with the data of the stored certificate
`data/models/blbq_lifted_seed/certificate_theta_0.json`. What remains open in Lean:

- `ShortTables`: $`|e^{-b\kappa n} Z_n(b, g) - c_b(g, n)| \le 10^{-8}`$ for $`b = 2, 3, 4`$ and
  $`n = 4, 6, 8`$ (27 numbers; the centers are `shortRows` of the Lean data file).
- `LevelCounts`: each listed window $`(lo, hi)`$, in units $`10^{-13}`$, holds at least its
  listed number of eigenvalues of the twisted ring Hamiltonian:

  | $`n`$ | windows ($`1, P, C`$) | eigenvalues ($`1, P, C`$) |
  |---:|---:|---:|
  | 4 | 2, 2, 3 | 4, 2, 4 |
  | 6 | 2, 3, 3 | 4, 6, 4 |
  | 8 | 3, 4, 5 | 9, 7, 7 |
  | 10 | 255, 480, 764 | 1480, 1480, 1480 |
  | 12 | 173, 328, 520 | 1008, 1008, 1008 |
  | 14 | 79, 152, 232 | 448, 448, 448 |

  3010 windows and 8855 eigenvalues in all. The rings of 10, 12, 14 sites use all stored levels
  of `blbq_lifted_seed`; the rings of 4, 6, 8 sites only their lowest levels.
  A window is a verified enclosure widened by a quarter of its radius plus $`5 \times 10^{-12}`$;
  enclosures closer than $`10^{-10}`$ share a window. The widening is what lets a replay pass:
  two runs of the Lanczos enclosures on one machine differed by up to 1% of the radius.
- `Trial`: $`H_{112}`$ has an eigenvalue below $`-112\kappa = -156.966096`$ (the stored
  matrix-product state of bond dimension 40 has energy at most $`-156.966150`$).

**The chain** (`Leaderboard/SpinOneLevelSeed.lean`). Two Lean lemmas are used three times:

1. *One more length* (`Leaderboard/NextLength.lean`): at fixed $`\beta'`$, upper bounds on the
   traces of the ring of $`m + 2`$ sites from two-sided bounds on the rings of $`4, \dots, m`$
   sites.
2. *Tail bound* (`Leaderboard/FixedEnclosure.lean`): for $`\beta \ge \beta'`$, separated
   windows with at least $`m_j`$ eigenvalues in $`(lo_j, hi_j)`$ and
   $`U \ge \mathrm{Tr}\, e^{-\beta' H}`$,
   ```math
   \sum_j m_j e^{-\beta\, hi_j} \le \mathrm{Tr}\, e^{-\beta H} \le
   \sum_j m_j e^{-\beta\, lo_j} + \Bigl(U - \sum_j m_j e^{-\beta' hi_j}\Bigr)^{\beta/\beta'} .
   ```

| ring | $`\beta'`$ | bound $`U`$ on the shifted trace at $`\beta'`$ ($`1, P, C`$) | enclosed at |
|---:|---:|---|---|
| 10 | 2 | 3.548543451776, 3.120999097522, 3.225607432222 (from 4, 6, 8) | $`3, 4, 29/2`$ |
| 12 | 3 | 2.317995732612, 1.924131488994, 2.020152999088 (from 4, …, 10) | $`4, 29/2`$ |
| 14 | 4 | 1.827193283121, 1.504451643002, 1.58384229182 (from 4, …, 12) | $`29/2`$ |
| 4, 6, 8 | 4 | center $`+ 10^{-8}`$ (`ShortTables`) | $`29/2`$ |

The 18 enclosures at $`\beta_0 = 29/2`$, widened by $`10^{-9}`$, form the table of the lifted
seed `seed56`; every one lies inside the corresponding row of the stored table of
`blbq_lifted_seed`, whose filters, caps, masses and lift data `seed56` copies.
`CertifiedGaps.LiftedSeed.purities` then gives the seed at
$`\beta = (23/16)\,\beta_0 = 667/32`$ with the stored defects
$`838236329/10^{11}`$ and $`8066088089/(5 \cdot 10^{11})`$, below the record's.

**Kernel cost.** A Boltzmann weight is a natural number in units $`10^{-30}`$ computed by a
Horner recursion with one rounded integer division per step (`expLoN`, `expHiN`); see
`IDEAS.md` for the measurements that led to this. Measured build times are under `Reproduce`.

**What it does not do.** None of the three hypotheses is checked by the Lean kernel, and
`LevelCounts` is large: 8855 eigenvalues, of rings up to $`3^{14}`$ states, with windows about
as narrow as the verified enclosures of `blbq_lifted_seed` (radii $`6 \times 10^{-10}`$ to
$`2.3 \times 10^{-8}`$ on the rings of 10, 12, 14 sites). A kernel proof of the counts needs
Ritz vectors and Gram matrices of that size (the bridge `TailEnclosure.card_le_card_window`
exists); no such proof was attempted. A design with fewer
windows may exist: on the rings of 10, 12, 14 sites the tails at $`\beta_0`$ are $`10^{-12}`$ to
$`10^{-21}`$ against rows of width $`10^{-7}`$ (on the rings of 4, 6, 8 sites they reach
$`4 \times 10^{-8}`$), but the same windows also serve the steps at $`\beta' = 2, 3, 4`$. It was
not explored.

Two facts about the Julia matrices are used and not proved by machine. First, they are the
$`S^z`$-basis rings with the twist spread over all bonds by a diagonal gauge, while the Lean
matrices are in the Cartesian basis with the twist on the closing bond; the two are unitarily
equivalent, and the only check here is a floating-point comparison with dense seam-twisted
rings of 4 and 6 sites (`test/runtests.jl`). Second, the multiplicities of the momentum and
$`S^z`$ blocks (equal spectra of blocks related by a symmetry) are those of `TwistedRings.jl`
of `blbq_lifted_seed`, argued on paper there.

## Reproduce

From the repository root (Julia 1.12, `OPENBLAS_NUM_THREADS=1`; times on a 2-core aarch64
machine, other jobs running):

```sh
julia --project=code/julia code/models/spin1_level_seed/certify.jl        # 2 min 51 s
julia --project=code/julia code/models/spin1_level_seed/check.jl          # 2 min 15 s
julia --project=code/julia code/models/spin1_level_seed/check.jl --full   # 6 min 56 s (julia -t 2)
julia --project=code/julia code/models/spin1_level_seed/test/runtests.jl  # 58 s
lake build Leaderboard.SpinOneLevelSeed  # Lean: kernel checks 2 to 6 min, the rest 1 to 4 min
```

`certify.jl` reads the stored levels and trial state of `blbq_lifted_seed` (it does not change
them) and rewrites `results/certificate.json` and
`code/leaderboard/Leaderboard/SpinOneLevelSeedData.lean`; `check.jl` fails if the Lean data file
differs from the certificate by one byte.

## What is rigorous

- **Lean 4 kernel:** the implication from `ShortTables`, `LevelCounts` and `Trial` to the seed
  inequalities and the gap, including every rational and integer condition (filters, caps,
  ordering of the windows, fixed-point enclosures of the exponentials, $`D^p \le T^q`$ for the
  tails, the conditions of the lifted seed), by `decide +kernel`. No `sorry`, no
  `native_decide`, no new axiom.
- **Julia, exact integer and rational arithmetic:** `Rules.jl` of `spin1_short_table` mirrors the
  Lean definitions and `src/Verify.jl` re-checks the same conditions; this guards the generator
  and is not part of the proof.
- **Julia, interval arithmetic** (not Lean): the three hypotheses. Complete spectra of the rings
  of 4, 6, 8 sites come from `CertifiedGaps.VerifiedSpectra.verified_eigen` on every momentum
  and $`S^z`$ block; the levels of the rings of 10, 12, 14 sites are the stored verified levels
  of `blbq_lifted_seed` (hash-pinned as inputs), or recomputed with `--full`; the trial energy is
  that model's `trial_energy_upper`. Trusted base: IEEE binary64, round to nearest, BLAS with
  the $`\gamma_n`$ dot-product bound, as stated in `CertifiedGaps.VerifiedSpectra`;
  `IntervalArithmetic` for the sums. A window count is the number of enclosed eigenvalue indices
  whose whole enclosure lies inside the open window.
- **Floating point only:** the proposals of filters and caps (`Design.jl` of
  `spin1_short_table`); they are checked exactly afterwards.
- **Platform:** generated on aarch64 Linux; `check.jl` compares only against exact integer and
  rational data.

## Layout

| entry | content |
|---|---|
| `IDEAS.md` | route analysis |
| `certify.jl`, `check.jl` | generator and checker (`--full` recomputes the levels of 10, 12, 14 sites) |
| `src/Spin1LevelSeed.jl` | parameters, windows, the chain of bounds and enclosures |
| `src/Verify.jl` | exact conditions and verification of the three hypotheses |
| `src/LeanData.jl` | text of the Lean data file |
| `src/Certificate.jl` | certificate encoding, `certify`, `check` |
| `test/runtests.jl` | unit and regression tests |
| `results/certificate.json` | windows with verified counts, filters, caps, bounds and enclosures |

The code of two other models is shared, not copied: `src/Spin1LevelSeed.jl` includes
`spin1_short_table/src/Spin1ShortTable.jl` (rules, design) and
`blbq_lifted_seed/src/BLBQLiftedSeed.jl` (spectra, stored seed, trial state). The Lean side is in
`code/leaderboard/Leaderboard/`: `FixedEnclosure.lean`, `SpinOneTraceChain.lean`,
`SpinOneLevelSeed.lean`, and the generated `SpinOneLevelSeedData.lean` with its kernel checks
`SpinOneLevelSeedChecks.lean`.
