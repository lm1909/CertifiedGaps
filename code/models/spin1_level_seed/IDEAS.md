# Route analysis: the seed at 56 sites as a Lean theorem from eigenvalue windows

## Target

The best spin-1 Heisenberg record, `Leaderboard.Records.SpinOneHeisenberg.partial_spectra`
($`\Delta_L > 0.1501`$ for even $`L \ge 56`$), is a Lean theorem *from the two seed inequalities*
at $`(n_0, \beta) = (56, 667/32)`$. Those inequalities are established by
[`code/models/blbq_lifted_seed`](../blbq_lifted_seed/) (point `theta_0`): a Julia certificate plus
four arguments, of which the two lemmas exist only on paper there (`METHOD.md`): the sector
decomposition of the twisted traces, the bound on a trace at one more length (Lemma 2), the tail
bound for partial spectra (Lemma 3), and the lifted seed (OpenAI's Proposition 5.4 in generic
form).

Goal: prove the two seed inequalities *in Lean* from hypotheses that are finite statements about
eigenvalues of explicit matrices, so that no paper argument remains between the spectra and
the gap.

## What already exists in Lean

* `CertifiedGaps.LiftedSeed` with `LiftedSeed.purities` (upstream, `code/lean`): the seed from a
  table of twisted traces at $`\beta_0`$, a trial energy, and the sector representation.
* `exists_ion_approx` (upstream): the sector representation of the spin-1 twisted traces.
* `Leaderboard/NextLength.lean`, `Leaderboard/TailEnclosure.lean` (model `spin1_short_table`):
  Lemma 2 and Lemma 3.

So the paper arguments are all formalized; what is missing is the instance.

## Candidate routes

1. **Instantiate everything with the stored certificate (chosen).** Table of the seed = the
   stored table of `blbq_lifted_seed` at $`\beta_0 = 29/2`$ on rings of 4, …, 14 sites. Each
   entry is derived in Lean from eigenvalue windows and a bound $`U`$ at a smaller $`\beta'`$;
   $`U`$ comes from the shorter rings. Hypotheses: window counts (8855 eigenvalues in 3010
   windows), 27 traces of the complete rings at $`\beta = 2, 3, 4`$, one trial energy.
   Risk: the kernel has to evaluate about 20000 Boltzmann weights.
2. **Design a fresh, smaller seed.** Fewer windows might do: on the rings of 10, 12, 14
   sites the tails $`D^{\beta_0/\beta'}`$ are $`10^{-12}`$ to $`10^{-21}`$, far below the table
   width $`10^{-7}`$, although the same windows also serve the steps at $`\beta' = 2, 3, 4`$.
   A fresh design could not reuse the record `partial_spectra` and its chain certificate, and
   the stored levels are already verified.
   Not needed once route 1 is fast enough; left open.
3. **Prove the trial energy in the kernel too.** The upstream kernel check
   (`SeedKernel/Heisenberg/Trial.lean`) covers a state of bond dimension 26 with energy
   $`-1.40148210`$ per site at 120 sites, above the $`-\kappa = -1.401483`$ needed here, and its
   block powers are fixed at 72 and 120 sites. The trial state here has bond dimension 40.
   Out of scope; `Trial` stays a hypothesis.
4. **Prove the window counts in the kernel.** Each count needs Ritz vectors of dimension up to
   $`3^{14}`$ and a Gram matrix; `TailEnclosure.card_le_card_window` is the bridge. The upstream
   study measures seconds and gigabytes per vector at ten sites. Out of reach here.

## Cost of route 1

The first version used `LevelEnclosure` of `spin1_short_table`: rational Taylor polynomials for
each weight. Measured in the kernel: 52 ms and about 3 MB per weight, for either the power form
or the Horner form of the polynomial; the cost is the repeated evaluation of rational
subterms. 20000 weights would take 17 minutes and cannot be held in memory in one declaration.

Fix: `Leaderboard/FixedEnclosure.lean`. Windows have integer endpoints in units $`10^{-13}`$,
weights are natural numbers in units $`10^{-30}`$, and every Horner step is one integer division
rounded down or up. Measured: 0.7 ms to 2 ms per weight. The soundness proof is short because
the rounded recursion is compared with the exact one term by term.

## Outcome

Route 1 works. `Leaderboard.SpinOneLevelSeed.gap_fiftysix_of_levels` proves the gap of the record
from `ShortTables`, `LevelCounts` and `Trial`; `check.jl` certifies the three hypotheses in
interval arithmetic. The numbers and the measured kernel times are in `README.md`. The theorem
is **not** unconditional. Routes 3 and 4 are what separates it from an unconditional one.
