# Route analysis: the spin-1 trace table without a counting anchor

## Target

`code/lean` proves the gap of the spin-1 Heisenberg ring, $`\Delta_L > \log(1.16321)/(105/4)`$
for every even $`L \ge 60`$, from one hypothesis, `TraceTable60`: nine shifted traces
$`e^{-b_0 \kappa n} Z_n(b_0, g)`$ at $`b_0 = 21/2`$ on the rings of $`n = 6, 8, 10`$ sites with
the twists $`g = 1, P, C`$, each within $`10^{-5}`$ of a printed center
(`SpinOneHeisenberg.gap_sixty_chain_of_table`). `code/models/lean_seeds/README.md` lists what is
missing for an unconditional theorem and names item 1, a kernel-checkable certificate that
$`\rho \le \lambda_{k+1}(H)`$ (a *counting anchor*), "the bottleneck of the whole route".

The aim here is to remove the anchor from the list, in Lean, and to say exactly what is left.

## Candidate routes

1. **Direct Taylor–Horner recursion at $`b_0 = 21/2`$** (OpenAI's route, formalized in
   `CertifiedGaps/Trace/`). Exact, no spectral input. Cost: the Taylor degree grows like
   $`b_0 \lVert H_n \rVert`$ ($`\approx 362`$ at $`n = 10`$, floating-point estimate) and every
   one of the $`3^{10}`$ columns (up to symmetry) is a start vector. The kernel run exists for
   $`n = 4`$ only (`SeedKernel/Heisenberg/ThermalTraces.lean`, about 7 GB).
2. **Levels plus a counting anchor** (`lean_seeds`, studies `spectrum` and `anchor`). The low
   levels come from Ritz vectors; the unlisted levels need $`\rho \le \lambda_{k+1}`$. No cheap
   anchor is known: the comparison operators of `anchor` leave hundreds of levels to count.
3. **Levels plus a trace at a higher temperature** (this model). For
   $`0 < \beta' \le \beta`$ and any set of listed levels,
   ```math
   \sum_{i\ \mathrm{unlisted}} e^{-\beta E_i} \le
   \Bigl(\sum_{i\ \mathrm{unlisted}} e^{-\beta' E_i}\Bigr)^{\beta/\beta'}
   \le \bigl(U - \mathrm{listed}(\beta')\bigr)^{\beta/\beta'},
   \qquad U \ge Z(\beta'),
   ```
   because $`x \mapsto x^{\beta/\beta'}`$ is superadditive on $`[0, \infty)`$. No statement about
   where the unlisted levels lie is needed. A bound $`U`$ at $`\beta' = 3`$ costs a Taylor degree
   of about 93 at $`n = 8`$ instead of 362 at $`n = 10`$, on $`3^8`$ instead of $`3^{10}`$ columns.
4. **The ring of ten sites from the shorter rings** (this model). At fixed $`\beta'`$ the
   twisted traces are power sums $`M_s(n) = \sum_i x_i^n`$ of transfer eigenvalues in the
   sectors $`I, O, N`$. With a cap $`|x_i| \le v`$ and a monic even $`q`$ of degree 2,
   $`\sum_i (v^2 - x_i^2)\, x_i^4 q(x_i)^2 \ge 0`$ bounds $`M_s(10)`$ above by the moments
   $`M_s(4), M_s(6), M_s(8)`$; $`\sum_i x_i^6 q(x_i)^2 \ge 0`$ bounds it below. So the ring of ten
   sites needs no trace of its own at $`\beta'`$. (Lemmas 2 and 3 of
   `code/models/blbq_lifted_seed/METHOD.md`, where the same two steps certify seeds in Julia.)
5. **Lower $`\beta'`$ or a chain of temperatures.** Cheaper traces, but the unlisted weight at
   $`\beta'`$ must stay below about $`0.03`$ for a $`10^{-5}`$ tail at $`\beta/\beta' = 7/2`$.
   `scripts/scan.jl` finds valid designs with 157 windows (406 eigenvalues) at $`\beta' = 2`$,
   78 at $`5/2`$, 51 at $`3`$, 46 at $`7/2`$, and none at $`4`$. $`\beta' = 3`$ is the choice.
6. **The ring of eight sites from the rings of four and six.** The same inequality with one
   moment fewer. A floating-point trial during the design needed hundreds of levels; it is not
   scripted here. Rejected.

## Cost scaling

Routes 3 and 4 together need (i) nine traces at $`\beta' = 3`$ on rings of $`4, 6, 8`$ sites,
(ii) a few low eigenvalue windows per ring, 51 windows in all, each certified by Ritz vectors
and a residual, and (iii) rational arithmetic. The Taylor work of (i) relative to route 1 is
roughly $`(93 \cdot 3^8 \cdot 3^8 \cdot 8)/(362 \cdot 3^{10} \cdot 3^{10} \cdot 10) \approx
1/400`$ (degree × columns × dimension × bonds; floating-point estimate, before symmetry).
The windows of (ii) have radii between $`7 \times 10^{-9}`$ and $`10^{-4}`$.

## Chosen route

Routes 3 and 4, formalized in Lean 4 as a theorem from two explicit hypotheses to `TraceTable60`,
with all rational conditions checked by the kernel; and a Julia certificate, from verified
complete spectra, that the two hypotheses hold.

## Outcome

See `README.md`. The reduction is proved in Lean (`Leaderboard.SpinOneShortTable`); the two
hypotheses are certified here in interval arithmetic and are *not* proved in Lean.
