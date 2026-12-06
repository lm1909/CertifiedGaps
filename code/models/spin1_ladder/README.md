# Two-leg spin-1 Heisenberg ladder

**Certified at $J_\perp = 16, 14, 12, 10,$ and $9$:** for every even ring length $L \ge 4$
two-spin rungs ($N = 2L \ge 8$ spin-1 sites, $4 \mid N$), the ground state is unique and the
spectral gap satisfies $\Delta_L \ge 5.062407, 3.815730, 2.581652, 1.323101,$ and $0.618341$
(the interval bound `certified_gap_bound`; the companion 14-step Lean 4 theorems in
`Leaderboard.Records.SpinOneLadder` prove $\Delta_L > 5.062308, 3.815640, 2.581570, 1.323032,$
and $0.618281$). Every bound uses a coupled half-length seed at $n_0 = 4$ rungs (complete
verified 4-rung spectrum combined with rigorous Rayleigh–Ritz upper bounds on 6 key $S^z = 0$
blocks of the 8-rung ring via core `RitzBounds`, padded by $10^{-8}$ in each defect). All
bounds are rounded **down**; exact rationals are stored in `results/`.

| Rung coupling $J_\perp$ | Seed $(n_0, \beta_0)$ | Certified gap $\Delta_L \ge$ | Lengths covered |
|---|---|---:|---|
| $16$ | $(4, 9/16)$ rungs, coupled | $5.062407$ | every even $L \ge 4$ rungs ($N \ge 8$ spins, $4 \mid N$) |
| $14$ | $(4, 5/8)$ rungs, coupled | $3.815730$ | every even $L \ge 4$ rungs ($N \ge 8$ spins, $4 \mid N$) |
| $12$ | $(4, 11/16)$ rungs, coupled | $2.581652$ | every even $L \ge 4$ rungs ($N \ge 8$ spins, $4 \mid N$) |
| $10$ | $(4, 13/16)$ rungs, coupled | $1.323101$ | every even $L \ge 4$ rungs ($N \ge 8$ spins, $4 \mid N$) |
| $9$ | $(4, 15/16)$ rungs, coupled | $0.618341$ | every even $L \ge 4$ rungs ($N \ge 8$ spins, $4 \mid N$) |
| $17/2, 8$ | coupled seed at $n_0 = 4$ fails | — | no certificate |

## Model

The two-leg spin-1 antiferromagnetic Heisenberg ladder on a periodic ring of $L$ two-spin rungs
($c = 2$ spins per cell, $d = 9$, $N = 2L$ spins; lengths $L$ and $n_0$ count rungs; leg
coupling $J_\parallel = 1$):

```math
H_L = \sum_{j=1}^L \bigl(\mathbf{S}_{1,j} \cdot \mathbf{S}_{1,j+1}
      + \mathbf{S}_{2,j} \cdot \mathbf{S}_{2,j+1}\bigr)
      + J_\perp \sum_{j=1}^L \mathbf{S}_{1,j} \cdot \mathbf{S}_{2,j},
\qquad \mathbf{S}_{a,j}^2 = 2I.
```

The ladder has a unique gapped ground state for all $J_\perp \ge 0$, connecting two decoupled
spin-1 Haldane chains at $J_\perp = 0$ smoothly to the rung-singlet phase at large $J_\perp$
without a phase transition (Sénéchal 1995; Todo, Matsumoto, Yasuda, and Takayama 2001).

**Frame.** The Julia certificates work in the $S^z$ rung basis using the integer spin-1
matrices $x = \sqrt{2}\,S^x$, $a = \sqrt{2}\,i S^y$, and $z = S^z$
(`CertifiedGaps.Spins.integer_spin_one`), with uniform $U(1)$ charge
`charge = [2, 1, 0, 1, 0, -1, 0, -1, -2]`, global spin flip `FLIP9`, leg exchange `SWAP9`, and
trivial lattice reflection `I9`, making every symmetry block real symmetric. The Lean 4 model
(`Leaderboard.Models.SpinOneLadder`) uses the Cartesian spin-1 basis $(S^\alpha)_{bc} =
-i\varepsilon_{\alpha bc}$ (`CertifiedGaps.SpinOne.S`). `verify_cartesian_frame()` in
`src/SpinOneLadder.jl` verifies the exact Gaussian-integer basis-change identities for
$U = W N^{-1/2}$ over $\mathbb{Z}[i]$ (proving unitary equivalence for every $L$), and
`test/runtests.jl` independently cross-checks the full dense spectra of both frames at
$L = 2, 3$.

## Reflection positivity

In the $S^z$ basis, the real symmetric involution $R_1 = \mathrm{antidiag}(1, -1, 1)$ satisfies
$R_1 z R_1 = -z$, $R_1 x R_1 = -x$, and $R_1 a R_1 = a$. With $R = R_1 \otimes R_1$ (`R9`,
commuting with $o = J_\perp \mathbf{S}_1 \cdot \mathbf{S}_2$), the inter-rung bond satisfies
the exact rational reflected RP identity

```math
-h = \sum_{a=1}^2 \Bigl(z_a \otimes R z_a R
     + \tfrac{1}{2}\, x_a \otimes R x_a R
     + \tfrac{1}{2}\, a_a \otimes R a_a R\Bigr),
```

verified exactly by `RingModels.verify_rp` in `certify.jl`, `check.jl`, and `test/runtests.jl`.
In the Cartesian basis of `Leaderboard.Models.SpinOneLadder`, the equivalent unreflected
identity is $-h = \sum_{a=1}^2 \sum_{\alpha=1}^3 G_{a,\alpha} \otimes G_{a,\alpha}$ with
$G_\alpha = i S^\alpha$ real antisymmetric and $F = I$ (`bondMatrix_eq`, `oc_eq`).

## Seeds and certified bounds

Every certificate uses a coupled seed at $n_0 = 4$ rungs: the complete verified 4-rung spectrum
(55 real blocks, max dim 127) and rigorous Rayleigh–Ritz upper bounds on 6 key $S^z = 0$ blocks
of the 8-rung ring (ground-state block `momentum = 0`, `flip_parity = +1`, `parities = [+1]`,
4 levels, dim $163{,}129$; five 1-magnon $S^z = 0$ triplet blocks `flip_parity = -1`,
`parities = [-1]`, 2 levels each, dim $162{,}565$), padded by $10^{-8}$ in each defect.

| $J_\perp$ | $\beta_0$ | $\varepsilon_{\mathrm{s}}$ | $\varepsilon_\tau$ | gap $\ge$ (interval) | gap $>$ (Lean) | $\Delta_8$ |
|---|---|---|---:|---:|---:|---:|
| $16$ | $9/16$ | `4830623251931//500000000000000` | `22025064739913//10^15` | $5.062407$ | $5.062308$ | $13.4698$ |
| $14$ | $5/8$ | `3794941410373//250000000000000` | `33930322945157//10^15` | $3.815730$ | $3.815640$ | $11.4904$ |
| $12$ | $11/16$ | `26418439064013//10^15` | `11730810737367//200000000000000` | $2.581652$ | $2.581570$ | $9.5182$ |
| $10$ | $13/16$ | `5981575996377//125000000000000` | `101614417446741//10^15` | $1.323101$ | $1.323032$ | $7.5579$ |
| $9$ | $15/16$ | `33675708085599//500000000000000` | `68514145094679//500000000000000` | $0.618341$ | $0.618281$ | $6.5849$ |

## Reproduce

Run from the repository root with Julia 1.12 in the shared core environment:

```sh
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/spin1_ladder/certify.jl
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/spin1_ladder/check.jl
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/spin1_ladder/check.jl --full
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/spin1_ladder/test/runtests.jl
```

Measured wall times (2-core ARM Linux, `OPENBLAS_NUM_THREADS=1`):
- `certify.jl` (all 5 points): 21 min 03 s (peak RSS 2.85 GB).
- `check.jl` (fast verification against stored Ritz spectra): 2 min 26 s (peak RSS 1.66 GB).
- `check.jl --full` (full 4-rung + selective 8-rung Ritz replay): 20 min 08 s (peak RSS 2.82 GB).
- `test/runtests.jl` (27 assertions): 1 min 32 s (peak RSS 1.45 GB).

## What is rigorous

- **Lean 4 formalization:** `Leaderboard.Models.SpinOneLadder` proves the exact Cartesian bond
  and on-site identities (`bondMatrix_eq`, `oc_eq`), `Leaderboard.Chains.SpinOneLadder`
  kernel-checks all 5 14-step rational chains via `decide +kernel`, and
  `Leaderboard.Records.SpinOneLadder` proves `Record.Seeded` for every even $L \ge 4$ rungs
  using only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Exact rational arithmetic:** the $S^z$-basis Hamiltonian, the Gaussian-integer Cartesian
  equivalence (`verify_cartesian_frame`), the reflected RP factorization, all symmetry checks,
  and the exact rational doubling chain (`rational_gap_chain`).
- **IEEE binary64 + BLAS rounding model (`VerifiedSpectra`, `RitzBounds`):** complete 4-rung
  spectral enclosures (`verified_eigen`) and rigorous 8-rung Rayleigh–Ritz eigenvalue upper
  bounds (`ritz_upper_bounds`) with explicit a priori dot-product rounding bounds
  (round-to-nearest, gradual underflow, $\gamma_K$ bound valid for any summation order and FMA).
  `KrylovKit` Lanczos is used only to propose trial subspaces and is never trusted.
- **Interval arithmetic:** partition-function enclosures (`log_partition_enclosure`,
  `log_partition_lower`), coupled seed defects (`coupled_seed_bounds`), and the 48-step interval
  doubling bound (`certified_gap_bound`).
- **Diagnostics only (not used in any proof):** `scripts/scan.jl`, the choice of $\beta_0$,
  and the 8-rung Krylov reference gaps quoted in `records.yml`.

## Layout

Stored results live in [`data/models/spin1_ladder/`](../../../data/models/spin1_ladder/); this
directory's `results/` is a relative symlink to that canonical location.

- `IDEAS.md`: route analysis memo written before computing.
- `README.md`: model overview, bounds, and reproduction instructions.
- `certify.jl`: certificate generator (core `certify_point`, `coupled_seed_bounds`, `RitzBounds`).
- `check.jl`: standalone checker (fast by default, `--full` replays all 8-rung Ritz bounds).
- `src/SpinOneLadder.jl`: exact $S^z$-basis `RingModel`, reflected RP certificate, exact
  Gaussian-integer Cartesian equivalence check, and Cartesian reference Hamiltonian.
- `src/RitzSeeds.jl`: coupled $n_0 = 4$ selective Ritz driver and hash-pinned `SOURCES`
  (`src/SpinOneLadder.jl`, `src/RitzSeeds.jl`, `certify.jl`, `check.jl`).
- `src/ritz_points.jl`: certified coupling list (deliberately outside `SOURCES`).
- `scripts/scan.jl`: exploratory rung-coupling scan (diagnostic only).
- `test/runtests.jl`: unit and regression tests (frame check, reflected RP, Cartesian spectrum
  match at $L = 2, 3$, real blocks summing to $9^L$, selective Ritz bounds).
- `results/certificate_Jp<num>_<den>_n4.json`: 5 core-format certificates.
- `results/partial_Jp<num>_<den>_L8.json`: 5 hash-pinned 8-rung Ritz partial spectra.
