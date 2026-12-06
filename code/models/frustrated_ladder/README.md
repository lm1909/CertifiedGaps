# Frustrated spin-1/2 Heisenberg ladder

**Certified at 16 parameter points $(J_\times, J_\perp)$ across the rung-singlet phase:** for
every even ring length $L \ge 4$ two-spin rungs ($N = 2L \ge 8$ spins, $4 \mid N$), the ground
state is unique and the spectral gap satisfies $\Delta_L \ge \Delta_{\mathrm{cert}}$ (from
`0.172028` at $J_\times = 1/2, J_\perp = 7/4$ and `0.180199` at $J_\times = 3/4, J_\perp = 3/2$
up to `2.270259` at $J_\times = 1, J_\perp = 3$, and reaching $J_\perp = 13/8$ with
$\Delta_L \ge 0.451007$ on the composite-spin line $J_\times = 1$, $0.22$ above the first-order
Haldane transition at $J_{\perp,c}(1) \approx 1.4015$). Every bound uses complete verified
spectra of the 4- and 8-rung rings ($n_0 = 4$, 8 and 16 spins) in the unrotated physical $S^z$
basis via `GapCertificates.certify_point`, paired with a Lean 4 formalization in
`Leaderboard.Records.FrustratedLadder`. All bounds are rounded **down**; exact rationals are
stored in `results/`.

| Parameter $(J_\times, J_\perp)$ | Seed $(n_0, \beta_0)$ | Certified gap $\Delta_L \ge$ | Lengths covered |
|---|---|---:|---|
| $(1/4, 3)$ | $(4, 5/2)$ rungs | $0.764833$ | every even $L \ge 4$ rungs ($N \ge 8$ spins, $4 \mid N$) |
| $(1/4, 5/2)$ | $(4, 3)$ rungs | $0.430957$ | every even $L \ge 4$ rungs ($N \ge 8$ spins, $4 \mid N$) |
| $(1/2, 3)$ | $(4, 3)$ rungs | $1.110072$ | every even $L \ge 4$ rungs ($N \ge 8$ spins, $4 \mid N$) |
| $(1/2, 5/2)$ | $(4, 13/4)$ rungs | $0.766362$ | every even $L \ge 4$ rungs ($N \ge 8$ spins, $4 \mid N$) |
| $(1/2, 2)$ | $(4, 15/4)$ rungs | $0.394574$ | every even $L \ge 4$ rungs ($N \ge 8$ spins, $4 \mid N$) |
| $(1/2, 7/4)$ | $(4, 17/4)$ rungs | $0.172028$ | every even $L \ge 4$ rungs ($N \ge 8$ spins, $4 \mid N$) |
| $(3/4, 3)$ | $(4, 7/2)$ rungs | $1.545482$ | every even $L \ge 4$ rungs ($N \ge 8$ spins, $4 \mid N$) |
| $(3/4, 5/2)$ | $(4, 4)$ rungs | $1.169921$ | every even $L \ge 4$ rungs ($N \ge 8$ spins, $4 \mid N$) |
| $(3/4, 2)$ | $(4, 9/2)$ rungs | $0.774432$ | every even $L \ge 4$ rungs ($N \ge 8$ spins, $4 \mid N$) |
| $(3/4, 7/4)$ | $(4, 19/4)$ rungs | $0.541698$ | every even $L \ge 4$ rungs ($N \ge 8$ spins, $4 \mid N$) |
| $(3/4, 3/2)$ | $(4, 11/2)$ rungs | $0.180199$ | every even $L \ge 4$ rungs ($N \ge 8$ spins, $4 \mid N$) |
| $(1, 3)$ | $(4, 27/4)$ rungs | $2.270259$ | every even $L \ge 4$ rungs ($N \ge 8$ spins, $4 \mid N$) |
| $(1, 5/2)$ | $(4, 8)$ rungs | $1.890571$ | every even $L \ge 4$ rungs ($N \ge 8$ spins, $4 \mid N$) |
| $(1, 2)$ | $(4, 41/4)$ rungs | $1.490974$ | every even $L \ge 4$ rungs ($N \ge 8$ spins, $4 \mid N$) |
| $(1, 7/4)$ | $(4, 31/2)$ rungs | $0.905666$ | every even $L \ge 4$ rungs ($N \ge 8$ spins, $4 \mid N$) |
| $(1, 13/8)$ | $(4, 30)$ rungs | $0.451007$ | every even $L \ge 4$ rungs ($N \ge 8$ spins, $4 \mid N$) |

## Model

The frustrated two-leg spin-1/2 Heisenberg ladder with diagonal couplings $J_\times$ on a
periodic ring of $L$ two-spin rungs ($c = 2$ spins per cell, $d = 4$, $N = 2L$ spins; lengths
$L$ and $n_0$ count rungs; leg coupling $J_\parallel = 1$):

```math
H_L = \sum_{j=1}^L \Bigl[
        \bigl(\mathbf{S}_{1,j} \cdot \mathbf{S}_{1,j+1}
              + \mathbf{S}_{2,j} \cdot \mathbf{S}_{2,j+1}\bigr)
        + J_\times \bigl(\mathbf{S}_{1,j} \cdot \mathbf{S}_{2,j+1}
                         + \mathbf{S}_{2,j} \cdot \mathbf{S}_{1,j+1}\bigr)
        + J_\perp\,\mathbf{S}_{1,j} \cdot \mathbf{S}_{2,j}
      \Bigr].
```

Diagonal frustration $J_\times > 0$ drives a quantum phase transition from the rung-singlet
phase ($J_\perp > J_{\perp,c}(J_\times)$) to the Haldane phase. Along the composite-spin line
$J_\times = 1$, every rung total spin $\mathbf{T}_j = \mathbf{S}_{1,j} + \mathbf{S}_{2,j}$
commutes with $H_L$, so the product of rung singlets is the exact ground state above the
first-order transition $J_{\perp,c}(1) \approx 1.4015$ (the spin-1 Haldane energy per bond).

**Physical frame.** No basis rotation is required: `frustrated_ladder(Jx, Jperp)` builds $H_L$
directly in the standard $S^z$ rung basis
$|{\uparrow\uparrow}\rangle, |{\uparrow\downarrow}\rangle, |{\downarrow\uparrow}\rangle, |{\downarrow\downarrow}\rangle$
with exact rational entries, uniform $U(1)$ charge `charge = [2, 0, 0, -2]`, global spin flip
`flip = X ⊗ X`, leg exchange `symmetries = [SWAP]`, and trivial lattice reflection
`reflection = I`, making every symmetry block real symmetric.

## Reflection positivity

Let $`F = (2i S^y) \otimes (2i S^y) = -\sigma^y \otimes \sigma^y`$ on a two-spin rung (`F_RP` in
`src/FrustratedLadder.jl`). Since $2i S^y$ is real antisymmetric with $(2i S^y)^2 = -I$, $F$ is
a real symmetric involution ($F^\top = F$, $F^2 = I$) commuting with the rung term
$o = J_\perp \mathbf{S}_1 \cdot \mathbf{S}_2$ and conjugating $P_a \in \{S_a^x, iS_a^y, S_a^z\}$
by $F S_a^x F = -S_a^x$, $F (i S_a^y) F = i S_a^y$, $F S_a^z F = -S_a^z$. For every rational
$|J_\times| \le 1$, the inter-rung bond satisfies the exact rational reflected RP identity

```math
-h = \frac{1 + J_\times}{2} \sum_{P \in \{S^x, iS^y, S^z\}} (P_1 + P_2) \otimes F(P_1 + P_2)F
     + \frac{1 - J_\times}{2} \sum_{P \in \{S^x, iS^y, S^z\}} (P_1 - P_2) \otimes F(P_1 - P_2)F
```

with real symmetric $o$ (at $J_\times = 1$, only the three symmetric combinations $P_1 + P_2$
with weight $1$ appear). `frustrated_ladder_rp` constructs this certificate;
`RingModels.verify_rp` checks it exactly in `certify.jl`, `check.jl`, and `test/runtests.jl`,
and `Leaderboard.Models.FrustratedLadder.bondMatrix_eq` / `oc_eq` prove it in Lean 4.

## Seeds and certified bounds

All 16 certificates use complete verified spectra of the 4-rung (31 real blocks, max dim 10)
and 8-rung (91 real blocks, max dim 715) rings at $n_0 = 4$ rungs. The Lean column gives the
companion 14-step rational chain proved in `Leaderboard.Records.FrustratedLadder`.

| $(J_\times, J_\perp)$ | $\beta_0$ | $\varepsilon_{\mathrm{s}}$ | $\varepsilon_\tau$ | gap $\ge$ (interval) | gap $>$ (Lean) | $\Delta_8$ |
|---|---|---|---:|---:|---:|---:|
| $(1/4, 3)$ | $5/2$ | `20771176824017//500000000000000` | `36862386606961//10^15` | $0.764833$ | $0.764811$ | $2.3553$ |
| $(1/4, 5/2)$ | $3$ | `87314009821941//10^15` | `40467900005759//10^15` | $0.430957$ | $0.430939$ | $1.8774$ |
| $(1/2, 3)$ | $3$ | `6275468105993//500000000000000` | `974096326541//125000000000000` | $1.110072$ | $1.110053$ | $2.5457$ |
| $(1/2, 5/2)$ | $13/4$ | `3380181864861//125000000000000` | `18715267779237//10^15` | $0.766362$ | $0.766345$ | $2.0540$ |
| $(1/2, 2)$ | $15/4$ | `37116518229907//500000000000000` | `36081704993993//10^15` | $0.394574$ | $0.394559$ | $1.5636$ |
| $(1/2, 7/4)$ | $17/4$ | `17771995383077//125000000000000` | `20603919581481//500000000000000` | $0.172028$ | $0.172015$ | $1.3170$ |
| $(3/4, 3)$ | $7/2$ | `577653924597//500000000000000` | `74175975721//50000000000000` | $1.545482$ | $1.545466$ | $2.7606$ |
| $(3/4, 5/2)$ | $4$ | `182824177721//62500000000000` | `3950158447//1562500000000` | $1.169921$ | $1.169907$ | $2.2614$ |
| $(3/4, 2)$ | $9/2$ | `2551388341067//250000000000000` | `92806917653//12500000000000` | $0.774432$ | $0.774420$ | $1.7587$ |
| $(3/4, 7/4)$ | $19/4$ | `12671317280779//500000000000000` | `211582037351//12500000000000` | $0.541698$ | $0.541686$ | $1.5003$ |
| $(3/4, 3/2)$ | $11/2$ | `123603765192551//10^15` | `5726307790239//200000000000000` | $0.180199$ | $0.180189$ | $1.2185$ |
| $(1, 3)$ | $27/4$ | `761899//125000000000000` | `25357919//250000000000000` | $2.270259$ | $2.046742$ | $3.0000$ |
| $(1, 5/2)$ | $8$ | `3080807//500000000000000` | `62078879//500000000000000` | $1.890571$ | $1.726938$ | $2.5000$ |
| $(1, 2)$ | $41/4$ | `8788917//10^15` | `105135707//10^15` | $1.490974$ | $1.347854$ | $2.0000$ |
| $(1, 7/4)$ | $31/2$ | `95075851//250000000000000` | `76427//2000000000000` | $0.905666$ | $0.891323$ | $1.5000$ |
| $(1, 13/8)$ | $30$ | `628981441//10^15` | `68623761//10^15` | $0.451007$ | $0.451005$ | $1.2500$ |

## Reproduce

Run from the repository root with Julia 1.12 in the shared core environment:

```sh
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/frustrated_ladder/certify.jl
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/frustrated_ladder/check.jl
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/frustrated_ladder/check.jl --full
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/frustrated_ladder/test/runtests.jl
```

Measured wall times (2-core ARM Linux, `OPENBLAS_NUM_THREADS=1`):
- `certify.jl` (all 16 points): 2 min 45 s (peak RSS 1.25 GB).
- `check.jl` (fast verification): 25.3 s (peak RSS 1.07 GB).
- `check.jl --full` (full 4- and 8-rung spectral replay of all 16 points): 2 min 23 s
  (peak RSS 1.28 GB).
- `test/runtests.jl` (29 assertions): 25.2 s (peak RSS 1.05 GB).

## What is rigorous

- **Lean 4 formalization:** `Leaderboard.Models.FrustratedLadder` proves the exact physical
  bond and on-site identities (`bondMatrix_eq`, `oc_eq`), `Leaderboard.Chains.FrustratedLadder`
  kernel-checks all 16 14-step rational chains via `decide +kernel`, and
  `Leaderboard.Records.FrustratedLadder` proves `Record.Seeded` for every even $L \ge 4$ rungs
  using only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Exact rational arithmetic:** the physical-basis Hamiltonian, the reflected RP factorization,
  all symmetry checks, and the exact rational doubling chain (`rational_gap_chain`).
- **IEEE binary64 + BLAS rounding model (`VerifiedSpectra`):** complete verified eigenvalue
  enclosures (`verified_eigen`) of every block of the 4- and 8-rung rings with explicit a priori
  rounding bounds (round-to-nearest, gradual underflow, $\gamma_n$ dot-product bound valid for
  any summation order and FMA).
- **Interval arithmetic:** partition-function enclosures (`log_partition_enclosure`), seed
  defects, and the 48-step interval doubling bound (`certified_gap_bound`).
- **Diagnostics only (not used in any proof):** `scripts/scan.jl` and the choice of $\beta_0$.

## Layout

Stored results live in [`data/models/frustrated_ladder/`](../../../data/models/frustrated_ladder/);
this directory's `results/` is a relative symlink to that canonical location.

- `IDEAS.md`: route analysis memo written before computing.
- `README.md`: model overview, bounds, and reproduction instructions.
- `certify.jl`: certificate generator (core `certify_point`, complete 4- and 8-rung spectra).
- `check.jl`: standalone checker (fast by default, `--full` replays all 4- and 8-rung spectra).
- `src/FrustratedLadder.jl`: physical-basis `RingModel`, exact reflected RP certificate,
  independent physical Hamiltonian, and hash-pinned `SOURCES` (`src/FrustratedLadder.jl`,
  `certify.jl`, `check.jl`).
- `src/points.jl`: certified $(J_\times, J_\perp)$ list (deliberately outside `SOURCES`).
- `scripts/scan.jl`: exploratory 2D $(J_\times, J_\perp)$ scan (diagnostic only).
- `test/runtests.jl`: unit and regression tests (reflected RP, independent physical spectrum
  match at $L = 2, 4$, real symmetric blocks summing to $4^L$).
- `results/certificate_Jx<n>_<d>_Jp<n>_<d>.json`: 16 core-format certificates.
