# Frustrated spin-1/2 Heisenberg ladder: route analysis

## Model and reflection positivity

The frustrated two-leg spin-1/2 Heisenberg ladder with diagonal couplings $J_\times$ on a
periodic ring of $L$ two-spin rungs ($d = 4$, $N = 2L$ spins, leg coupling $J_\parallel = 1$,
rung coupling $J_\perp > 0$, diagonal coupling $0 < J_\times \le 1$) is

```math
H_L = \sum_{j=1}^L \Bigl[
        \bigl(\mathbf{S}_{1,j} \cdot \mathbf{S}_{1,j+1}
              + \mathbf{S}_{2,j} \cdot \mathbf{S}_{2,j+1}\bigr)
        + J_\times \bigl(\mathbf{S}_{1,j} \cdot \mathbf{S}_{2,j+1}
                         + \mathbf{S}_{2,j} \cdot \mathbf{S}_{1,j+1}\bigr)
        + J_\perp\,\mathbf{S}_{1,j} \cdot \mathbf{S}_{2,j}
      \Bigr].
```

- Unlike the unfrustrated ladder ($J_\times = 0$), which stays in the rung-singlet phase for
  all $J_\perp > 0$, diagonal frustration $J_\times > 0$ drives a quantum phase transition
  from the rung-singlet phase ($J_\perp > J_{\perp,c}(J_\times)$) to the Haldane phase
  ($J_\perp < J_{\perp,c}(J_\times)$).
- Along the composite-spin line $J_\times = 1$, every rung's total spin
  $\mathbf{T}_j = \mathbf{S}_{1,j} + \mathbf{S}_{2,j}$ commutes with $H_L$. The product of
  rung singlets is the exact ground state (zero correlation length) for
  $J_\perp > J_{\perp,c}(1) \approx 1.401484$ (the spin-1 Haldane ground-state energy per
  bond), where a first-order transition to the spin-1 Haldane phase occurs.

**Exact physical-basis reflected reflection positivity.** Let
$`F = (2i S^y) \otimes (2i S^y) = -\sigma^y \otimes \sigma^y`$ on a two-spin rung. Because
$(2i S^y)^\top = -(2i S^y)$ and $(2i S^y)^2 = -I$, its tensor square $F$ is a **real symmetric
involution** ($F^\top = F$, $F^2 = I$) that commutes with the rung term
$o = J_\perp\,\mathbf{S}_1 \cdot \mathbf{S}_2$ and acts on each leg's spin operators
$P_a \in \{S_a^x, i S_a^y, S_a^z\}$ by $F S_a^x F = -S_a^x$, $F (i S_a^y) F = +i S_a^y$,
$F S_a^z F = -S_a^z$. Hence $-\mathbf{S}_a \cdot \mathbf{S}_b = \sum_P P_a \otimes F P_b F$,
and for every rational $|J_\times| \le 1$ the inter-rung bond satisfies in the **unrotated
physical $S^z$ basis** (no frame change required):

```math
-h = \frac{1 + J_\times}{2} \sum_{P \in \{S^x, iS^y, S^z\}} (P_1 + P_2) \otimes F(P_1 + P_2)F
     + \frac{1 - J_\times}{2} \sum_{P \in \{S^x, iS^y, S^z\}} (P_1 - P_2) \otimes F(P_1 - P_2)F.
```

Both weights are non-negative rationals (the second drops out at $J_\times = 1$), and $o$ is
real symmetric. In this physical basis, the ring conserves uniform $S^z$
(`charge = [2, 0, 0, -2]`), spin flip (`flip = X ⊗ X`), leg exchange (`symmetries = [SWAP]`),
and trivial lattice reflection (`reflection = I`), making every symmetry block real symmetric.

## Candidate routes

1. **Exact rung-singlet / cluster expansion.** At $J_\times = 1$ the ground state is exact,
   but excited states form interacting spin-1 segments of arbitrary length (non-integrable
   Haldane clusters); for $0 < J_\times < 1$ the ground state itself is entangled and
   non-integrable.
2. **Complete verified spectra at $n_0 = 4$ rungs ($L = 4, 8$; chosen route).** With full
   $U(1)$ $S^z$, spin flip, leg exchange, and lattice reflection:
   - $L = 4$ rungs (8 spins): $4^4 = 256$ states, 31 real blocks, max dim $10$ ($< 0.01$ s).
   - $L = 8$ rungs (16 spins): $4^8 = 65{,}536$ states, 91 real blocks, max dim $715$
     ($\sim 5\text{–}8$ s per point, $< 1.1$ GB peak RAM).
   - Frustration suppresses correlation length relative to $J_\times = 0$, so complete $n_0 = 4$
     spectra already certify down to $J_\perp = 5/2$ at $J_\times = 1/4$, $J_\perp = 7/4$ at
     $J_\times = 1/2$, $J_\perp = 3/2$ at $J_\times = 3/4$, and $J_\perp = 13/8$ at
     $J_\times = 1$ (only $0.22$ above the first-order transition $J_{\perp,c}(1) \approx 1.4015$;
     at $J_\perp = 3/2, J_\times = 1$ the 4-rung ring already crosses into the Haldane sector).
   - Because $L_0 = n_0 = 4$ (every even $L \ge 4$ rungs, where every undirected bond occurs
     once) with no frame change, every point admits a direct Lean 4 `RPRing.seeded` theorem in
     `Leaderboard.Records.FrustratedLadder` using `refl = J ⊗ₖ J`.
3. **Coupled $n_0 = 6$ Ritz seeds ($L = 6, 12$).** Would push $J_\times = 1/4, 1/2$ slightly
   lower in $J_\perp$ at the cost of $\sim 5$ min/point and losing the $L_0 = n_0$ Lean match.
   Complete $n_0 = 4$ spectra already certify 16 points cleanly across all four $J_\times$ slices
   with companion Lean 4 proofs.

## Chosen route

Complete verified $n_0 = 4$ ($L = 4, 8$) spectra (Route 2) in the physical $S^z$ basis across
a 16-point 2D $(J_\times, J_\perp)$ grid ($J_\times \in \{1/4, 1/2, 3/4, 1\}$), paired with
Lean 4 formalization in `Leaderboard.Models.FrustratedLadder`,
`Leaderboard.Chains.FrustratedLadder`, and `Leaderboard.Records.FrustratedLadder`.

## Outcome

Succeeded at all 16 grid points ($J_\times \in \{1/4, 1/2, 3/4, 1\}$) using complete verified
spectra of the 4- and 8-rung rings ($n_0 = 4$, 91 real blocks, max dim $715$) in the unrotated
physical $S^z$ basis with reflected RP $F = (2i S^y) \otimes (2i S^y)$, proving a unique ground
state and uniform gap for every even $L \ge 4$ rungs ($N \ge 8$ spins, $4 \mid N$):

- $J_\times = 1/4$: $J_\perp = 3$ ($\ge 0.764833$), $5/2$ ($\ge 0.430957$).
- $J_\times = 1/2$: $J_\perp = 3$ ($\ge 1.110072$), $5/2$ ($\ge 0.766362$), $2$ ($\ge 0.394574$),
  $7/4$ ($\ge 0.172028$).
- $J_\times = 3/4$: $J_\perp = 3$ ($\ge 1.545482$), $5/2$ ($\ge 1.169921$), $2$ ($\ge 0.774432$),
  $7/4$ ($\ge 0.541698$), $3/2$ ($\ge 0.180199$).
- $J_\times = 1$ (composite-spin line): $J_\perp = 3$ ($\ge 2.270259$), $5/2$ ($\ge 1.890571$),
  $2$ ($\ge 1.490974$), $7/4$ ($\ge 0.905666$), $13/8$ ($\ge 0.451007$).

All 16 points generated in 2 min 45 s (peak RSS 1.25 GB) and passed `check.jl` (25.3 s),
`check.jl --full` (2 min 23 s), `test/runtests.jl` (29/29, 25.2 s), plus full Lean 4
formalization (`Leaderboard.Models.FrustratedLadder`, `Leaderboard.Chains.FrustratedLadder`,
`Leaderboard.Records.FrustratedLadder`), `leaderboard_audit`, `leanchecker`, and
`check_records.jl`.
