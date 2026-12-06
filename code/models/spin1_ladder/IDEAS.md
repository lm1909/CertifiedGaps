# Two-leg spin-1 Heisenberg ladder: route analysis

## Model and reflection positivity

The two-leg spin-1 antiferromagnetic Heisenberg ladder on a periodic ring of $L$ two-spin rungs
($c = 2$ spin-1 sites per cell, $d = 9$, $N = 2L$ spins, leg coupling $J_\parallel = 1$, rung
coupling $J_\perp > 0$) is

```math
H_L = \sum_{j=1}^L \bigl(\mathbf{S}_{1,j} \cdot \mathbf{S}_{1,j+1}
      + \mathbf{S}_{2,j} \cdot \mathbf{S}_{2,j+1}\bigr)
      + J_\perp \sum_{j=1}^L \mathbf{S}_{1,j} \cdot \mathbf{S}_{2,j},
\qquad \mathbf{S}_{a,j}^2 = 2I.
```

- Unlike the spin-1 chain, two antiferromagnetically coupled Haldane chains are topologically
  trivial in the $\mathbb{Z}_2$ SPT classification ($1 + 1 \equiv 0 \pmod 2$): the ground state
  is unique and gapped for all $J_\perp \ge 0$, interpolating smoothly from two decoupled
  Haldane chains at $J_\perp = 0$ to the rung-singlet phase at large $J_\perp$ without a phase
  transition (Sénéchal 1995; Todo, Matsumoto, Yasuda, and Takayama 2001).
- Because the spin-1 exchange matrix elements are roughly $4\times$ larger than spin-1/2
  ($\mathbf{S}^2 = 2$ vs $3/4$), $J_\perp \sim 9\text{–}16$ on the spin-1 ladder is the
  physical analogue of $J_\perp \sim 2.2\text{–}4$ on the spin-1/2 ladder.

**Reflection positivity in the Cartesian and $S^z$ bases.**
- In the **Cartesian basis** ($G_\alpha = i S^\alpha = \varepsilon_\alpha$ real antisymmetric),
  $-\mathbf{S}_a \cdot \mathbf{S}_{a'} = \sum_\alpha G_{a,\alpha} \otimes G_{a,\alpha}$ with
  trivial cell reflection ($F = I$) and real symmetric rung term
  $o = -J_\perp \sum_\alpha G_{1,\alpha} G_{2,\alpha}$. This is the frame used in the Lean 4
  model `Leaderboard.Models.SpinOneLadder`.
- In the **$S^z$ basis** (used in Julia for exact $U(1)$ $S^z$ conservation), using the
  integer spin-1 operators $x = \sqrt{2}\,S^x$, $a = \sqrt{2}\,i S^y$, and $S^z$ from
  `CertifiedGaps.Spins.integer_spin_one`, the real symmetric involution
  $R_1 = \mathrm{antidiag}(1, -1, 1)$ satisfies $R_1 S^z R_1 = -S^z$, $R_1 x R_1 = -x$,
  $R_1 a R_1 = a$. With $R = R_1 \otimes R_1$ ($R^\top = R$, $R^2 = I$, $R o R = o$), the bond
  has the exact rational reflected RP factorization

```math
-h = \sum_{a=1}^2 \Bigl(S_a^z \otimes R S_a^z R
     + \tfrac{1}{2}\, x_a \otimes R x_a R
     + \tfrac{1}{2}\, a_a \otimes R a_a R\Bigr),
```

and the unitary $U = W N^{-1/2}$ ($W$ with Gaussian-integer entries, $N = \mathrm{diag}(2, 1, 2)$,
as in `code/models/spin1_largeD`) maps the Cartesian basis to the $S^z$ basis (checked exactly
over $\mathbb{Z}[i]$ in `verify_cartesian_frame()`). In the $S^z$ basis, uniform $U(1)$ $S^z$
charge (`charge = [2, 1, 0, 1, 0, -1, 0, -1, -2]`), global spin flip, leg exchange, and trivial
lattice reflection make every symmetry block real symmetric.

## Candidate routes

1. **Complete verified spectra at $n_0 = 2$ rungs ($L = 2, 4$).** $L = 2$ ($9^2 = 81$) and
   $L = 4$ ($9^4 = 6{,}561$, max block dim $127$) run in $< 0.2$ s, but on $L = 2$ every leg
   bond is doubled ($2 h$), producing an $O(1/J_\perp)$ ground-energy mismatch
   $\delta(2) = E_0(4) - 2 E_0(2) > 0$ that prevents certification even at $J_\perp = 16$.
2. **Complete verified spectra at $n_0 = 4$ rungs ($L = 4, 8$).** $L = 8$ rungs has
   $9^8 = 43{,}046{,}721$ states (max $S^z = 0$ block dim $163{,}129$), far too large for dense
   diagonalization.
3. **Coupled half-length Ritz seeds at $n_0 = 4$ rungs ($L = 4$ complete + selective $L = 8$
   Ritz in $S^z = 0$; chosen route).** Because omitting blocks or levels in `RitzBounds` only
   lowers $Z_8^-(\beta)$ (preserving full rigor), we restrict $L = 8$ to the $S^z = 0$ charge
   sector (`charges = [0]`, max dim $163{,}129$, peak RSS $< 2.8$ GB) and bound only the 6 key
   symmetry blocks:
   - the ground-state block (`momentum = 0`, `flip_parity = +1`, `parities = [+1]`, 4 levels),
   - the five 1-magnon $S^z = 0$ triplet blocks (`momentum = 0..4`, `flip_parity = -1`,
     `parities = [-1]`, 2 levels each).
   At $J_\perp = 9$, bounding all 20 blocks of $S^z = 0$ gives `0.618412` while the 6 key
   blocks give `0.618342` (identical to $7 \times 10^{-5}$) in half the time ($\sim 2.5\text{–}3$
   min/point). Because $L_0 = n_0 = 4$ rungs (every even $L \ge 4$ rungs, where every undirected
   bond occurs once), every point also admits a direct Lean 4 `RPRing.seeded` formalization in
   `Leaderboard.Records.SpinOneLadder`.

## Chosen route

Coupled $n_0 = 4$ selective Ritz seeds (Route 3) at five rung couplings
$J_\perp \in \{16, 14, 12, 10, 9\}$ (coupled $n_0 = 4$ fails at $J_\perp = 17/2$ and $8$),
covering every even $L \ge 4$ rungs ($N \ge 8$ spins, $4 \mid N$), paired with a complete Lean 4
formalization in `Leaderboard.Models.SpinOneLadder`, `Leaderboard.Chains.SpinOneLadder`, and
`Leaderboard.Records.SpinOneLadder`.

## Outcome

Succeeded at all five planned rung couplings ($J_\perp \in \{16, 14, 12, 10, 9\}$) using
coupled $n_0 = 4$ selective Ritz seeds ($L = 4$ complete verified spectrum + 6 key $S^z = 0$
blocks of the 8-rung ring, max dim $163{,}129$, $10^{-8}$ defect pad), proving a unique ground
state and uniform gap for every even $L \ge 4$ rungs ($N \ge 8$ spins, $4 \mid N$):

- $J_\perp = 16$: $\Delta_L \ge 5.062407$ (Lean $> 5.062308$), seed $(4, 9/16)$
- $J_\perp = 14$: $\Delta_L \ge 3.815730$ (Lean $> 3.815640$), seed $(4, 5/8)$
- $J_\perp = 12$: $\Delta_L \ge 2.581652$ (Lean $> 2.581570$), seed $(4, 11/16)$
- $J_\perp = 10$: $\Delta_L \ge 1.323101$ (Lean $> 1.323032$), seed $(4, 13/16)$
- $J_\perp = 9$: $\Delta_L \ge 0.618341$ (Lean $> 0.618281$), seed $(4, 15/16)$

At $J_\perp = 17/2$ and $8$, coupled $n_0 = 4$ is inadmissible. All 5 points generated in
21 min 03 s (peak RSS 2.85 GB) and passed `check.jl` (2 min 26 s), `check.jl --full`
(20 min 08 s, peak RSS 2.82 GB), `test/runtests.jl` (27/27, 1 min 32 s), plus full Lean 4
formalization (`Leaderboard.Models.SpinOneLadder`, `Leaderboard.Chains.SpinOneLadder`,
`Leaderboard.Records.SpinOneLadder`), `leaderboard_audit`, `leanchecker`, and
`check_records.jl`.
