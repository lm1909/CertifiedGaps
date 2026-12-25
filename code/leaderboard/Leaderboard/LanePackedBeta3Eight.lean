/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import Leaderboard.LanePackedBeta3
import Leaderboard.LanePackedB3Data8

/-!
# The traces of the spin-1 ring of 8 sites at `β' = 3`, without hypotheses

Opt-in (`lake build Leaderboard.LanePackedBeta3Eight`, not imported by `Leaderboard.lean`): the
kernel runs of the `266` representative columns per twist are in
`Leaderboard/LanePackedB3Data8.lean`, which took `29` minutes to build (peak `1.8` GB) on one
shared ARM core.

`shiftedZ3_eight`: the shifted traces `e^{-3κ·8} Z_8(3)` and `e^{-3κ·8} Z_8(3, P)`,
`κ = 700741/500000`, lie within `10⁻⁵` of `2.274592` and `1.384375`. With
`Leaderboard/LanePackedBeta3.lean` (rings of `4` and `6` sites) this covers the untwisted
ring and the twist `P` at the three lengths `4, 6, 8`; the twist `C` is not treated.
-/

namespace Leaderboard.LanePacked

open CertifiedGaps CertifiedGaps.Trace CertifiedGaps.SpinOneHeisenberg

/-- The integer totals of the ring of `8` sites at `β' = 3`. -/
def totalEight3 : Fin 2 → ℕ
  | 0 => 277551276464125002049442311186650
  | 1 => 168924793064231191792417208465862

/-- The centers of the shifted traces of the ring of `8` sites at `β' = 3`. -/
def centerEight3 : Fin 2 → ℚ
  | 0 => 2274592 / 10 ^ 6
  | 1 => 1384375 / 10 ^ 6

/-- **The totals of the ring of `8` sites at `β' = 3`.** -/
theorem total3_eight (g : Fin 2) : total3 8 g = totalEight3 g := by
  fin_cases g
  · exact total3_zero (by norm_num) (by norm_num) Ring8.sumCheckI3 Ring8.rowCheckI3
      Ring8.colsOkI3 Ring8.repsOk Ring8.repCheckI3 Ring8.totalI3
  · exact total3_one (by norm_num) (by norm_num) Ring8.sumCheckP3 Ring8.rowCheckP3
      Ring8.colsOkP3 Ring8.repsOk Ring8.repCheckP3 Ring8.totalP3

/-- The rational check: both endpoints lie within `10⁻⁵` of the centers. -/
theorem checks3_eight : ∀ g : Fin 2,
    centerEight3 g - 1 / 10 ^ 5 ≤ lower3 8 (totalEight3 g) ∧
      upper3 8 (totalEight3 g) ≤ centerEight3 g + 1 / 10 ^ 5 := by
  decide +kernel

/-- **The shifted traces of the ring of `8` sites at `β' = 3`**, both twists. No hypothesis. -/
theorem shiftedTrace3_eight (g : Fin 2) :
    |shiftedTrace 3 kappa 8 (gibbsTrace (hamZ 8 g) 3) - (centerEight3 g : ℝ)| ≤ 1 / 10 ^ 5 := by
  obtain ⟨hl, hu⟩ := shiftedTrace3_mem (by norm_num) (by norm_num) g (total3_eight g)
  obtain ⟨cl, cu⟩ := checks3_eight g
  have cl' := (Rat.cast_le (K := ℝ)).2 cl
  have cu' := (Rat.cast_le (K := ℝ)).2 cu
  push_cast at cl' cu'
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- **The same for the partition functions** of the periodic and of the `P`-twisted ring. -/
theorem shiftedZ3_eight :
    |shiftedTrace 3 kappa 8 (partitionFunction 8 3) - (centerEight3 0 : ℝ)| ≤ 1 / 10 ^ 5 ∧
      |shiftedTrace 3 kappa 8 (twistedPartitionFunction 8 3) - (centerEight3 1 : ℝ)| ≤
        1 / 10 ^ 5 := by
  have h0 := shiftedTrace3_eight 0
  have h1 := shiftedTrace3_eight 1
  rw [gibbsTrace_hamZ_zero (by norm_num)] at h0
  rw [gibbsTrace_hamZ_one (by norm_num)] at h1
  exact ⟨h0, h1⟩

end Leaderboard.LanePacked
