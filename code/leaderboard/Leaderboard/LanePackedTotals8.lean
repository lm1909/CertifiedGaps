/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import Leaderboard.LanePackedTotals
import Leaderboard.LanePackedData7
import Leaderboard.LanePackedData8

/-!
# The integer totals of the rings of 7 and 8 sites in the kernel

Opt-in (`lake build Leaderboard.LanePackedTotals8`): the kernel runs of the `106` and `266`
representative columns per twist took `8` minutes for `n = 7` (peak `1.1` GB) and `39` minutes
for `n = 8` (peak `2.5` GB) on one shared ARM core, so this module is not imported by
`Leaderboard.lean`.

With `Leaderboard/LanePackedTotals.lean`, the hypothesis `HornerTotals` of the trace table at
`b = 49/4` is reduced to the eight totals with `n = 9, …, 12` (`HornerTotalsLong`,
`hornerTotals_of_long`, `traceTable_of_long`).
-/

namespace Leaderboard.LanePacked

open CertifiedGaps.SpinOneHeisenberg

/-- **The totals of the ring of `7` sites.** -/
theorem hornerTotal_seven (g : Fin 2) : hornerTotal 7 g = paperTotal 7 g := by
  fin_cases g
  · exact total_zero (by norm_num) (by norm_num) Ring7.sumCheckI Ring7.rowCheckI Ring7.colsOkI
      Ring7.repsOk Ring7.repCheckI Ring7.totalI
  · exact total_one (by norm_num) (by norm_num) Ring7.sumCheckP Ring7.rowCheckP Ring7.colsOkP
      Ring7.repsOk Ring7.repCheckP Ring7.totalP

/-- **The totals of the ring of `8` sites.** -/
theorem hornerTotal_eight (g : Fin 2) : hornerTotal 8 g = paperTotal 8 g := by
  fin_cases g
  · exact total_zero (by norm_num) (by norm_num) Ring8.sumCheckI Ring8.rowCheckI Ring8.colsOkI
      Ring8.repsOk Ring8.repCheckI Ring8.totalI
  · exact total_one (by norm_num) (by norm_num) Ring8.sumCheckP Ring8.rowCheckP Ring8.colsOkP
      Ring8.repsOk Ring8.repCheckP Ring8.totalP

/-- **The remaining hypothesis**: the eight printed totals with `n = 9, …, 12`. -/
def HornerTotalsLong : Prop :=
  ∀ n ∈ [9, 10, 11, 12], ∀ g : Fin 2, hornerTotal n g = paperTotal n g

/-- The ten kernel-checked totals and the eight remaining ones give all eighteen. -/
theorem hornerTotals_of_long (h : HornerTotalsLong) : HornerTotals := by
  refine hornerTotals_of_fromSeven fun n hn g ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | hn
  · exact hornerTotal_seven g
  · exact hornerTotal_eight g
  · exact h n (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) g

/-- **The trace table at `b = 49/4` from the totals of the rings of 9 to 12 sites.** -/
theorem traceTable_of_long (h : HornerTotalsLong) : TraceTable :=
  traceTable_of_hornerTotals (hornerTotals_of_long h)

end Leaderboard.LanePacked
