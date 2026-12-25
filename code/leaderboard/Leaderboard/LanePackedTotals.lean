/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import Leaderboard.LanePackedRing
import Leaderboard.LanePackedData4
import Leaderboard.LanePackedData5
import Leaderboard.LanePackedData6

/-!
# The integer totals of the rings of 4 to 6 sites in the kernel

`HornerTotals` (`Heisenberg/ThermalTable.lean`) says that the integer Horner recursion of
`thermal72.tex` reproduces the eighteen printed totals `W_{n,g}`, `n = 4, …, 12`, `g ∈ {I, P}`.
It is the hypothesis of the trace table at `b = 49/4` (`traceTable_of_hornerTotals`).

Here the totals with `n ≤ 6` are theorems (`n = 4` is also proved upstream by another
evaluator, `SeedKernel/Heisenberg/ThermalTraces.lean`; `n = 5, 6` are new): every representative
column is run by the
packed recursion of `Leaderboard/LanePacked.lean` (one natural number per column) under
`decide +kernel` (`Leaderboard/LanePackedData<n>.lean`), and `hornerTotal_eq_of_table` adds
the columns up. `HornerTotals` is thereby reduced to the totals with `n ≥ 7`
(`HornerTotalsFromSeven`, `hornerTotals_of_fromSeven`).
-/

namespace Leaderboard.LanePacked

open CertifiedGaps.SpinOneHeisenberg

/-- The total of the untwisted ring of `n` sites from its kernel runs. -/
theorem total_zero {n : ℕ} (hn : 2 ≤ n) (hn' : 3 * n ≤ 32) {pieces : List (ℕ × ℕ × List ℕ)}
    {table : List (ℕ × ℕ × ℕ)} {W : ℕ}
    (hsum : ((ringCfg n false).pos.map Term.c).sum + ((ringCfg n false).neg.map Term.c).sum +
      2 ^ 6 ≤ 2 ^ 72)
    (hrow : (ringCfg n false).rowCheck = true)
    (hcols : ColsOk (ringCfg n false) (2 * n) (poissonCoeffs 98 280 192 55) table)
    (hreps : RepsOk n pieces) (hchk : repCheck n pieces table = true)
    (hW : (table.map fun e ↦ e.2.1 * e.2.2).sum = W) : hornerTotal n 0 = W := by
  rw [← hW]
  refine hornerTotal_eq_of_table hn (ringCfg_sem_zero hn') (ringCfg_ok hn false hsum hrow) ?_
    hcols hreps hchk
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by norm_num) n

/-- The total of the twisted ring of `n` sites from its kernel runs. -/
theorem total_one {n : ℕ} (hn : 2 ≤ n) (hn' : 3 * n ≤ 32) {pieces : List (ℕ × ℕ × List ℕ)}
    {table : List (ℕ × ℕ × ℕ)} {W : ℕ}
    (hsum : ((ringCfg n true).pos.map Term.c).sum + ((ringCfg n true).neg.map Term.c).sum +
      2 ^ 6 ≤ 2 ^ 72)
    (hrow : (ringCfg n true).rowCheck = true)
    (hcols : ColsOk (ringCfg n true) (2 * n) (poissonCoeffs 98 280 192 55) table)
    (hreps : RepsOk n pieces) (hchk : repCheck n pieces table = true)
    (hW : (table.map fun e ↦ e.2.1 * e.2.2).sum = W) : hornerTotal n 1 = W := by
  rw [← hW]
  refine hornerTotal_eq_of_table hn (ringCfg_sem_one hn') (ringCfg_ok hn true hsum hrow) ?_
    hcols hreps hchk
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by norm_num) n

/-- **The totals of the ring of `4` sites.** -/
theorem hornerTotal_four (g : Fin 2) : hornerTotal 4 g = paperTotal 4 g := by
  fin_cases g
  · exact total_zero (by norm_num) (by norm_num) Ring4.sumCheckI Ring4.rowCheckI Ring4.colsOkI
      Ring4.repsOk Ring4.repCheckI Ring4.totalI
  · exact total_one (by norm_num) (by norm_num) Ring4.sumCheckP Ring4.rowCheckP Ring4.colsOkP
      Ring4.repsOk Ring4.repCheckP Ring4.totalP

/-- **The totals of the ring of `5` sites.** -/
theorem hornerTotal_five (g : Fin 2) : hornerTotal 5 g = paperTotal 5 g := by
  fin_cases g
  · exact total_zero (by norm_num) (by norm_num) Ring5.sumCheckI Ring5.rowCheckI Ring5.colsOkI
      Ring5.repsOk Ring5.repCheckI Ring5.totalI
  · exact total_one (by norm_num) (by norm_num) Ring5.sumCheckP Ring5.rowCheckP Ring5.colsOkP
      Ring5.repsOk Ring5.repCheckP Ring5.totalP

/-- **The totals of the ring of `6` sites.** -/
theorem hornerTotal_six (g : Fin 2) : hornerTotal 6 g = paperTotal 6 g := by
  fin_cases g
  · exact total_zero (by norm_num) (by norm_num) Ring6.sumCheckI Ring6.rowCheckI Ring6.colsOkI
      Ring6.repsOk Ring6.repCheckI Ring6.totalI
  · exact total_one (by norm_num) (by norm_num) Ring6.sumCheckP Ring6.rowCheckP Ring6.colsOkP
      Ring6.repsOk Ring6.repCheckP Ring6.totalP

/-- **The remaining hypothesis**: the twelve printed totals with `n = 7, …, 12`. -/
def HornerTotalsFromSeven : Prop :=
  ∀ n ∈ [7, 8, 9, 10, 11, 12], ∀ g : Fin 2, hornerTotal n g = paperTotal n g

/-- The six kernel-checked totals and the twelve remaining ones give all eighteen. -/
theorem hornerTotals_of_fromSeven (h : HornerTotalsFromSeven) : HornerTotals := by
  intro n hn g
  simp only [tableLengths, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | hn
  · exact hornerTotal_four g
  · exact hornerTotal_five g
  · exact hornerTotal_six g
  · exact h n (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) g

end Leaderboard.LanePacked
