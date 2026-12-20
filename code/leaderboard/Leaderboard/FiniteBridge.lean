/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import Leaderboard.Record
import CertifiedGaps.Seed.FractionalCappedMass

/-!
# Direct trace-and-trial finite-length bridge

For a finite-dimensional Hermitian spectrum `e : κ → ℝ`, a shifted Gibbs trace upper bound
`∑ i, exp (-β (e i + s)) ≤ Z_hi` and a variational ground-energy upper bound `∃ i, e i ≤ E_trial`
immediately imply a unique ground state and spectral gap `Δ > c` whenever
`exp (β (E_trial + s)) * Z_hi < 1 + exp (-β c)` (`gapGT_of_shifted_trace_and_trial`).

Combined with fractional capped-mass lifting (`CertifiedGaps.sum_rpow_le_capped` and
`CertifiedGaps.sum_rpow_le_of_sum_le`, packaged as `sector_rpow_bound`) and an asymptotic
spacetime-bootstrap uniform gap for `L ≥ n₀`, this bridges every intermediate even length
`L₀ ≤ L < n₀` (`uniformGap_of_finite_bridge`).
-/

open Finset Real CertifiedGaps

namespace Leaderboard.FiniteBridge

/-- **Direct trace-and-trial spectral gap bound.**
If `e` has some level at most `E_trial`, its shifted Gibbs trace at `β > 0` is at most `Z_hi`,
and `exp (β * (E_trial + shift)) * Z_hi < 1 + exp (-(β * c))`, then `GapGT e c`. -/
theorem gapGT_of_shifted_trace_and_trial {κ : Type*} [Fintype κ] [Nonempty κ]
    (e : κ → ℝ) {β shift E_trial Z_hi c : ℝ} (hβ : 0 < β)
    (htrial : ∃ i, e i ≤ E_trial)
    (htrace : ∑ i, exp (-(β * (e i + shift))) ≤ Z_hi)
    (hgap : exp (β * (E_trial + shift)) * Z_hi < 1 + exp (-(β * c))) :
    GapGT e c := by
  classical
  obtain ⟨m₀, -, hm₀_min⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
  obtain ⟨i₁, hi₁⟩ := htrial
  have hm₀_le : e m₀ ≤ E_trial := (hm₀_min i₁ (Finset.mem_univ i₁)).trans hi₁
  refine ⟨m₀, fun m hm ↦ ?_⟩
  have hpair_le : exp (-(β * (e m₀ + shift))) + exp (-(β * (e m + shift))) ≤ Z_hi := by
    have hsub : ({m₀, m} : Finset κ) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i ↦ exp (-(β * (e i + shift))))
      hsub (fun _ _ _ ↦ (exp_pos _).le)
    rw [Finset.sum_pair (Ne.symm hm)] at hsum
    exact hsum.trans htrace
  have hfac : 0 < exp (β * (e m₀ + shift)) := exp_pos _
  have hmul : 1 + exp (-(β * (e m - e m₀))) ≤ exp (β * (e m₀ + shift)) * Z_hi := by
    have hlhs : exp (β * (e m₀ + shift)) *
        (exp (-(β * (e m₀ + shift))) + exp (-(β * (e m + shift)))) =
        1 + exp (-(β * (e m - e m₀))) := by
      rw [mul_add, ← exp_add, ← exp_add]
      congr 1
      · rw [add_neg_cancel, exp_zero]
      · congr 1; ring
    rw [← hlhs]
    exact mul_le_mul_of_nonneg_left hpair_le hfac.le
  have hZ0 : 0 ≤ Z_hi :=
    (Finset.sum_nonneg fun _ _ ↦ (exp_pos _).le).trans htrace
  have hexp_le : exp (β * (e m₀ + shift)) ≤ exp (β * (E_trial + shift)) :=
    exp_le_exp.2 (by nlinarith)
  have hbound : 1 + exp (-(β * (e m - e m₀))) < 1 + exp (-(β * c)) :=
    lt_of_le_of_lt (hmul.trans (mul_le_mul_of_nonneg_right hexp_le hZ0)) hgap
  have hexp_lt : exp (-(β * (e m - e m₀))) < exp (-(β * c)) := by linarith
  have harg : -(β * (e m - e m₀)) < -(β * c) := exp_lt_exp.1 hexp_lt
  nlinarith

/-- **Fractional capped-mass sector bound** for any nonnegative sector transfer eigenvalues
`a_i ∈ [0, h]` with total mass `∑ a_i ≤ m ≤ 2h` and real exponent `p ≥ 1`:
`∑ a_i ^ p ≤ if m ≤ h then m ^ p else h ^ p + (m - h) ^ p`. -/
theorem sector_rpow_bound {κ : Type*} (s : Finset κ) (t : κ → ℝ) {h m p : ℝ}
    (ht0 : ∀ i ∈ s, 0 ≤ t i) (hth : ∀ i ∈ s, t i ≤ h) (hsum : ∑ i ∈ s, t i ≤ m)
    (hm2 : m ≤ 2 * h) (hp : 1 ≤ p) :
    ∑ i ∈ s, t i ^ p ≤ if m ≤ h then m ^ p else h ^ p + (m - h) ^ p := by
  split_ifs with hmh
  · exact sum_rpow_le_of_sum_le s t ht0 hsum hp
  · exact sum_rpow_le_capped s t ht0 hth hsum (le_of_not_ge hmh) hm2 hp

/-- **Uniform gap via a finite-length bridge.**
Combines a uniform gap for every even `L ≥ n₀` with explicit gaps on every even `L` in
`[L₀, n₀)` to obtain a uniform gap for every even `L ≥ L₀`. -/
theorem uniformGap_of_finite_bridge {d : Type*} {spectrum : (L : ℕ) → (Fin L → d) → ℝ}
    {L₀ n₀ : ℕ} {r β : ℚ}
    (hinf : UniformGap spectrum n₀ r β)
    (hfin : ∀ L, L₀ ≤ L → Even L → L < n₀ → GapGT (spectrum L) (log r / β)) :
    UniformGap spectrum L₀ r β := by
  intro L hL hLe
  by_cases hLn : n₀ ≤ L
  · exact hinf L hLn hLe
  · exact hfin L hL hLe (Nat.lt_of_not_ge hLn)

end Leaderboard.FiniteBridge
