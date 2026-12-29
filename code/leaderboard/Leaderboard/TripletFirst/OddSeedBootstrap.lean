/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Leaderboard.OddSeed.Record
import Leaderboard.TripletFirst.MultiplicityBootstrap

/-!
# Multiplicity-`m` Doubling Bootstrap at Odd Seed Lengths

All-lengths variant of `Leaderboard.TripletFirst.MultiplicityBootstrap` for reflection-positive
rings whose transfer operator is positive semidefinite (`HasSpatialMomentBoundsAll`), allowing an
odd seed length `n₀` (such as `n₀ = 3` cells for `SpinOneDimerized.delta_7_10`).
-/

open Real CertifiedGaps

namespace Leaderboard.TripletFirst

/-- All-lengths multiplicity-`m` doubling step (no evenness hypothesis on `n`). -/
theorem doubling_step_mult_all {ι : ℕ → Type*} [∀ L, Fintype (ι L)]
    [∀ L, Nonempty (ι L)] (E : (L : ℕ) → ι L → ℝ) {n₀ : ℕ}
    (hZ : HasSpatialMomentBoundsAll E n₀) {n m : ℕ} (hn : n₀ ≤ n) (hm : 1 ≤ m)
    (hmult : FirstExcitedMult (E (4 * n)) m) {β s t s' t' u : ℝ} (hβ : 0 < β)
    (hs1 : s ≤ 1) (ht1 : t ≤ 1) (hs'1 : s' ≤ 1)
    (hz₁ : couplingDefect s t < 1) (hs_sq : squaringDefect (couplingDefect s t) ≤ s')
    (hz₂0 : 0 ≤ couplingDefect t s')
    (hz₂_lt : couplingDefect t s' < (m : ℝ) / ((m : ℝ) + 1))
    (hu0 : 0 ≤ u) (hu_le : u ≤ (m : ℝ) / ((m : ℝ) + 1))
    (hu_quad : couplingDefect t s' ≤ 2 * u - (1 + 1 / (m : ℝ)) * u ^ 2)
    (hrn_le : u ^ 2 / ((m : ℝ) * (1 - couplingDefect t s')) ≤ 1)
    (ht_sq : 2 * (u ^ 2 / ((m : ℝ) * (1 - couplingDefect t s'))) -
      (u ^ 2 / ((m : ℝ) * (1 - couplingDefect t s'))) ^ 2 ≤ t')
    (hs : 1 - s ≤ spatialPurity E n β) (ht : 1 - t ≤ thermalPurity E (2 * n) β) :
    1 - s' ≤ spatialPurity E (2 * n) (2 * β) ∧ 1 - t' ≤ thermalPurity E (4 * n) (2 * β) := by
  have h1s : 0 ≤ 1 - s := by linarith
  have h1t : 0 ≤ 1 - t := by linarith
  have h1s' : 0 ≤ 1 - s' := by linarith
  have hsp2β : 1 - couplingDefect s t ≤ spatialPurity E n (2 * β) := by
    have hτn := thermalPurity_le_one E n β
    have hτn0 := thermalPurity_pos E n β
    rw [couplingDefect, sub_sub_cancel, spatialPurity_two_mul, le_div_iff₀ (by positivity)]
    have hsq : (1 - s) ^ 2 ≤ spatialPurity E n β ^ 2 := pow_le_pow_left₀ h1s hs 2
    have hτsq : thermalPurity E n β ^ 2 ≤ 1 := pow_le_one₀ hτn0.le hτn
    have hprod := mul_le_mul ht hsq (by positivity) (thermalPurity_pos E (2 * n) β).le
    have : 0 ≤ (1 - t) * (1 - s) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hτsq this]
  have hsp' : 1 - s' ≤ spatialPurity E (2 * n) (2 * β) := by
    have hsn1 := spatialPurity_le_one_all E hZ hn (by positivity : (0 : ℝ) < 2 * β)
    have hsq := one_sub_spatialPurity_two_mul_le_all E hZ hn (by positivity : (0 : ℝ) < 2 * β)
    have hmono := squaringDefect_le_of_le hsn1 hsp2β hz₁
    linarith
  have hth4β : 1 - couplingDefect t s' ≤ thermalPurity E (4 * n) β := by
    have hs2n := spatialPurity_le_one_all E hZ (by omega : n₀ ≤ 2 * n) hβ
    have hs2n0 := spatialPurity_pos E (2 * n) β
    rw [couplingDefect, sub_sub_cancel, thermalPurity_four_mul, le_div_iff₀ (by positivity)]
    have hsq : (1 - t) ^ 2 ≤ thermalPurity E (2 * n) β ^ 2 := pow_le_pow_left₀ h1t ht 2
    have hssq : spatialPurity E (2 * n) β ^ 2 ≤ 1 := pow_le_one₀ hs2n0.le hs2n
    have hprod := mul_le_mul hsp' hsq (by positivity) (spatialPurity_pos E (2 * n) (2 * β)).le
    have : 0 ≤ (1 - s') * (1 - t) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hssq this]
  have hth' : 1 - t' ≤ thermalPurity E (4 * n) (2 * β) := by
    have hsq := thermalPurity_two_mul_ge_of_mult (E (4 * n)) hm hmult hβ
      (by simpa [thermalPurity, partitionFunction, mul_assoc] using hth4β)
      hz₂0 hz₂_lt hu0 hu_le hu_quad hrn_le
    dsimp only at hsq
    have h4eq : (∑ i, exp (-4 * β * E (4 * n) i)) / (∑ i, exp (-2 * β * E (4 * n) i)) ^ 2 =
        thermalPurity E (4 * n) (2 * β) := by
      simp only [thermalPurity, partitionFunction]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ by congr 1; ring
      · congr 1; refine Finset.sum_congr rfl fun i _ ↦ by congr 1; ring
    rw [h4eq] at hsq
    linarith
  exact ⟨hsp', hth'⟩

/-- Multiplicity-`m` chain criterion at any seed `n₀ > 0` under `HasSpatialMomentBoundsAll`. -/
theorem MultChainCertificate.gapGT_of_valid_all {ι : ℕ → Type*} [∀ L, Fintype (ι L)]
    [∀ L, Nonempty (ι L)] (E : (L : ℕ) → ι L → ℝ) {n₀ : ℕ} (hn₀ : 0 < n₀)
    {β₀ : ℝ} (hβ₀ : 0 < β₀) (hZ : HasSpatialMomentBoundsAll E n₀)
    (c : MultChainCertificate) (hc : c.Valid = true)
    (hmult : ∀ L, n₀ ≤ L → FirstExcitedMult (E L) c.m)
    (hs : 1 - (c.sAt 0 : ℝ) ≤ spatialPurity E n₀ β₀)
    (ht : 1 - (c.tAt 0 : ℝ) ≤ thermalPurity E (2 * n₀) β₀)
    {L : ℕ} (hL : n₀ ≤ L) (hLe : Even L) :
    GapGT (E L) (log (c.r : ℝ) / β₀) := by
  simp only [Valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  rcases hc with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, -⟩, hlen⟩, -⟩, hr1⟩, hε0⟩, hε1⟩, hrange⟩, hstep⟩, hsJ⟩, htJ⟩, htail⟩
  have hsteps : c.steps = c.s.length - 1 := rfl
  have hm_pos : (0 : ℝ) < (c.m : ℝ) := by exact_mod_cast (by omega : 0 < c.m)
  have hm1_pos : (0 : ℝ) < (c.m : ℝ) + 1 := by linarith
  have hr_pos : (0 : ℝ) < (c.r : ℝ) := by exact_mod_cast (by linarith : (0 : ℚ) < c.r)
  have hr_gt1 : (1 : ℝ) < (c.r : ℝ) := by exact_mod_cast hr1
  have hcast_zQ : ∀ a b : ℚ, ((zQ a b : ℚ) : ℝ) = couplingDefect (a : ℝ) (b : ℝ) := fun a b ↦ by
    simp only [zQ, couplingDefect]; push_cast; ring
  have hchain : ∀ j ≤ c.steps,
      1 - (c.sAt j : ℝ) ≤ spatialPurity E (n₀ * 2 ^ j) (β₀ * 2 ^ j) ∧
      1 - (c.tAt j : ℝ) ≤ thermalPurity E (2 * (n₀ * 2 ^ j)) (β₀ * 2 ^ j) := by
    intro j hj
    induction j with
    | zero => simp only [pow_zero, mul_one]; exact ⟨hs, ht⟩
    | succ j ih =>
      obtain ⟨ihs, iht⟩ := ih (by omega)
      have hst := hstep j (by omega)
      rcases hst with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hz1_lt⟩, hs_sq⟩, hz2_0⟩, hz2_lt⟩, hu0⟩, hu_le⟩, hu_q⟩,
        hrn_le⟩, ht_sq⟩, -⟩
      have hrg_j := hrange j (by omega)
      have hrg_j1 := hrange (j + 1) (by omega)
      have hsz1 : squaringDefect (couplingDefect (c.sAt j : ℝ) (c.tAt j : ℝ)) ≤
          (c.sAt (j + 1) : ℝ) := by
        rw [← hcast_zQ, squaringDefect]
        have h1 : (0 : ℝ) < 1 - (zQ (c.sAt j) (c.tAt j) : ℝ) := by
          exact_mod_cast sub_pos.2 hz1_lt
        rw [div_le_iff₀ (by positivity)]
        have hcast : ((zQ (c.sAt j) (c.tAt j) : ℚ) : ℝ) ^ 2 ≤
            2 * (1 - ((zQ (c.sAt j) (c.tAt j) : ℚ) : ℝ)) ^ 2 * ((c.sAt (j + 1) : ℚ) : ℝ) := by
          exact_mod_cast hs_sq
        linarith
      have hz2_lt_r : couplingDefect (c.tAt j : ℝ) (c.sAt (j + 1) : ℝ) <
          (c.m : ℝ) / ((c.m : ℝ) + 1) := by
        rw [← hcast_zQ, lt_div_iff₀ hm1_pos]; exact_mod_cast hz2_lt
      have hu_le_r : (c.uAt j : ℝ) ≤ (c.m : ℝ) / ((c.m : ℝ) + 1) := by
        rw [le_div_iff₀ hm1_pos]; exact_mod_cast hu_le
      have hu_q_r : couplingDefect (c.tAt j : ℝ) (c.sAt (j + 1) : ℝ) ≤
          2 * (c.uAt j : ℝ) - (1 + 1 / (c.m : ℝ)) * (c.uAt j : ℝ) ^ 2 := by
        rw [← hcast_zQ]
        have hcast : ((zQ (c.tAt j) (c.sAt (j + 1)) : ℚ) : ℝ) ≤
            ((2 * c.uAt j - (1 + 1 / (c.m : ℚ)) * c.uAt j ^ 2 : ℚ) : ℝ) := by
          exact_mod_cast hu_q
        simpa using hcast
      have hrn_le_r : (c.uAt j : ℝ) ^ 2 /
          ((c.m : ℝ) * (1 - couplingDefect (c.tAt j : ℝ) (c.sAt (j + 1) : ℝ))) ≤ 1 := by
        rw [← hcast_zQ]
        have hcast :
            ((c.uAt j ^ 2 / ((c.m : ℚ) * (1 - zQ (c.tAt j) (c.sAt (j + 1)))) : ℚ) : ℝ) ≤ 1 := by
          exact_mod_cast hrn_le
        simpa using hcast
      have ht_sq_r :
          2 * ((c.uAt j : ℝ) ^ 2 /
            ((c.m : ℝ) * (1 - couplingDefect (c.tAt j : ℝ) (c.sAt (j + 1) : ℝ)))) -
          ((c.uAt j : ℝ) ^ 2 /
            ((c.m : ℝ) * (1 - couplingDefect (c.tAt j : ℝ) (c.sAt (j + 1) : ℝ)))) ^ 2 ≤
          (c.tAt (j + 1) : ℝ) := by
        rw [← hcast_zQ]
        have hcast :
            ((2 * (c.uAt j ^ 2 / ((c.m : ℚ) * (1 - zQ (c.tAt j) (c.sAt (j + 1))))) -
              (c.uAt j ^ 2 / ((c.m : ℚ) * (1 - zQ (c.tAt j) (c.sAt (j + 1))))) ^ 2 : ℚ) : ℝ) ≤
            (c.tAt (j + 1) : ℝ) := by exact_mod_cast ht_sq
        simpa using hcast
      have hn_le : n₀ ≤ n₀ * 2 ^ j := Nat.le_mul_of_pos_right _ (by positivity)
      have h4_le : n₀ ≤ 4 * (n₀ * 2 ^ j) := by omega
      have hdoub := doubling_step_mult_all E hZ hn_le hm (hmult _ h4_le) (by positivity)
        (by exact_mod_cast hrg_j.1.1.2) (by exact_mod_cast hrg_j.2)
        (by exact_mod_cast hrg_j1.1.1.2)
        (by rw [← hcast_zQ]; exact_mod_cast hz1_lt) hsz1
        (by rw [← hcast_zQ]; exact_mod_cast hz2_0) hz2_lt_r
        (by exact_mod_cast hu0) hu_le_r hu_q_r hrn_le_r ht_sq_r ihs iht
      have e1 : n₀ * 2 ^ (j + 1) = 2 * (n₀ * 2 ^ j) := by ring
      have e2 : 2 * (n₀ * 2 ^ (j + 1)) = 4 * (n₀ * 2 ^ j) := by ring
      have e3 : β₀ * 2 ^ (j + 1) = 2 * (β₀ * 2 ^ j) := by ring
      rw [e1, e3]; rw [e1] at e2; rw [e2]
      exact hdoub
  obtain ⟨j, hjL, hLj⟩ := exists_dyadic_window hn₀ hL
  rcases lt_or_ge j c.steps with hjJ | hjJ
  · obtain ⟨hsj, htj⟩ := hchain j hjJ.le
    have hrg_j := hrange j (by omega)
    have hP := thermalPurity_ge_of_window_all E hZ (n := n₀ * 2 ^ j)
      (Nat.le_mul_of_pos_right _ (by positivity)) (by positivity)
      (by positivity : (0 : ℝ) < β₀ * 2 ^ j) (by exact_mod_cast hrg_j.1.1.2) hsj htj hjL hLj
    have hrate : ((c.r : ℝ) ^ 2 ^ j) ^ 2 + (c.m : ℝ) <
        (1 - couplingDefect (c.sAt j : ℝ) (c.tAt j : ℝ)) * ((c.r : ℝ) ^ 2 ^ j + (c.m : ℝ)) ^ 2 := by
      rw [← hcast_zQ]
      have hcast : (((c.r ^ 2 ^ j) ^ 2 + (c.m : ℚ) : ℚ) : ℝ) <
          (((1 - zQ (c.sAt j) (c.tAt j)) * (c.r ^ 2 ^ j + (c.m : ℚ)) ^ 2 : ℚ) : ℝ) := by
        exact_mod_cast (hstep j hjJ).2
      simpa using hcast
    have hrj_gt1 : (1 : ℝ) < (c.r : ℝ) ^ 2 ^ j := one_lt_pow₀ hr_gt1 (by positivity)
    have hgap := gapGT_of_thermalPurity_mult (E L) hm (hmult L hL)
      (by positivity : (0 : ℝ) < β₀ * 2 ^ j) hrj_gt1
      (by simpa [thermalPurity, partitionFunction] using hP) hrate
    have heq : log ((c.r : ℝ) ^ 2 ^ j) / (β₀ * 2 ^ j) = log (c.r : ℝ) / β₀ := by
      rw [log_pow]; push_cast; field_simp
    rwa [heq] at hgap
  · obtain ⟨hsJ', htJ'⟩ := hchain c.steps le_rfl
    have hnJ : n₀ * 2 ^ c.steps ≤ L :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hjJ)).trans hjL
    have hε0_r : (0 : ℝ) < (c.ε : ℝ) := by exact_mod_cast hε0
    have hε1_r : (c.ε : ℝ) ≤ 1 / 100 := by
      have h1 : ((c.ε : ℚ) : ℝ) ≤ ((1 / 100 : ℚ) : ℝ) := by exact_mod_cast hε1
      simpa using h1
    have h := gapGT_of_seeds_all E (n₀ := n₀ * 2 ^ c.steps) (ε₀ := (c.ε : ℝ)) (by positivity)
      (by positivity : (0 : ℝ) < β₀ * 2 ^ c.steps)
      (fun β hβ ↦ (hZ β hβ).mono (Nat.le_mul_of_pos_right _ (by positivity)))
      hε0_r hε1_r
      (by
        have : (c.sAt c.steps : ℝ) ≤ (c.ε : ℝ) := by exact_mod_cast hsJ
        linarith)
      (by
        have : (c.tAt c.steps : ℝ) ≤ (c.ε : ℝ) := by exact_mod_cast htJ
        linarith)
      hnJ hLe
    refine h.mono ?_
    have h2J : (0 : ℝ) < 2 ^ c.steps := by positivity
    have hε_pos : (0 : ℝ) < (c.ε : ℝ) := by exact_mod_cast hε0
    have hpow : (c.r : ℝ) ^ 2 ^ c.steps ≤ 1 / (5 * (c.ε : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast htail
    have hlog : (2 ^ c.steps : ℕ) * log (c.r : ℝ) ≤ log (1 / (5 * (c.ε : ℝ))) := by
      rw [← log_pow]; exact log_le_log (by positivity) hpow
    rw [div_le_div_iff₀ hβ₀ (by positivity)]
    push_cast at hlog
    nlinarith

/-- **Seeded record at an odd seed length `n₀` from a multiplicity-`m` chain certificate.** -/
theorem seededAll_of_mult_chain {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι] [Nonempty d]
    (R : RPRing d ι) {n₀ : ℕ} (c : MultChainCertificate) (hc : c.Valid = true)
    (hZ : HasSpatialMomentBoundsAll R.spectrum 2)
    (hmult : ∀ L, n₀ ≤ L → FirstExcitedMult (R.spectrum L) c.m)
    (hn₀ : 2 ≤ n₀ := by norm_num) {r β s t : ℚ}
    (hr : c.r = r := by rfl) (hs : c.sAt 0 = s := by rfl) (ht : c.tAt 0 = t := by rfl)
    (hβ : 0 < β := by norm_num) (hr₁ : 1 < r := by norm_num) {L₀ : ℕ} (hL₀ : n₀ ≤ L₀ := by omega) :
    Leaderboard.Record.Seeded R.spectrum L₀ r β n₀ s t := by
  refine ⟨⟨hβ, hr₁⟩, fun ⟨hsp, hth⟩ L hL hLe ↦ ?_⟩
  subst hr hs ht
  exact c.gapGT_of_valid_all R.spectrum (by omega) (by exact_mod_cast hβ)
    (fun β' hβ' ↦ (hZ β' hβ').mono hn₀) hc hmult hsp hth (by omega) hLe

end Leaderboard.TripletFirst
