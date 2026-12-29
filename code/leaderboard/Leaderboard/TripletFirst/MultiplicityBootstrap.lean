/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import Leaderboard.TwoSeeded

/-!
# Multiplicity-aware thermal squaring and spacetime bootstrap

When a Hamiltonian's spectrum `e : κ → ℝ` has a unique ground state and its first excited energy
has multiplicity at least `m ≥ 1` (for example `m = 3` for every bipartite spin-`S` Heisenberg
graph, proved in `Leaderboard.TripletFirst.TripletFirst`), the thermal squaring step sharpens by
a factor of `m`:

* Writing `pᵢ = exp (-β eᵢ) / Z(β)` and `r = 1 - p₀`, the `m`-fold degeneracy of the largest
  excited weight `p₁` forces `m p₁ ≤ r` and hence `∑_{i ≠ i₀} pᵢ² ≤ p₁ r ≤ r² / m`.
* Consequently `P_τ(β) ≤ 1 - 2 r + (1 + 1/m) r²` and the squared thermal purity satisfies
  `1 - P_τ(2β) ≤ 2 r' - (r')²` with `r' = r² / (m P_τ(β))`, cutting the asymptotic thermal
  squaring defect from `z² / 2` to `z² / (2 m)`.
* Likewise, the purity-to-gap bound sharpens from `(1 + x²) / (1 + x)²` to
  `(1 + m x²) / (1 + m x)²`, and the lifted thermal excited-weight bound sharpens by `m^(1 - l/j)`.

All inequalities are packaged into a kernel-checked rational certificate `MultChainCertificate`
(requiring no square roots in `decide +kernel`) that outputs standard `Leaderboard.Record.Seeded`
and `Leaderboard.Record.TwoSeeded` theorems.
-/

open Finset Real CertifiedGaps

namespace Leaderboard.TripletFirst

/-! ### Multiplicity-`m` spectrum hypothesis -/

/-- A finite spectrum `e : κ → ℝ` has a unique ground level and a first excited level of
multiplicity at least `m`: there is a unique minimizer `i₀` and a subset `T` of `m` excited
indices all attaining the minimum energy above `e i₀`. -/
def FirstExcitedMult {κ : Type*} [Fintype κ] (e : κ → ℝ) (m : ℕ) : Prop :=
  ∃ i₀ : κ, (∀ i, i ≠ i₀ → e i₀ < e i) ∧
    ∃ T : Finset κ, T.card = m ∧ i₀ ∉ T ∧ ∀ j ∈ T, ∀ i, i ≠ i₀ → e j ≤ e i

/-- `FirstExcitedMult` is invariant under reindexing by an equivalence. -/
theorem FirstExcitedMult.comp_equiv {κ κ' : Type*} [Fintype κ] [Fintype κ']
    {e : κ → ℝ} {m : ℕ} (h : FirstExcitedMult e m) (φ : κ' ≃ κ) :
    FirstExcitedMult (e ∘ φ) m := by
  classical
  obtain ⟨i₀, hi₀, T, hTcard, hi₀T, hTmin⟩ := h
  refine ⟨φ.symm i₀, fun i hi ↦ ?_, T.image φ.symm, ?_, ?_, fun j hj i hi ↦ ?_⟩
  · have hne : φ i ≠ i₀ := fun heq ↦ hi (φ.injective (by simpa using heq))
    simpa [Function.comp] using hi₀ (φ i) hne
  · rw [Finset.card_image_of_injective _ φ.symm.injective, hTcard]
  · intro hm
    obtain ⟨a, ha, hae⟩ := Finset.mem_image.1 hm
    exact hi₀T (φ.symm.injective hae ▸ ha)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hj
    have hne : φ i ≠ i₀ := fun heq ↦ hi (φ.injective (by simpa using heq))
    simpa [Function.comp] using hTmin a ha (φ i) hne

/-! ### Multiplicity-`m` thermal squaring -/

/-- **Multiplicity-`m` thermal squaring inequality.**
If `e` has unique ground state and first excited multiplicity at least `m ≥ 1`, and
`P_τ(β) ≥ 1 - z` with `0 ≤ z < m / (m + 1)`, then for any rational/real witness `rᵤ` with
`0 ≤ rᵤ ≤ m / (m + 1)` and `z ≤ 2 rᵤ - (1 + 1 / m) rᵤ²`, writing `r' = rᵤ² / (m (1 - z)) ≤ 1`,
we have `1 - (2 r' - (r')²) ≤ P_τ(2β)`. -/
theorem thermalPurity_two_mul_ge_of_mult {κ : Type*} [Fintype κ] [Nonempty κ]
    (e : κ → ℝ) {m : ℕ} (hm : 1 ≤ m) (hmult : FirstExcitedMult e m)
    {β z rᵤ : ℝ} (hβ : 0 < β) (hz : 1 - z ≤ (∑ i, exp (-2 * β * e i)) / (∑ i, exp (-β * e i)) ^ 2)
    (_hz0 : 0 ≤ z) (hz_lt : z < (m : ℝ) / ((m : ℝ) + 1))
    (_hru0 : 0 ≤ rᵤ) (hru_le : rᵤ ≤ (m : ℝ) / ((m : ℝ) + 1))
    (hru_quad : z ≤ 2 * rᵤ - (1 + 1 / (m : ℝ)) * rᵤ ^ 2)
    (hrn_le : rᵤ ^ 2 / ((m : ℝ) * (1 - z)) ≤ 1) :
    let rn := rᵤ ^ 2 / ((m : ℝ) * (1 - z))
    1 - (2 * rn - rn ^ 2) ≤ (∑ i, exp (-4 * β * e i)) / (∑ i, exp (-2 * β * e i)) ^ 2 := by
  classical
  intro rn
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hz1 : z < 1 := by
    have : (m : ℝ) / ((m : ℝ) + 1) < 1 := (div_lt_one hm1_pos).2 (by linarith)
    linarith
  have h1z : 0 < 1 - z := by linarith
  obtain ⟨i₀, hi₀, T, hTcard, hi₀T, hTmin⟩ := hmult
  set S₁ : ℝ := ∑ i : κ, exp (-β * e i)
  have hS₁_pos : 0 < S₁ := Finset.sum_pos (fun i _ ↦ exp_pos _) Finset.univ_nonempty
  let p : κ → ℝ := fun i ↦ exp (-β * e i) / S₁
  have hp_pos : ∀ i, 0 < p i := fun i ↦ div_pos (exp_pos _) hS₁_pos
  have hp_sum : ∑ i : κ, p i = 1 := by
    simp only [p, ← Finset.sum_div]; exact div_self hS₁_pos.ne'
  have hp_sq : ∀ i, p i ^ 2 = exp (-2 * β * e i) / S₁ ^ 2 := fun i ↦ by
    simp only [p, div_pow, ← exp_nat_mul]; congr 2; ring
  have hp_four : ∀ i, p i ^ 4 = exp (-4 * β * e i) / S₁ ^ 4 := fun i ↦ by
    simp only [p, div_pow, ← exp_nat_mul]; congr 2; ring
  set P : ℝ := ∑ i : κ, p i ^ 2
  have hP_eq : P = (∑ i, exp (-2 * β * e i)) / S₁ ^ 2 := by
    simp only [P, hp_sq, ← Finset.sum_div]
  have hP_ge : 1 - z ≤ P := hP_eq ▸ hz
  have hP_pos : 0 < P := lt_of_lt_of_le h1z hP_ge
  have hP2_eq : (∑ i, exp (-4 * β * e i)) / (∑ i, exp (-2 * β * e i)) ^ 2 =
      (∑ i, p i ^ 4) / P ^ 2 := by
    have h4 : ∑ i, p i ^ 4 = (∑ i, exp (-4 * β * e i)) / S₁ ^ 4 := by
      simp only [hp_four, ← Finset.sum_div]
    rw [h4, hP_eq, div_pow]
    have hS4 : S₁ ^ 4 ≠ 0 := pow_ne_zero 4 hS₁_pos.ne'
    have hS2 : (∑ i, exp (-2 * β * e i)) ≠ 0 :=
      (Finset.sum_pos (fun i _ ↦ exp_pos _) Finset.univ_nonempty).ne'
    field_simp
  rw [hP2_eq]
  -- Split off `i₀`: `r = ∑_{i ≠ i₀} p i = 1 - p i₀` and `S₂ = ∑_{i ≠ i₀} p i ^ 2`
  set r : ℝ := ∑ i ∈ Finset.univ.erase i₀, p i
  set S₂ : ℝ := ∑ i ∈ Finset.univ.erase i₀, p i ^ 2
  have hp0_eq : p i₀ = 1 - r := by
    have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i₀)
    linarith
  have hP_split : P = (1 - r) ^ 2 + S₂ := by
    have h := Finset.add_sum_erase Finset.univ (fun i ↦ p i ^ 2) (Finset.mem_univ i₀)
    rw [hp0_eq] at h
    exact h.symm
  have hr_nonneg : 0 ≤ r := Finset.sum_nonneg fun i _ ↦ (hp_pos i).le
  have hS₂_nonneg : 0 ≤ S₂ := Finset.sum_nonneg fun i _ ↦ sq_nonneg (p i)
  -- `p i ≤ p i₀` for all `i`, so `P ≤ p i₀ = 1 - r`, hence `r ≤ 1 - P ≤ z < m / (m + 1)`
  have hp_le_p0 : ∀ i, p i ≤ p i₀ := fun i ↦ by
    by_cases h : i = i₀
    · rw [h]
    · exact div_le_div_of_nonneg_right (exp_le_exp.2 (by nlinarith [hi₀ i h])) hS₁_pos.le
  have hP_le_p0 : P ≤ 1 - r := by
    rw [← hp0_eq]
    calc P = ∑ i, p i * p i := Finset.sum_congr rfl fun i _ ↦ sq (p i)
      _ ≤ ∑ i, p i₀ * p i :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hp_le_p0 i) (hp_pos i).le
      _ = p i₀ * ∑ i, p i := (Finset.mul_sum _ _ _).symm
      _ = p i₀ := by rw [hp_sum, mul_one]
  have hr_le_z : r ≤ z := by linarith
  have hr_lt : r < (m : ℝ) / ((m : ℝ) + 1) := lt_of_le_of_lt hr_le_z hz_lt
  -- Obtain a witness `j₀ ∈ T` attaining max excited weight `p₁ = p j₀`
  have hT_nonempty : T.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨j₀, hj₀⟩ := hT_nonempty
  have hT_sub : T ⊆ Finset.univ.erase i₀ := fun j hj ↦
    Finset.mem_erase.2 ⟨fun heq ↦ hi₀T (heq ▸ hj), Finset.mem_univ j⟩
  have hp_eq_p1 : ∀ j ∈ T, p j = p j₀ := fun j hj ↦ by
    have h1 : e j ≤ e j₀ := hTmin j hj j₀ (Finset.mem_erase.1 (hT_sub hj₀)).1
    have h2 : e j₀ ≤ e j := hTmin j₀ hj₀ j (Finset.mem_erase.1 (hT_sub hj)).1
    have heq : e j = e j₀ := le_antisymm h1 h2
    simp only [p, heq]
  have hp_le_p1 : ∀ i ∈ Finset.univ.erase i₀, p i ≤ p j₀ := fun i hi ↦ by
    have hne : i ≠ i₀ := (Finset.mem_erase.1 hi).1
    exact div_le_div_of_nonneg_right (exp_le_exp.2 (by nlinarith [hTmin j₀ hj₀ i hne])) hS₁_pos.le
  -- `m * p j₀ ≤ r`, hence `S₂ ≤ p j₀ * r ≤ r^2 / m`
  have hmp1_le : (m : ℝ) * p j₀ ≤ r := by
    calc (m : ℝ) * p j₀ = (T.card : ℝ) * p j₀ := by rw [hTcard]
      _ = ∑ _j ∈ T, p j₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ j ∈ T, p j := Finset.sum_congr rfl fun j hj ↦ (hp_eq_p1 j hj).symm
      _ ≤ ∑ i ∈ Finset.univ.erase i₀, p i :=
          Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun i _ _ ↦ (hp_pos i).le
  have hS₂_le : S₂ ≤ r ^ 2 / (m : ℝ) := by
    have h1 : S₂ ≤ p j₀ * r := by
      calc S₂ = ∑ i ∈ Finset.univ.erase i₀, p i * p i :=
            Finset.sum_congr rfl fun i _ ↦ sq (p i)
        _ ≤ ∑ i ∈ Finset.univ.erase i₀, p j₀ * p i :=
            Finset.sum_le_sum fun i hi ↦
              mul_le_mul_of_nonneg_right (hp_le_p1 i hi) (hp_pos i).le
        _ = p j₀ * r := (Finset.mul_sum _ _ _).symm
    have h2 : p j₀ ≤ r / (m : ℝ) := by rw [le_div_iff₀ hm_pos]; linarith
    calc S₂ ≤ p j₀ * r := h1
      _ ≤ (r / (m : ℝ)) * r := mul_le_mul_of_nonneg_right h2 hr_nonneg
      _ = r ^ 2 / (m : ℝ) := by ring
  -- Deduce `r ≤ rᵤ` from monotonicity of `2 x - (1 + 1 / m) x^2` on `[0, m / (m + 1)]`
  have hfr_le : 2 * r - (1 + 1 / (m : ℝ)) * r ^ 2 ≤ 2 * rᵤ - (1 + 1 / (m : ℝ)) * rᵤ ^ 2 := by
    have hP_ub : P ≤ 1 - 2 * r + (1 + 1 / (m : ℝ)) * r ^ 2 := by
      have : (1 - r) ^ 2 + r ^ 2 / (m : ℝ) = 1 - 2 * r + (1 + 1 / (m : ℝ)) * r ^ 2 := by ring
      linarith
    linarith
  have hr_le_ru : r ≤ rᵤ := by
    by_contra hlt
    push Not at hlt
    have hsum : r + rᵤ < 2 * ((m : ℝ) / ((m : ℝ) + 1)) := by linarith
    have hfac : 0 < 2 - (1 + 1 / (m : ℝ)) * (r + rᵤ) := by
      have hcoef : (1 + 1 / (m : ℝ)) * ((m : ℝ) / ((m : ℝ) + 1)) = 1 := by field_simp
      have hpos : 0 < 1 + 1 / (m : ℝ) := by positivity
      have := mul_lt_mul_of_pos_left hsum hpos
      have h2 : (1 + 1 / (m : ℝ)) * (2 * ((m : ℝ) / ((m : ℝ) + 1))) = 2 := by
        linarith [show (1 + 1 / (m : ℝ)) * (2 * ((m : ℝ) / ((m : ℝ) + 1))) =
          2 * ((1 + 1 / (m : ℝ)) * ((m : ℝ) / ((m : ℝ) + 1))) by ring, hcoef]
      linarith
    have hdiff : (2 * r - (1 + 1 / (m : ℝ)) * r ^ 2) -
        (2 * rᵤ - (1 + 1 / (m : ℝ)) * rᵤ ^ 2) =
        (r - rᵤ) * (2 - (1 + 1 / (m : ℝ)) * (r + rᵤ)) := by ring
    have hpos_diff : 0 < (r - rᵤ) * (2 - (1 + 1 / (m : ℝ)) * (r + rᵤ)) :=
      mul_pos (by linarith) hfac
    linarith
  -- Bound `r' = S₂ / P ≤ rn` and conclude `P' ≥ (1 - r')^2 ≥ (1 - rn)^2 = 1 - (2 rn - rn^2)`
  set r' : ℝ := S₂ / P
  have hr'_nonneg : 0 ≤ r' := div_nonneg hS₂_nonneg hP_pos.le
  have hr'_le : r' ≤ rn := by
    have hr2 : r ^ 2 ≤ rᵤ ^ 2 := pow_le_pow_left₀ hr_nonneg hr_le_ru 2
    have h1 : S₂ / P ≤ (r ^ 2 / (m : ℝ)) / (1 - z) :=
      div_le_div₀ (by positivity) hS₂_le h1z hP_ge
    have h2 : (r ^ 2 / (m : ℝ)) / (1 - z) ≤ (rᵤ ^ 2 / (m : ℝ)) / (1 - z) :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hr2 hm_pos.le) h1z.le
    calc r' ≤ (rᵤ ^ 2 / (m : ℝ)) / (1 - z) := h1.trans h2
      _ = rn := by simp only [rn, div_div]
  have hP2_ge : (1 - r') ^ 2 ≤ (∑ i, p i ^ 4) / P ^ 2 := by
    have hnum : p i₀ ^ 4 ≤ ∑ i, p i ^ 4 :=
      Finset.single_le_sum (f := fun i ↦ p i ^ 4) (fun i _ ↦ by positivity) (Finset.mem_univ i₀)
    have h1r' : 1 - r' = p i₀ ^ 2 / P := by
      have : p i₀ ^ 2 + S₂ = P := by rw [hP_split, hp0_eq]
      simp only [r']; field_simp; linarith
    rw [h1r', div_pow]
    have hp4 : (p i₀ ^ 2) ^ 2 = p i₀ ^ 4 := by ring
    rw [hp4]
    exact div_le_div_of_nonneg_right hnum (sq_nonneg P)
  have hmono : 1 - (2 * rn - rn ^ 2) ≤ (1 - r') ^ 2 := by
    have h1 : 1 - rn ≤ 1 - r' := by linarith
    have h2 : 0 ≤ 1 - rn := by linarith
    have hsq : (1 - rn) ^ 2 ≤ (1 - r') ^ 2 := pow_le_pow_left₀ h2 h1 2
    linarith [show (1 - rn) ^ 2 = 1 - (2 * rn - rn ^ 2) by ring]
  exact hmono.trans hP2_ge

/-! ### Multiplicity-`m` purity-to-gap bound -/

/-- **Multiplicity-`m` purity-to-gap bound.**
If `e` has unique ground state and first excited multiplicity at least `m ≥ 1`, `P_τ(β) ≥ 1 - z`,
and `r > 1` satisfies `r^2 + m < (1 - z) * (r + m)^2`, then `GapGT e (log r / β)`. -/
theorem gapGT_of_thermalPurity_mult {κ : Type*} [Fintype κ] [Nonempty κ]
    (e : κ → ℝ) {m : ℕ} (hm : 1 ≤ m) (hmult : FirstExcitedMult e m)
    {β z r : ℝ} (hβ : 0 < β) (hr : 1 < r)
    (hP : 1 - z ≤ (∑ i, exp (-2 * β * e i)) / (∑ i, exp (-β * e i)) ^ 2)
    (hgap : r ^ 2 + (m : ℝ) < (1 - z) * (r + (m : ℝ)) ^ 2) :
    GapGT e (log r / β) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨i₀, hi₀, T, hTcard, hi₀T, hTmin⟩ := hmult
  have hT_nonempty : T.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨j₀, hj₀⟩ := hT_nonempty
  have hT_sub : T ⊆ Finset.univ.erase i₀ := fun j hj ↦
    Finset.mem_erase.2 ⟨fun heq ↦ hi₀T (heq ▸ hj), Finset.mem_univ j⟩
  have hj₀_ne : j₀ ≠ i₀ := (Finset.mem_erase.1 (hT_sub hj₀)).1
  -- Rescale Boltzmann weights by `exp (-β e i₀)` so `w i₀ = 1`
  let w : κ → ℝ := fun i ↦ exp (-β * (e i - e i₀))
  have hw_pos : ∀ i, 0 < w i := fun i ↦ exp_pos _
  have hw0 : w i₀ = 1 := by simp [w]
  set x₁ : ℝ := w j₀
  have hx₁_pos : 0 < x₁ := hw_pos j₀
  have hx₁_lt : x₁ < 1 := by
    simp only [x₁, w, exp_lt_one_iff]
    nlinarith [hi₀ j₀ hj₀_ne]
  set S : ℝ := ∑ i ∈ Finset.univ.erase i₀, w i
  set S₂ : ℝ := ∑ i ∈ Finset.univ.erase i₀, w i ^ 2
  have hw_eq : ∀ j ∈ T, w j = x₁ := fun j hj ↦ by
    have h1 : e j ≤ e j₀ := hTmin j hj j₀ hj₀_ne
    have h2 : e j₀ ≤ e j := hTmin j₀ hj₀ j (Finset.mem_erase.1 (hT_sub hj)).1
    simp only [w, x₁, le_antisymm h1 h2]
  have hw_le : ∀ i ∈ Finset.univ.erase i₀, w i ≤ x₁ := fun i hi ↦
    exp_le_exp.2 (by nlinarith [hTmin j₀ hj₀ i (Finset.mem_erase.1 hi).1])
  have hS_ge : (m : ℝ) * x₁ ≤ S := by
    calc (m : ℝ) * x₁ = (T.card : ℝ) * x₁ := by rw [hTcard]
      _ = ∑ _j ∈ T, x₁ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ j ∈ T, w j := Finset.sum_congr rfl fun j hj ↦ (hw_eq j hj).symm
      _ ≤ S := Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun i _ _ ↦ (hw_pos i).le
  have hS₂_le : S₂ ≤ x₁ * S := by
    calc S₂ = ∑ i ∈ Finset.univ.erase i₀, w i * w i :=
          Finset.sum_congr rfl fun i _ ↦ sq (w i)
      _ ≤ ∑ i ∈ Finset.univ.erase i₀, x₁ * w i :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (hw_le i hi) (hw_pos i).le
      _ = x₁ * S := (Finset.mul_sum _ _ _).symm
  -- Rewrite thermal purity as `(1 + S₂) / (1 + S)^2`
  have hP_eq : (∑ i, exp (-2 * β * e i)) / (∑ i, exp (-β * e i)) ^ 2 =
      (1 + S₂) / (1 + S) ^ 2 := by
    have h1 : ∑ i, exp (-β * e i) = exp (-β * e i₀) * (1 + S) := by
      have hsp := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₀)
      rw [hw0] at hsp
      have h1S : 1 + S = ∑ i, w i := hsp
      rw [h1S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [w, ← exp_add]; congr 1; ring
    have h2 : ∑ i, exp (-2 * β * e i) = exp (-2 * β * e i₀) * (1 + S₂) := by
      have hsp := Finset.add_sum_erase Finset.univ (fun i ↦ w i ^ 2) (Finset.mem_univ i₀)
      rw [hw0, one_pow] at hsp
      have h1S₂ : 1 + S₂ = ∑ i, w i ^ 2 := hsp
      rw [h1S₂, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [w, sq, ← exp_add]; congr 1; ring
    rw [h1, h2, mul_pow]
    have he : exp (-β * e i₀) ^ 2 = exp (-2 * β * e i₀) := by rw [sq, ← exp_add]; congr 1; ring
    rw [he]
    have hne : exp (-2 * β * e i₀) ≠ 0 := (exp_pos _).ne'
    field_simp
  have hP_le : 1 - z ≤ (1 + (m : ℝ) * x₁ ^ 2) / (1 + (m : ℝ) * x₁) ^ 2 := by
    rw [hP_eq] at hP
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ (hw_pos i).le
    have hstep1 : (1 + S₂) / (1 + S) ^ 2 ≤ (1 + x₁ * S) / (1 + S) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have hstep2 : (1 + x₁ * S) / (1 + S) ^ 2 ≤ (1 + (m : ℝ) * x₁ ^ 2) / (1 + (m : ℝ) * x₁) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : (1 + (m : ℝ) * x₁ ^ 2) * (1 + S) ^ 2 -
          (1 + x₁ * S) * (1 + (m : ℝ) * x₁) ^ 2 =
          (S - (m : ℝ) * x₁) *
            ((1 + (m : ℝ) * x₁ ^ 2) * S + (2 - x₁) + (m : ℝ) * x₁) := by ring
      have hfac_nonneg : 0 ≤ (1 + (m : ℝ) * x₁ ^ 2) * S + (2 - x₁) + (m : ℝ) * x₁ := by
        nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) * x₁ ^ 2 by positivity) hS_nonneg]
      have hprod : 0 ≤ (S - (m : ℝ) * x₁) *
          ((1 + (m : ℝ) * x₁ ^ 2) * S + (2 - x₁) + (m : ℝ) * x₁) :=
        mul_nonneg (by linarith) hfac_nonneg
      linarith
    exact hP.trans (hstep1.trans hstep2)
  -- From `1 - z ≤ (1 + m x₁^2) / (1 + m x₁)^2` and the rate inequality, get `x₁ < 1 / r`
  have hx₁_lt_inv : x₁ < 1 / r := by
    by_contra hge
    push Not at hge
    have hr_pos : 0 < r := by linarith
    have h1r_le : 1 / r ≤ x₁ := hge
    -- `(1 + m x^2) / (1 + m x)^2` decreases on `[0, 1]`, so at `x₁ ≥ 1/r` it is `≤` its `1/r` value
    have hdec : (1 + (m : ℝ) * x₁ ^ 2) / (1 + (m : ℝ) * x₁) ^ 2 ≤
        (r ^ 2 + (m : ℝ)) / (r + (m : ℝ)) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hrx : 1 ≤ r * x₁ := by rwa [div_le_iff₀ hr_pos, mul_comm] at h1r_le
      have hfac2 : (r ^ 2 + (m : ℝ)) * (1 + (m : ℝ) * x₁) ^ 2 -
          (1 + (m : ℝ) * x₁ ^ 2) * (r + (m : ℝ)) ^ 2 =
          (m : ℝ) * (r * x₁ - 1) *
            (2 * (r - x₁) + ((m : ℝ) - 1) * (x₁ * (r - 1) + (1 - x₁))) := by
        ring
      have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have hpos1 : 0 ≤ (m : ℝ) * (r * x₁ - 1) := mul_nonneg hm_pos.le (by linarith)
      have hpos2 : 0 ≤ 2 * (r - x₁) + ((m : ℝ) - 1) * (x₁ * (r - 1) + (1 - x₁)) := by
        have h1 : 0 ≤ x₁ * (r - 1) := mul_nonneg hx₁_pos.le (by linarith)
        have h2 : 0 ≤ ((m : ℝ) - 1) * (x₁ * (r - 1) + (1 - x₁)) :=
          mul_nonneg hm1 (by linarith)
        linarith
      linarith [mul_nonneg hpos1 hpos2]
    have hlt_z : (r ^ 2 + (m : ℝ)) / (r + (m : ℝ)) ^ 2 < 1 - z := by
      rw [div_lt_iff₀ (by positivity)]; exact hgap
    linarith
  -- Convert `exp (-β (e j₀ - e i₀)) < 1 / r` to `GapGT e (log r / β)`
  have hgap_j₀ : log r / β < e j₀ - e i₀ := by
    have hlt : exp (-β * (e j₀ - e i₀)) < exp (-log r) := by
      rw [exp_neg, exp_log (by linarith : 0 < r)]
      simpa [x₁, w, one_div] using hx₁_lt_inv
    have hlin := exp_lt_exp.1 hlt
    rw [div_lt_iff₀ hβ]; linarith
  exact ⟨i₀, fun i hi ↦ by linarith [hTmin j₀ hj₀ i hi]⟩

/-! ### Multiplicity-`m` temperature-lifting excited-weight bound -/

/-- **Multiplicity-`m` temperature-lifting bound.**
If `e` has unique ground state `i₀` with `exp (-β₀ e i₀) ≥ 1`, total trace `∑ exp (-β₀ e i) ≤ q'`,
and first excited multiplicity at least `m ≥ 1`, then for `l ≥ j ≥ 1`, the lifted excited ratio
satisfies `(∑_{i ≠ i₀} exp (-(l/j) β₀ e i))^j ≤ m^j * ((q' - 1) / m)^l`?
More precisely, in exact `rpow` form for `α ≥ 1`:
`∑_{i ≠ i₀} exp (-α β₀ (e i - e i₀)) ≤ m * ((q' - 1) / m) ^ α`. -/
theorem excited_rpow_sum_le_of_mult {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (e : κ → ℝ) {m : ℕ} (hm : 1 ≤ m) (hmult : FirstExcitedMult e m)
    {β₀ q' α : ℝ} (hβ₀ : 0 < β₀) (hα : 1 ≤ α)
    (hdom : ∀ i₀, (∀ i, i ≠ i₀ → e i₀ < e i) → 1 ≤ exp (-β₀ * e i₀))
    (htot : ∑ i, exp (-β₀ * e i) ≤ q') :
    ∃ i₀ : κ, (∀ i, i ≠ i₀ → e i₀ < e i) ∧
      ∑ i ∈ Finset.univ.erase i₀, exp (-α * β₀ * (e i - e i₀)) ≤
        (m : ℝ) * ((q' - 1) / (m : ℝ)) ^ α := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨i₀, hi₀, T, hTcard, hi₀T, hTmin⟩ := hmult
  have hT_nonempty : T.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨j₀, hj₀⟩ := hT_nonempty
  have hT_sub : T ⊆ Finset.univ.erase i₀ := fun j hj ↦
    Finset.mem_erase.2 ⟨fun heq ↦ hi₀T (heq ▸ hj), Finset.mem_univ j⟩
  have hj₀_ne : j₀ ≠ i₀ := (Finset.mem_erase.1 (hT_sub hj₀)).1
  let w : κ → ℝ := fun i ↦ exp (-β₀ * (e i - e i₀))
  have hw_pos : ∀ i, 0 < w i := fun i ↦ exp_pos _
  have hw_le_raw : ∀ i, w i ≤ exp (-β₀ * e i) := fun i ↦ by
    have h1 : exp (-β₀ * e i) = exp (-β₀ * e i₀) * w i := by
      simp only [w, ← exp_add]; congr 1; ring
    rw [h1]
    exact le_mul_of_one_le_left (hw_pos i).le (hdom i₀ hi₀)
  set S : ℝ := ∑ i ∈ Finset.univ.erase i₀, w i
  have hS_le : S ≤ q' - 1 := by
    have hsp := Finset.add_sum_erase Finset.univ (fun i ↦ exp (-β₀ * e i)) (Finset.mem_univ i₀)
    have hsub : S ≤ ∑ i ∈ Finset.univ.erase i₀, exp (-β₀ * e i) :=
      Finset.sum_le_sum fun i _ ↦ hw_le_raw i
    linarith [hdom i₀ hi₀]
  have hw_eq : ∀ j ∈ T, w j = w j₀ := fun j hj ↦ by
    have h1 : e j ≤ e j₀ := hTmin j hj j₀ hj₀_ne
    have h2 : e j₀ ≤ e j := hTmin j₀ hj₀ j (Finset.mem_erase.1 (hT_sub hj)).1
    simp only [w, le_antisymm h1 h2]
  have hw_le : ∀ i ∈ Finset.univ.erase i₀, w i ≤ w j₀ := fun i hi ↦
    exp_le_exp.2 (by nlinarith [hTmin j₀ hj₀ i (Finset.mem_erase.1 hi).1])
  have hm_w : (m : ℝ) * w j₀ ≤ S := by
    calc (m : ℝ) * w j₀ = (T.card : ℝ) * w j₀ := by rw [hTcard]
      _ = ∑ _j ∈ T, w j₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ j ∈ T, w j := Finset.sum_congr rfl fun j hj ↦ (hw_eq j hj).symm
      _ ≤ S := Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun i _ _ ↦ (hw_pos i).le
  have hwj₀_le : w j₀ ≤ (q' - 1) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]; linarith
  have hq1_pos : 0 ≤ (q' - 1) / (m : ℝ) := le_trans (hw_pos j₀).le hwj₀_le
  refine ⟨i₀, hi₀, ?_⟩
  have hterm : ∀ i ∈ Finset.univ.erase i₀,
      exp (-α * β₀ * (e i - e i₀)) ≤ ((q' - 1) / (m : ℝ)) ^ (α - 1) * w i := fun i hi ↦ by
    have heq : exp (-α * β₀ * (e i - e i₀)) = w i ^ α := by
      simp only [w, ← exp_mul]; congr 1; ring
    have hsplit : w i ^ α = w i ^ (α - 1) * w i := by
      conv_lhs => rw [show α = (α - 1) + 1 by ring]
      rw [rpow_add (hw_pos i), rpow_one]
    rw [heq, hsplit]
    have h1 : w i ^ (α - 1) ≤ ((q' - 1) / (m : ℝ)) ^ (α - 1) :=
      rpow_le_rpow (hw_pos i).le ((hw_le i hi).trans hwj₀_le) (by linarith)
    exact mul_le_mul_of_nonneg_right h1 (hw_pos i).le
  calc ∑ i ∈ Finset.univ.erase i₀, exp (-α * β₀ * (e i - e i₀))
      ≤ ∑ i ∈ Finset.univ.erase i₀, ((q' - 1) / (m : ℝ)) ^ (α - 1) * w i :=
        Finset.sum_le_sum hterm
    _ = ((q' - 1) / (m : ℝ)) ^ (α - 1) * S := (Finset.mul_sum _ _ _).symm
    _ ≤ ((q' - 1) / (m : ℝ)) ^ (α - 1) * (q' - 1) :=
        mul_le_mul_of_nonneg_left hS_le (rpow_nonneg hq1_pos _)
    _ = (m : ℝ) * (((q' - 1) / (m : ℝ)) ^ (α - 1) * ((q' - 1) / (m : ℝ))) := by
        field_simp
    _ = (m : ℝ) * ((q' - 1) / (m : ℝ)) ^ α := by
        congr 1
        by_cases h0 : (q' - 1) / (m : ℝ) = 0
        · rw [h0, mul_zero, zero_rpow (by linarith)]
        · have hp : 0 < (q' - 1) / (m : ℝ) := lt_of_le_of_ne hq1_pos (Ne.symm h0)
          conv_rhs => rw [show α = (α - 1) + 1 by ring]
          rw [rpow_add hp, rpow_one]

/-! ### Kernel-checked multiplicity-`m` doubling chain certificate -/

/-- A rational chain certificate for the multiplicity-`m` two-purity doubling recurrence.
Each step `j < J` carries a rational witness `u_j` bounding the quadratic root `r_*(z₂)`
from above, so `decide +kernel` checks the entire chain with pure rational arithmetic. -/
structure MultChainCertificate where
  /-- Guaranteed multiplicity `m ≥ 1` of the first excited energy on every even ring. -/
  m : ℕ
  /-- Upper bounds on the spatial defects `s₀, …, s_J`. -/
  s : List ℚ
  /-- Upper bounds on the thermal defects `t₀, …, t_J`. -/
  t : List ℚ
  /-- Rational upper bounds `u₀, …, u_{J-1}` on the excited probability `r = 1 - p₀` at `z₂`. -/
  u : List ℚ
  /-- Certified rate `r > 1`; the gap bound is `log r / β₀`. -/
  r : ℚ
  /-- Tail defect bound `0 < ε ≤ 1/100` at scale `J`. -/
  ε : ℚ

namespace MultChainCertificate

/-- Number of doubling steps `J = s.length - 1`. -/
def steps (c : MultChainCertificate) : ℕ := c.s.length - 1

/-- The `j`-th spatial defect bound. -/
def sAt (c : MultChainCertificate) (j : ℕ) : ℚ := c.s.getD j 0

/-- The `j`-th thermal defect bound. -/
def tAt (c : MultChainCertificate) (j : ℕ) : ℚ := c.t.getD j 0

/-- The `j`-th excited-mass witness `u_j`. -/
def uAt (c : MultChainCertificate) (j : ℕ) : ℚ := c.u.getD j 0

/-- Rational coupling defect `z(a, b) = 1 - (1 - b)(1 - a)^2`. -/
def zQ (a b : ℚ) : ℚ := 1 - (1 - b) * (1 - a) ^ 2

/-- Decidable check of all multiplicity-`m` doubling, rate, and tail inequalities. -/
def Valid (c : MultChainCertificate) : Bool :=
  let J := c.steps
  let mQ : ℚ := c.m
  decide (1 ≤ c.m) &&
  decide (c.s.length = c.t.length) &&
  decide (1 ≤ c.s.length) &&
  decide (c.u.length = J) &&
  decide (1 < c.r) &&
  decide (0 < c.ε) &&
  decide (c.ε ≤ 1 / 100) &&
  (List.range c.s.length).all (fun j ↦
    decide (0 ≤ c.sAt j) && decide (c.sAt j ≤ 1) &&
    decide (0 ≤ c.tAt j) && decide (c.tAt j ≤ 1)) &&
  (List.range J).all (fun j ↦
    let z₁ := zQ (c.sAt j) (c.tAt j)
    let z₂ := zQ (c.tAt j) (c.sAt (j + 1))
    let uj := c.uAt j
    let rn := uj ^ 2 / (mQ * (1 - z₂))
    let rj := c.r ^ 2 ^ j
    decide (0 ≤ z₁) && decide (z₁ < 1) &&
    decide (z₁ ^ 2 ≤ 2 * (1 - z₁) ^ 2 * c.sAt (j + 1)) &&
    decide (0 ≤ z₂) && decide (z₂ * (mQ + 1) < mQ) &&
    decide (0 ≤ uj) && decide (uj * (mQ + 1) ≤ mQ) &&
    decide (z₂ ≤ 2 * uj - (1 + 1 / mQ) * uj ^ 2) &&
    decide (rn ≤ 1) &&
    decide (2 * rn - rn ^ 2 ≤ c.tAt (j + 1)) &&
    decide (rj ^ 2 + mQ < (1 - z₁) * (rj + mQ) ^ 2)) &&
  decide (c.sAt J ≤ c.ε) &&
  decide (c.tAt J ≤ c.ε) &&
  decide (c.r ^ 2 ^ J * (5 * c.ε) ≤ 1)

private theorem cast_zQ (a b : ℚ) :
    ((zQ a b : ℚ) : ℝ) = couplingDefect (a : ℝ) (b : ℝ) := by
  simp only [zQ, couplingDefect]; push_cast; ring

/-- **Multiplicity-`m` doubling step** on a spectrum with `FirstExcitedMult (E (4 * n)) m`. -/
theorem doubling_step_mult {ι : ℕ → Type*} [∀ L, Fintype (ι L)]
    [∀ L, Nonempty (ι L)] (E : (L : ℕ) → ι L → ℝ) {n₀ : ℕ}
    (hZ : HasSpatialMomentBounds E n₀) {n m : ℕ} (hn : n₀ ≤ n) (hne : Even n) (hm : 1 ≤ m)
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
  -- Step 1: spatial purity at `(2n, 2β)` uses the standard `squaringDefect`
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
    have hsn1 := spatialPurity_le_one E hZ hn hne (by positivity : (0 : ℝ) < 2 * β)
    have hsq := one_sub_spatialPurity_two_mul_le E hZ hn hne (by positivity : (0 : ℝ) < 2 * β)
    have hmono := squaringDefect_le_of_le hsn1 hsp2β hz₁
    linarith
  -- Step 2: thermal purity at `(4n, β)` via coupling, then `(4n, 2β)` via multiplicity-`m` squaring
  have hth4β : 1 - couplingDefect t s' ≤ thermalPurity E (4 * n) β := by
    have hs2n := spatialPurity_le_one E hZ (by omega : n₀ ≤ 2 * n) (hne.mul_left 2) hβ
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

/-- **The multiplicity-`m` chain criterion.**
From a kernel-checked `MultChainCertificate`, moment bounds above even `n₀ > 0`, and
`FirstExcitedMult (E L) c.m` on every even `L ≥ n₀`, every even `L ≥ n₀` satisfies
`GapGT (E L) (log c.r / β₀)`. -/
theorem gapGT_of_valid {ι : ℕ → Type*} [∀ L, Fintype (ι L)]
    [∀ L, Nonempty (ι L)] (E : (L : ℕ) → ι L → ℝ) {n₀ : ℕ} (hn₀ : 0 < n₀) (hn₀e : Even n₀)
    {β₀ : ℝ} (hβ₀ : 0 < β₀) (hZ : HasSpatialMomentBounds E n₀)
    (c : MultChainCertificate) (hc : c.Valid = true)
    (hmult : ∀ L, n₀ ≤ L → Even L → FirstExcitedMult (E L) c.m)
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
  -- Prove the chain purities by induction on `j ≤ c.steps`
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
        rw [← cast_zQ, squaringDefect]
        have h1 : (0 : ℝ) < 1 - (zQ (c.sAt j) (c.tAt j) : ℝ) := by
          exact_mod_cast sub_pos.2 hz1_lt
        rw [div_le_iff₀ (by positivity)]
        have hcast : ((zQ (c.sAt j) (c.tAt j) : ℚ) : ℝ) ^ 2 ≤
            2 * (1 - ((zQ (c.sAt j) (c.tAt j) : ℚ) : ℝ)) ^ 2 * ((c.sAt (j + 1) : ℚ) : ℝ) := by
          exact_mod_cast hs_sq
        linarith
      have hz2_lt_r : couplingDefect (c.tAt j : ℝ) (c.sAt (j + 1) : ℝ) <
          (c.m : ℝ) / ((c.m : ℝ) + 1) := by
        rw [← cast_zQ, lt_div_iff₀ hm1_pos]
        exact_mod_cast hz2_lt
      have hu_le_r : (c.uAt j : ℝ) ≤ (c.m : ℝ) / ((c.m : ℝ) + 1) := by
        rw [le_div_iff₀ hm1_pos]; exact_mod_cast hu_le
      have hu_q_r : couplingDefect (c.tAt j : ℝ) (c.sAt (j + 1) : ℝ) ≤
          2 * (c.uAt j : ℝ) - (1 + 1 / (c.m : ℝ)) * (c.uAt j : ℝ) ^ 2 := by
        rw [← cast_zQ]
        have hcast : ((zQ (c.tAt j) (c.sAt (j + 1)) : ℚ) : ℝ) ≤
            ((2 * c.uAt j - (1 + 1 / (c.m : ℚ)) * c.uAt j ^ 2 : ℚ) : ℝ) := by
          exact_mod_cast hu_q
        simpa using hcast
      have hrn_le_r : (c.uAt j : ℝ) ^ 2 /
          ((c.m : ℝ) * (1 - couplingDefect (c.tAt j : ℝ) (c.sAt (j + 1) : ℝ))) ≤ 1 := by
        rw [← cast_zQ]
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
        rw [← cast_zQ]
        have hcast :
            ((2 * (c.uAt j ^ 2 / ((c.m : ℚ) * (1 - zQ (c.tAt j) (c.sAt (j + 1))))) -
              (c.uAt j ^ 2 / ((c.m : ℚ) * (1 - zQ (c.tAt j) (c.sAt (j + 1))))) ^ 2 : ℚ) : ℝ) ≤
            (c.tAt (j + 1) : ℝ) := by exact_mod_cast ht_sq
        simpa using hcast
      have hn_le : n₀ ≤ n₀ * 2 ^ j := Nat.le_mul_of_pos_right _ (by positivity)
      have h4_le : n₀ ≤ 4 * (n₀ * 2 ^ j) := by omega
      have h4_even : Even (4 * (n₀ * 2 ^ j)) := by
        refine ⟨2 * (n₀ * 2 ^ j), ?_⟩; ring
      have hdoub := doubling_step_mult E hZ hn_le (hn₀e.mul_right _) hm
        (hmult _ h4_le h4_even) (by positivity)
        (by exact_mod_cast hrg_j.1.1.2) (by exact_mod_cast hrg_j.2)
        (by exact_mod_cast hrg_j1.1.1.2)
        (by rw [← cast_zQ]; exact_mod_cast hz1_lt) hsz1
        (by rw [← cast_zQ]; exact_mod_cast hz2_0) hz2_lt_r
        (by exact_mod_cast hu0) hu_le_r hu_q_r hrn_le_r ht_sq_r ihs iht
      have e1 : n₀ * 2 ^ (j + 1) = 2 * (n₀ * 2 ^ j) := by ring
      have e2 : 2 * (n₀ * 2 ^ (j + 1)) = 4 * (n₀ * 2 ^ j) := by ring
      have e3 : β₀ * 2 ^ (j + 1) = 2 * (β₀ * 2 ^ j) := by ring
      rw [e1, e3]; rw [e1] at e2; rw [e2]
      exact hdoub
  -- Locate `L` in its dyadic window `[n₀ 2^j, 2 n₀ 2^j]`
  obtain ⟨j, hjL, hLj⟩ := exists_dyadic_window hn₀ hL
  rcases lt_or_ge j c.steps with hjJ | hjJ
  · obtain ⟨hsj, htj⟩ := hchain j hjJ.le
    have hrg_j := hrange j (by omega)
    have hP := thermalPurity_ge_of_window E hZ (n := n₀ * 2 ^ j)
      (Nat.le_mul_of_pos_right _ (by positivity)) (hn₀e.mul_right _) (by positivity)
      (by positivity : (0 : ℝ) < β₀ * 2 ^ j) (by exact_mod_cast hrg_j.1.1.2) hsj htj hjL hLj hLe
    have hrate : ((c.r : ℝ) ^ 2 ^ j) ^ 2 + (c.m : ℝ) <
        (1 - couplingDefect (c.sAt j : ℝ) (c.tAt j : ℝ)) * ((c.r : ℝ) ^ 2 ^ j + (c.m : ℝ)) ^ 2 := by
      rw [← cast_zQ]
      have hcast : (((c.r ^ 2 ^ j) ^ 2 + (c.m : ℚ) : ℚ) : ℝ) <
          (((1 - zQ (c.sAt j) (c.tAt j)) * (c.r ^ 2 ^ j + (c.m : ℚ)) ^ 2 : ℚ) : ℝ) := by
        exact_mod_cast (hstep j hjJ).2
      simpa using hcast
    have hrj_gt1 : (1 : ℝ) < (c.r : ℝ) ^ 2 ^ j := one_lt_pow₀ hr_gt1 (by positivity)
    have hgap := gapGT_of_thermalPurity_mult (E L) hm (hmult L hL hLe)
      (by positivity : (0 : ℝ) < β₀ * 2 ^ j) hrj_gt1
      (by simpa [thermalPurity, partitionFunction] using hP) hrate
    have heq : log ((c.r : ℝ) ^ 2 ^ j) / (β₀ * 2 ^ j) = log (c.r : ℝ) / β₀ := by
      rw [log_pow]; push_cast; field_simp
    rwa [heq] at hgap
  · -- Tail hand-over to `CertifiedGaps.gapGT_of_seeds` at scale `J`
    obtain ⟨hsJ', htJ'⟩ := hchain c.steps le_rfl
    have hnJ : n₀ * 2 ^ c.steps ≤ L :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hjJ)).trans hjL
    have hε0_r : (0 : ℝ) < (c.ε : ℝ) := by exact_mod_cast hε0
    have hε1_r : (c.ε : ℝ) ≤ 1 / 100 := by
      have h1 : ((c.ε : ℚ) : ℝ) ≤ ((1 / 100 : ℚ) : ℝ) := by exact_mod_cast hε1
      simpa using h1
    have h := gapGT_of_seeds E (n₀ := n₀ * 2 ^ c.steps) (ε₀ := (c.ε : ℝ)) (by positivity)
      (hn₀e.mul_right _) (by positivity : (0 : ℝ) < β₀ * 2 ^ c.steps)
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

end MultChainCertificate

/-! ### Standard `Leaderboard.Record` constructors from a multiplicity-`m` chain -/

/-- **Seeded record from a multiplicity-`m` chain certificate.** -/
theorem seeded_of_mult_chain {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (spectrum : (L : ℕ) → (Fin L → d) → ℝ) {n₀ : ℕ} (hZ : HasSpatialMomentBounds spectrum n₀)
    (c : MultChainCertificate) (hc : c.Valid = true)
    (hmult : ∀ L, n₀ ≤ L → Even L → FirstExcitedMult (spectrum L) c.m)
    {r β s t : ℚ} (hn₀ : 2 ≤ n₀ := by norm_num) (hn₀e : Even n₀ := by decide)
    (hr : c.r = r := by rfl) (hs : c.sAt 0 = s := by rfl) (ht : c.tAt 0 = t := by rfl)
    (hβ : 0 < β := by norm_num) (hr₁ : 1 < r := by norm_num) :
    Leaderboard.Record.Seeded spectrum n₀ r β n₀ s t := by
  refine ⟨⟨hβ, hr₁⟩, fun ⟨hsp, hth⟩ L hL hLe ↦ ?_⟩
  subst hr hs ht
  exact c.gapGT_of_valid spectrum (by omega) hn₀e (by exact_mod_cast hβ) hZ hc hmult hsp hth hL hLe

/-- **Two-seeded record from a multiplicity-`m` chain certificate and bridge seed.**
The bridge step also uses the multiplicity-`m` purity-to-gap bound, checked rationally via
`r^a` when `β₁ / β = a / b` (here we check the stronger bound with an explicit rational `q`
satisfying `q^b ≥ r^a`, or directly when `q = r^a` for integer `a / b`, or via standard bridge). -/
theorem twoSeeded_of_mult_chain {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (spectrum : (L : ℕ) → (Fin L → d) → ℝ) {n₀ n₁ : ℕ} (hZ : HasSpatialMomentBounds spectrum n₁)
    (c : MultChainCertificate) (hc : c.Valid = true)
    (hmult : ∀ L, n₁ ≤ L → Even L → FirstExcitedMult (spectrum L) c.m)
    {r β s t β₁ s₁ t₁ : ℚ} (a b : ℕ)
    (hn₁ : 2 ≤ n₁ := by norm_num) (hn₁e : Even n₁ := by decide) (hn₀e : Even n₀ := by decide)
    (hn : n₁ ≤ n₀ := by norm_num) (hn₂ : n₀ ≤ 2 * n₁ := by norm_num)
    (hr : c.r = r := by rfl) (hs : c.sAt 0 = s := by rfl) (ht : c.tAt 0 = t := by rfl)
    (hβ : 0 < β := by norm_num) (hβ₁ : 0 < β₁ := by norm_num) (hr₁ : 1 < r := by norm_num)
    (hab : β₁ * b = β * a := by norm_num) (hs₁ : s₁ ≤ 1 := by norm_num)
    (hz : MultChainCertificate.zQ s₁ t₁ < 1 := by decide +kernel)
    (hwin : r ^ a * MultChainCertificate.zQ s₁ t₁ ^ b <
      (1 - MultChainCertificate.zQ s₁ t₁) ^ b := by decide +kernel) :
    Leaderboard.Record.TwoSeeded spectrum n₁ r β n₀ s t n₁ β₁ s₁ t₁ := by
  refine ⟨⟨hβ, hr₁⟩, fun hseed ⟨hbs, hbt⟩ L hL hLe ↦ ?_⟩
  by_cases hL₀ : n₀ ≤ L
  · exact (seeded_of_mult_chain spectrum (fun β hβ ↦ (hZ β hβ).mono hn) c hc
      (fun L' hL' hL'e ↦ hmult L' (le_trans hn hL') hL'e) (by omega) hn₀e
      hr hs ht hβ hr₁).2 hseed L hL₀ hLe
  · have hP := thermalPurity_ge_of_window spectrum hZ le_rfl hn₁e (by omega)
      (by exact_mod_cast hβ₁) (by exact_mod_cast hs₁) hbs hbt hL (by omega) hLe
    have hz_eq : ((MultChainCertificate.zQ s₁ t₁ : ℚ) : ℝ) = couplingDefect (s₁ : ℝ) (t₁ : ℝ) := by
      simp only [MultChainCertificate.zQ, couplingDefect]; push_cast; ring
    rw [← hz_eq] at hP
    refine gapGT_of_thermalPurity spectrum L (by exact_mod_cast hβ₁) (by exact_mod_cast hz) hP
      (exp_mul_lt_of_pow (by exact_mod_cast (zero_lt_one.trans hr₁)) (by exact_mod_cast hβ)
        (by exact_mod_cast hab) (by exact_mod_cast hz)
        (by exact_mod_cast hwin))

end Leaderboard.TripletFirst
