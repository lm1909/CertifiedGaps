/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import Leaderboard.TwoDim.SquareTFIMBounds44Aux

/-!
# Symbolic analytic upper bound on `Z g 4 4 β` (`65,536` states)

This module proves `Z_44_le_analytic`, the purely symbolic (zero-enumeration) upper bound on the
`4 × 4` partition function `Z g 4 4 β` of the square-lattice TFIM, building on the combinatorial
helpers in `Leaderboard.TwoDim.SquareTFIMBounds44Aux`.
-/

open Matrix CertifiedGaps CertifiedGaps.Spectral Leaderboard.TwoDim.SquareTFIM

set_option Elab.async false

namespace Leaderboard.TwoDim.SquareTFIMBounds

private theorem ell44_le_k1 {g γ₂ γ₄ η : ℝ} {σ : Cfg44} (h0 : σ ≠ zero44) (hE : σ ∉ E32)
    (hno0 : ∀ b : Bond 4 4, flipB b σ ≠ zero44) (hk : hamming44 σ = 1) :
    ell44 g γ₂ γ₄ η σ ≤ -g * (16 - 2 * (1 : ℝ)) -
      ∑ b : Bond 4 4, classWeight γ₂ γ₄ η (cls44 σ) (cls44 (flipB b σ)) := by
  have hcls2 : cls44 σ = 2 := by simp [cls44, h0, hE, hk]
  have hℓ2 : ell44 g γ₂ γ₄ η σ = -14 * g - 4 - 28 * η := by simp [ell44, h0, hE, hk]
  rw [hℓ2, hcls2]
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (show (supp44 σ).card = 1 from hk)
  have hsum_eq : (∑ b : Bond 4 4, classWeight γ₂ γ₄ η 2 (cls44 (flipB b σ))) = 4 + 28 * η := by
    have hterm : ∀ b : Bond 4 4, classWeight γ₂ γ₄ η 2 (cls44 (flipB b σ)) =
        if p ∈ bondEnds44 b then (1 : ℝ) else η := fun b ↦ by
      have hham := hamming44_flipB_eq b σ
      rw [hk, hp] at hham
      by_cases hmem : p ∈ bondEnds44 b
      · have hinter : ({p} ∩ bondEnds44 b).card = 1 := by
          rw [Finset.singleton_inter_of_mem hmem, Finset.card_singleton]
        have hham' : hamming44 (flipB b σ) = 1 := by omega
        have hnotE : flipB b σ ∉ E32 := fun h ↦ by have := hamming44_of_mem_E32 h; omega
        have hcls' : cls44 (flipB b σ) = 2 := by simp [cls44, hno0 b, hnotE, hham']
        simp [hmem, hcls', classWeight]
      · have hinter : ({p} ∩ bondEnds44 b).card = 0 := by
          rw [Finset.singleton_inter_of_notMem hmem, Finset.card_empty]
        have hham' : hamming44 (flipB b σ) = 3 := by omega
        have hnotE : flipB b σ ∉ E32 := fun h ↦ by have := hamming44_of_mem_E32 h; omega
        have hcls' : cls44 (flipB b σ) = 4 := by simp [cls44, hno0 b, hnotE, hham']
        simp [hmem, hcls', classWeight]
    simp_rw [hterm]
    have hsp : ∑ b : Bond 4 4, (if p ∈ bondEnds44 b then (1 : ℝ) else η) =
        (((Finset.univ : Finset (Bond 4 4)).filter fun b ↦ p ∈ bondEnds44 b).card : ℝ) * 1 +
        (((Finset.univ : Finset (Bond 4 4)).filter fun b ↦ p ∉ bondEnds44 b).card : ℝ) * η := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hcompl :
        ((Finset.univ : Finset (Bond 4 4)).filter fun b ↦ p ∉ bondEnds44 b).card = 28 := by
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Bond 4 4))) (fun b ↦ p ∈ bondEnds44 b)
      rw [card_bonds_containing p, card_bond44] at hadd; omega
    rw [hsp, card_bonds_containing p, hcompl]; norm_num
  rw [hsum_eq]; norm_num; linarith

private theorem ell44_le_k2 {g γ₂ γ₄ η : ℝ} (hγ₂ : 0 < γ₂) (hγ₂1 : γ₂ ≤ 1)
    {σ : Cfg44} (h0 : σ ≠ zero44) (hE : σ ∉ E32)
    (hno0 : ∀ b : Bond 4 4, flipB b σ ≠ zero44) (hk : hamming44 σ = 2) :
    ell44 g γ₂ γ₄ η σ ≤ -g * (16 - 2 * (2 : ℝ)) -
      ∑ b : Bond 4 4, classWeight γ₂ γ₄ η (cls44 σ) (cls44 (flipB b σ)) := by
  have hcls3 : cls44 σ = 3 := by simp [cls44, h0, hE, hk]
  have hℓ3 : ell44 g γ₂ γ₄ η σ = -12 * g - 8 / γ₂ - 24 := by simp [ell44, h0, hE, hk]
  rw [hℓ3, hcls3]
  have hinv : (1 : ℝ) ≤ γ₂⁻¹ := (one_le_inv₀ hγ₂).2 hγ₂1
  have hterm : ∀ b : Bond 4 4, classWeight γ₂ γ₄ η 3 (cls44 (flipB b σ)) ≤
      1 + if ¬Disjoint (bondEnds44 b) (supp44 σ) then γ₂⁻¹ - 1 else 0 := fun b ↦ by
    by_cases h1 : cls44 (flipB b σ) = 1
    · rw [h1]; simp only [classWeight, Fin.isValue, Fin.reduceEq, and_self, ↓reduceIte]
      have hham' : hamming44 (flipB b σ) = 2 := by
        have : flipB b σ ∈ E32 := by
          by_contra hnE; simp [cls44, hno0 b, hnE] at h1
          split at h1 <;> simp at h1
        exact hamming44_of_mem_E32 this
      have hham := hamming44_flipB_eq b σ
      rw [hk, hham'] at hham
      have hnd : ¬Disjoint (bondEnds44 b) (supp44 σ) := by
        intro hd
        have hi : (supp44 σ ∩ bondEnds44 b).card = 0 := by
          rw [Finset.card_eq_zero, Finset.inter_comm]
          exact Finset.disjoint_iff_inter_eq_empty.1 hd
        omega
      simp [hnd]
    · have hcw : classWeight γ₂ γ₄ η 3 (cls44 (flipB b σ)) = 1 := by
        generalize hcn : cls44 (flipB b σ) = cn at h1 ⊢
        fin_cases cn
        · simp [classWeight]
        · exact (h1 rfl).elim
        all_goals simp [classWeight]
      rw [hcw]; split_ifs <;> linarith
  have hsum_le : (∑ b : Bond 4 4, classWeight γ₂ γ₄ η 3 (cls44 (flipB b σ))) ≤ 8 / γ₂ + 24 := by
    refine (Finset.sum_le_sum fun b _ ↦ hterm b).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, card_bond44, nsmul_eq_mul, mul_one,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (((Finset.univ : Finset (Bond 4 4)).filter
        fun b ↦ ¬Disjoint (bondEnds44 b) (supp44 σ)).card : ℝ) ≤ 8 := by
      have h1 := card_bonds_inter_le (supp44 σ)
      have h2 : (supp44 σ).card = 2 := hk
      rw [h2] at h1; exact_mod_cast h1
    rw [div_eq_mul_inv]; norm_num; nlinarith only [hcard, hinv]
  norm_num; linarith

private theorem ell44_le_k3 {g γ₂ γ₄ η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {σ : Cfg44} (h0 : σ ≠ zero44) (hE : σ ∉ E32)
    (hno0 : ∀ b : Bond 4 4, flipB b σ ≠ zero44) (hk : hamming44 σ = 3) :
    ell44 g γ₂ γ₄ η σ ≤ -g * (16 - 2 * (3 : ℝ)) -
      ∑ b : Bond 4 4, classWeight γ₂ γ₄ η (cls44 σ) (cls44 (flipB b σ)) := by
  have hcls4 : cls44 σ = 4 := by simp [cls44, h0, hE, hk]
  have hℓ4 : ell44 g γ₂ γ₄ η σ = -10 * g - 3 / η - 29 := by simp [ell44, h0, hE, hk]
  rw [hℓ4, hcls4]
  have hinv : (1 : ℝ) ≤ η⁻¹ := (one_le_inv₀ hη).2 hη1
  have hterm : ∀ b : Bond 4 4, classWeight γ₂ γ₄ η 4 (cls44 (flipB b σ)) ≤
      1 + if bondEnds44 b ⊆ supp44 σ then η⁻¹ - 1 else 0 := fun b ↦ by
    by_cases h2 : cls44 (flipB b σ) = 2
    · rw [h2]; simp only [classWeight, Fin.isValue, Fin.reduceEq, and_self, ↓reduceIte]
      have hham' : hamming44 (flipB b σ) = 1 := by
        have hnE : flipB b σ ∉ E32 := fun h ↦ by simp [cls44, hno0 b, h] at h2
        simp only [cls44, hno0 b, hnE, ↓reduceIte] at h2
        split at h2 <;> simp_all
      have hham := hamming44_flipB_eq b σ
      rw [hk, hham'] at hham
      have hsub : bondEnds44 b ⊆ supp44 σ := by
        have heq : (supp44 σ ∩ bondEnds44 b).card = (bondEnds44 b).card := by
          rw [bondEnds44_card]; omega
        have := Finset.eq_of_subset_of_card_le Finset.inter_subset_right heq.ge
        rw [← this]; exact Finset.inter_subset_left
      simp [hsub]
    · have hcw : classWeight γ₂ γ₄ η 4 (cls44 (flipB b σ)) = 1 := by
        generalize hcn : cls44 (flipB b σ) = cn at h2 ⊢
        fin_cases cn
        · simp [classWeight]
        · simp [classWeight]
        · exact (h2 rfl).elim
        all_goals simp [classWeight]
      rw [hcw]; split_ifs <;> linarith
  have hsum_le : (∑ b : Bond 4 4, classWeight γ₂ γ₄ η 4 (cls44 (flipB b σ))) ≤ 3 / η + 29 := by
    refine (Finset.sum_le_sum fun b _ ↦ hterm b).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, card_bond44, nsmul_eq_mul, mul_one,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (((Finset.univ : Finset (Bond 4 4)).filter
        fun b ↦ bondEnds44 b ⊆ supp44 σ).card : ℝ) ≤ 3 := by
      have h1 := card_bonds_subset_le (supp44 σ)
      have h2 : (supp44 σ).card = 3 := hk
      rw [h2] at h1; exact_mod_cast h1
    rw [div_eq_mul_inv]; norm_num; nlinarith only [hcard, hinv]
  norm_num; linarith

private theorem ell44_le_k4 {g γ₂ γ₄ η : ℝ} (hγ₄ : 0 < γ₄) (hγ₄1 : γ₄ ≤ 1)
    {σ : Cfg44} (h0 : σ ≠ zero44) (hE : σ ∉ E32)
    (hno0 : ∀ b : Bond 4 4, flipB b σ ≠ zero44) (hk : hamming44 σ = 4) :
    ell44 g γ₂ γ₄ η σ ≤ -g * (16 - 2 * (4 : ℝ)) -
      ∑ b : Bond 4 4, classWeight γ₂ γ₄ η (cls44 σ) (cls44 (flipB b σ)) := by
  have hcls5 : cls44 σ = 5 := by simp [cls44, h0, hE, hk]
  have hℓ5 : ell44 g γ₂ γ₄ η σ = -8 * g - 6 / γ₄ - 26 := by simp [ell44, h0, hE, hk]
  rw [hℓ5, hcls5]
  have hinv : (1 : ℝ) ≤ γ₄⁻¹ := (one_le_inv₀ hγ₄).2 hγ₄1
  have hterm : ∀ b : Bond 4 4, classWeight γ₂ γ₄ η 5 (cls44 (flipB b σ)) ≤
      1 + if bondEnds44 b ⊆ supp44 σ then γ₄⁻¹ - 1 else 0 := fun b ↦ by
    by_cases h1 : cls44 (flipB b σ) = 1
    · rw [h1]; simp only [classWeight, Fin.isValue, Fin.reduceEq, and_self, false_and,
        ↓reduceIte]
      have hham' : hamming44 (flipB b σ) = 2 := by
        have : flipB b σ ∈ E32 := by
          by_contra hnE; simp [cls44, hno0 b, hnE] at h1
          split at h1 <;> simp at h1
        exact hamming44_of_mem_E32 this
      have hham := hamming44_flipB_eq b σ
      rw [hk, hham'] at hham
      have hsub : bondEnds44 b ⊆ supp44 σ := by
        have heq : (supp44 σ ∩ bondEnds44 b).card = (bondEnds44 b).card := by
          rw [bondEnds44_card]; omega
        have := Finset.eq_of_subset_of_card_le Finset.inter_subset_right heq.ge
        rw [← this]; exact Finset.inter_subset_left
      simp [hsub]
    · have hcw : classWeight γ₂ γ₄ η 5 (cls44 (flipB b σ)) = 1 := by
        generalize hcn : cls44 (flipB b σ) = cn at h1 ⊢
        fin_cases cn
        · simp [classWeight]
        · exact (h1 rfl).elim
        all_goals simp [classWeight]
      rw [hcw]; split_ifs <;> linarith
  have hsum_le : (∑ b : Bond 4 4, classWeight γ₂ γ₄ η 5 (cls44 (flipB b σ))) ≤ 6 / γ₄ + 26 := by
    refine (Finset.sum_le_sum fun b _ ↦ hterm b).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, card_bond44, nsmul_eq_mul, mul_one,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (((Finset.univ : Finset (Bond 4 4)).filter
        fun b ↦ bondEnds44 b ⊆ supp44 σ).card : ℝ) ≤ 6 := by
      have h1 := card_bonds_subset_le (supp44 σ)
      have h2 : (supp44 σ).card = 4 := hk
      rw [h2] at h1; exact_mod_cast h1
    rw [div_eq_mul_inv]; norm_num; nlinarith only [hcard, hinv]
  norm_num; linarith

private theorem ell44_le {g γ₂ γ₄ η : ℝ} (hg : 0 < g)
    (hγ₂ : 0 < γ₂) (hγ₂1 : γ₂ ≤ 1) (hγ₄ : 0 < γ₄) (hγ₄1 : γ₄ ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1) (σ : Cfg44) :
    ell44 g γ₂ γ₄ η σ ≤ -g * (zSum2D σ : ℝ) -
      if σ = zero44 then 0 else
        ∑ b : Bond 4 4, if flipB b σ = zero44 then 0 else
          classWeight γ₂ γ₄ η (cls44 σ) (cls44 (flipB b σ)) := by
  rw [zSum2D_44]
  by_cases h0 : σ = zero44
  · subst h0
    have hh0 : hamming44 zero44 = 0 := (hamming44_eq_zero_iff zero44).2 rfl
    simp only [ell44, ↓reduceIte, hh0]; norm_num; linarith
  · rw [ite_eq_right h0]
    have hne0 : hamming44 σ ≠ 0 := fun h ↦ h0 ((hamming44_eq_zero_iff σ).1 h)
    by_cases hE : σ ∈ E32
    · exact ell44_le_E32 h0 hE
    · have hno0 : ∀ b : Bond 4 4, flipB b σ ≠ zero44 := fun b h ↦ by
        have h1 : σ = flipB b zero44 := by rw [← h, flipB_involutive (by decide) (by decide)]
        exact hE (Finset.mem_image.2 ⟨b, Finset.mem_univ _, h1.symm⟩)
      simp only [hno0, ↓reduceIte]
      have hcw6 : ∀ c : Fin 7, classWeight γ₂ γ₄ η 6 c = 1 := fun c ↦ by
        fin_cases c <;> simp [classWeight]
      generalize hk : hamming44 σ = k at hne0 ⊢
      match k with
      | 0 => exact (hne0 rfl).elim
      | 1 => simpa using ell44_le_k1 h0 hE hno0 hk
      | 2 => simpa using ell44_le_k2 hγ₂ hγ₂1 h0 hE hno0 hk
      | 3 => simpa using ell44_le_k3 hη hη1 h0 hE hno0 hk
      | 4 => simpa using ell44_le_k4 hγ₄ hγ₄1 h0 hE hno0 hk
      | 5 =>
        have hcls6 : cls44 σ = 6 := by simp [cls44, h0, hE, hk]
        have hℓ6 : ell44 g γ₂ γ₄ η σ = -6 * g - 32 := by simp [ell44, h0, hE, hk]
        rw [hℓ6, hcls6]; simp_rw [hcw6, Finset.sum_const, card_bond44, nsmul_eq_mul, mul_one]
        norm_num; linarith
      | 6 =>
        have hcls6 : cls44 σ = 6 := by simp [cls44, h0, hE, hk]
        have hℓ6 : ell44 g γ₂ γ₄ η σ = -4 * g - 32 := by simp [ell44, h0, hE, hk]
        rw [hℓ6, hcls6]; simp_rw [hcw6, Finset.sum_const, card_bond44, nsmul_eq_mul, mul_one]
        norm_num; linarith
      | k' + 7 =>
        have hcls6 : cls44 σ = 6 := by simp [cls44, h0, hE, hk]
        have hℓ6 : ell44 g γ₂ γ₄ η σ = -2 * g - 32 := by simp [ell44, h0, hE, hk]
        rw [hℓ6, hcls6]; simp_rw [hcw6, Finset.sum_const, card_bond44, nsmul_eq_mul, mul_one]
        have hk' : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg k'
        push_cast; nlinarith only [hg, hk']

private noncomputable def val44 (g γ₂ γ₄ η : ℝ) (c : Fin 8) : ℝ :=
  match c with
  | 0 => -12 * g - (6 * γ₂ + 25 * γ₄)
  | 1 => -14 * g - 4 - 28 * η
  | 2 => -12 * g - 8 / γ₂ - 24
  | 3 => -10 * g - 3 / η - 29
  | 4 => -8 * g - 6 / γ₄ - 26
  | 5 => -6 * g - 32
  | 6 => -4 * g - 32
  | 7 => -2 * g - 32

private theorem ell44_eq_val44 {g γ₂ γ₄ η : ℝ} {σ : Cfg44} (hne : σ ≠ zero44) :
    ell44 g γ₂ γ₄ η σ = val44 g γ₂ γ₄ η (bin44 σ) := by
  simp only [ell44, bin44, hne, ↓reduceIte]
  by_cases hE : σ ∈ E32
  · simp [hE, val44]
  · simp only [hE, ↓reduceIte]
    generalize hamming44 σ = k
    match k with
    | 1 | 2 | 3 | 4 | 5 | 6 => rfl
    | 0 | _ + 7 => rfl

private theorem ell44_ge_low {g γ₂ γ₄ η δ : ℝ} (hδ : 0 ≤ δ)
    (hh32 : 0 < 4 * g - (6 * γ₂ + 25 * γ₄))
    (hh1 : 0 < 2 * g - 4 - 28 * η)
    (hh2o : 0 < 4 * g - 8 / γ₂ - 24)
    (hh3 : 0 < 6 * g - 3 / η - 29)
    (hh4 : 0 < 8 * g - 6 / γ₄ - 26)
    (hh5 : 0 < 10 * g - 32)
    {σ : Cfg44} (hne : σ ≠ zero44) :
    -16 * g - δ ≤ ell44 g γ₂ γ₄ η σ := by
  rw [ell44_eq_val44 hne]
  generalize bin44 σ = c
  fin_cases c <;> simp only [val44] <;>
    linarith only [hδ, hh32, hh1, hh2o, hh3, hh4, hh5]

private theorem sum_exp_val44_aux (S : Finset Cfg44) (g β γ₂ γ₄ η : ℝ)
    (hcard : ∀ c : Fin 8, (S.filter fun σ ↦ bin44 σ = c).card =
      ![32, 16, 88, 560, 1820, 4368, 8008, 50643] c) :
    ∑ σ ∈ S, Real.exp (-(β * val44 g γ₂ γ₄ η (bin44 σ))) =
      32 * Real.exp (-(β * (-12 * g - (6 * γ₂ + 25 * γ₄)))) +
      16 * Real.exp (-(β * (-14 * g - 4 - 28 * η))) +
      88 * Real.exp (-(β * (-12 * g - 8 / γ₂ - 24))) +
      560 * Real.exp (-(β * (-10 * g - 3 / η - 29))) +
      1820 * Real.exp (-(β * (-8 * g - 6 / γ₄ - 26))) +
      4368 * Real.exp (-(β * (-6 * g - 32))) +
      8008 * Real.exp (-(β * (-4 * g - 32))) +
      50643 * Real.exp (-(β * (-2 * g - 32))) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := bin44) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  have hterm : ∀ c : Fin 8,
      ∑ σ ∈ S.filter (fun σ ↦ bin44 σ = c),
        Real.exp (-(β * val44 g γ₂ γ₄ η (bin44 σ))) =
      ((S.filter (fun σ ↦ bin44 σ = c)).card : ℝ) *
        Real.exp (-(β * val44 g γ₂ γ₄ η c)) := fun c ↦ by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.1 hσ).2]
  simp_rw [hterm, hcard, Fin.sum_univ_eight]
  simp only [val44, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

private theorem sum_exp_ell44 (g β γ₂ γ₄ η : ℝ) :
    ∑ σ ∈ Finset.univ.erase zero44, Real.exp (-(β * ell44 g γ₂ γ₄ η σ)) =
      32 * Real.exp (-(β * (-12 * g - (6 * γ₂ + 25 * γ₄)))) +
      16 * Real.exp (-(β * (-14 * g - 4 - 28 * η))) +
      88 * Real.exp (-(β * (-12 * g - 8 / γ₂ - 24))) +
      560 * Real.exp (-(β * (-10 * g - 3 / η - 29))) +
      1820 * Real.exp (-(β * (-8 * g - 6 / γ₄ - 26))) +
      4368 * Real.exp (-(β * (-6 * g - 32))) +
      8008 * Real.exp (-(β * (-4 * g - 32))) +
      50643 * Real.exp (-(β * (-2 * g - 32))) := by
  rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [ell44_eq_val44 (Finset.mem_erase.1 hσ).1]]
  exact sum_exp_val44_aux (Finset.univ.erase zero44) g β γ₂ γ₄ η card_bin44

/-- **Symbolic analytic upper bound on `Z g 4 4 β`** (all 65,536 states, zero enumeration). -/
theorem Z_44_le_analytic {g β γ₂ γ₄ η : ℝ} (hg : 0 < g) (hβ : 0 ≤ β)
    (hγ₂ : 0 < γ₂) (hγ₂1 : γ₂ ≤ 1) (hγ₄ : 0 < γ₄) (hγ₄1 : γ₄ ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hh32 : 0 < 4 * g - (6 * γ₂ + 25 * γ₄))
    (hh1 : 0 < 2 * g - 4 - 28 * η)
    (hh2o : 0 < 4 * g - 8 / γ₂ - 24)
    (hh3 : 0 < 6 * g - 3 / η - 29)
    (hh4 : 0 < 8 * g - 6 / γ₄ - 26)
    (hh5 : 0 < 10 * g - 32) :
    let sE := 6 * γ₂ + 25 * γ₄
    let δ := 32 / (4 * g - sE)
    Z g 4 4 β ≤ Real.exp (β * (16 * g + δ)) *
      (1 + 32 * Real.exp (-(β * (4 * g - sE))) +
        16 * Real.exp (-(β * (2 * g - 4 - 28 * η))) +
        88 * Real.exp (-(β * (4 * g - 8 / γ₂ - 24))) +
        560 * Real.exp (-(β * (6 * g - 3 / η - 29))) +
        1820 * Real.exp (-(β * (8 * g - 6 / γ₄ - 26))) +
        4368 * Real.exp (-(β * (10 * g - 32))) +
        8008 * Real.exp (-(β * (12 * g - 32))) +
        50643 * Real.exp (-(β * (14 * g - 32)))) := by
  intro sE δ
  have hδ_pos : 0 ≤ δ := by positivity
  let ℓ := ell44 g γ₂ γ₄ η
  have hℓ0 : ℓ zero44 = -16 * g := by simp [ℓ, ell44]
  have hcouple : ∀ x : Cfg44 → ℂ,
      ∑ b : Bond 4 4, (star (x zero44) * x (flipB b zero44)).re =
      ∑ s ∈ E32, (1 : ℝ) * (star (x zero44) * x s).re := fun x ↦ by
    simp only [one_mul, E32]
    exact (Finset.sum_image (f := fun s ↦ (star (x zero44) * x s).re)
      fun b₁ _ b₂ _ h ↦ flipB_zero44_inj h).symm
  have htr := trace_exp_le_of_star_bound ((rowModel 4 g).hamiltonian_isHermitian 4) hβ
    zero44 E32 zero44_not_mem_E32 (fun _ ↦ 1) ℓ hδ_pos
    (fun s hs ↦ by
      have hne : s ≠ zero44 := fun h ↦ zero44_not_mem_E32 (h ▸ hs)
      rw [hℓ0]; simp only [ℓ, ell44, hne, hs, ↓reduceIte]; linarith)
    (by
      have hden : ∀ s ∈ E32, ℓ s - ℓ zero44 = 4 * g - sE := fun s hs ↦ by
        have hne : s ≠ zero44 := fun h ↦ zero44_not_mem_E32 (h ▸ hs)
        rw [hℓ0]; simp only [ℓ, ell44, hne, hs, ↓reduceIte, sE]; ring
      rw [Finset.sum_congr rfl fun s hs ↦ by rw [hden s hs], Finset.sum_const, card_E32,
        nsmul_eq_mul]
      simp only [one_pow, δ]; ring_nf; exact le_rfl)
    (fun σ hne ↦ by
      rw [hℓ0]
      exact ell44_ge_low hδ_pos hh32 hh1 hh2o hh3 hh4 hh5 hne)
    (fun x ↦ by
      have hq := qform_rectHam_ge_of_weights g (by decide) (by decide) zero44
        (fun σ τ ↦ classWeight γ₂ γ₄ η (cls44 σ) (cls44 τ))
        (fun σ τ ↦ classWeight_pos hγ₂ hγ₄ hη _ _)
        (fun σ τ ↦ classWeight_inv _ _) x
      rw [hcouple x] at hq
      change _ ≤ qform ((rowModel 4 g).hamiltonian 4) x at hq
      have hle : ∑ σ : Cfg44, ℓ σ * ‖x σ‖ ^ 2 ≤
          ∑ σ : Cfg44, (-g * (zSum2D σ : ℝ) -
            if σ = zero44 then 0 else ∑ b : Bond 4 4, if flipB b σ = zero44 then 0 else
              classWeight γ₂ γ₄ η (cls44 σ) (cls44 (flipB b σ))) * ‖x σ‖ ^ 2 :=
        Finset.sum_le_sum fun σ _ ↦
          mul_le_mul_of_nonneg_right (ell44_le hg hγ₂ hγ₂1 hγ₄ hγ₄1 hη hη1 σ) (sq_nonneg _)
      linarith)
  rw [Z, RPRing.partitionFunction_eq_sum]
  refine htr.trans ?_
  rw [hℓ0, sum_exp_ell44, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add,
    mul_one]
  have h0eq : Real.exp (-(β * (-16 * g - δ))) = Real.exp (β * (16 * g + δ)) := by
    congr 1; ring
  have hshift : ∀ a : ℝ, Real.exp (-(β * (-16 * g + a))) ≤
      Real.exp (β * (16 * g + δ)) * Real.exp (-(β * a)) := fun a ↦ by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith only [hβ, hδ_pos])
  rw [h0eq]
  have s1 := hshift (4 * g - sE)
  have s2 := hshift (2 * g - 4 - 28 * η)
  have s3 := hshift (4 * g - 8 / γ₂ - 24)
  have s4 := hshift (6 * g - 3 / η - 29)
  have s5 := hshift (8 * g - 6 / γ₄ - 26)
  have s6 := hshift (10 * g - 32)
  have s7 := hshift (12 * g - 32)
  have s8 := hshift (14 * g - 32)
  have e1 : -16 * g + (4 * g - sE) = -12 * g - sE := by ring
  have e2 : -16 * g + (2 * g - 4 - 28 * η) = -14 * g - 4 - 28 * η := by ring
  have e3 : -16 * g + (4 * g - 8 / γ₂ - 24) = -12 * g - 8 / γ₂ - 24 := by ring
  have e4 : -16 * g + (6 * g - 3 / η - 29) = -10 * g - 3 / η - 29 := by ring
  have e5 : -16 * g + (8 * g - 6 / γ₄ - 26) = -8 * g - 6 / γ₄ - 26 := by ring
  have e6 : -16 * g + (10 * g - 32) = -6 * g - 32 := by ring
  have e7 : -16 * g + (12 * g - 32) = -4 * g - 32 := by ring
  have e8 : -16 * g + (14 * g - 32) = -2 * g - 32 := by ring
  rw [e1] at s1; rw [e2] at s2; rw [e3] at s3; rw [e4] at s4
  rw [e5] at s5; rw [e6] at s6; rw [e7] at s7; rw [e8] at s8
  linarith only [s1, s2, s3, s4, s5, s6, s7, s8]

end Leaderboard.TwoDim.SquareTFIMBounds
