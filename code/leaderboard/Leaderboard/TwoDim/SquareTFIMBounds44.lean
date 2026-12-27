/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import Leaderboard.TwoDim.SquareTFIMBounds

/-!
# Symbolic analytic upper bound on `Z g 4 4 β` (`65,536` states)

This module proves `Z_44_le_analytic`, the purely symbolic (zero-enumeration) upper bound on the
`4 × 4` partition function `Z g 4 4 β` of the square-lattice TFIM, split out from
`Leaderboard.TwoDim.SquareTFIMBounds` to keep per-module compilation memory low.
-/

open Matrix CertifiedGaps CertifiedGaps.Spectral Leaderboard.TwoDim.SquareTFIM

set_option Elab.async false

namespace Leaderboard.TwoDim.SquareTFIMBounds

/-! ### Part 3: Symbolic analytic upper bound on `Z g 4 4 β` (`65,536` states) -/

/-- 7-class label on `Cfg44`:
`0`: `k=0` (1), `1`: `E₃₂` (32), `2`: `k=1` (16), `3`: `k=2\E₃₂` (88),
`4`: `k=3` (560), `5`: `k=4` (1820), `6`: `k≥5` (63019). -/
def cls44 (σ : Cfg44) : Fin 7 :=
  if σ = zero44 then 0
  else if σ ∈ E32 then 1
  else match hamming44 σ with
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | _ => 6

private def prev4 (x : Fin 4) : Fin 4 := ⟨(x.val + 3) % 4, Nat.mod_lt _ (by decide)⟩

private theorem eq_next4_iff (x y : Fin 4) : y = next4 x ↔ x = prev4 y := by
  fin_cases x <;> fin_cases y <;> decide

private theorem prev4_ne (x : Fin 4) : prev4 x ≠ x := by
  fin_cases x <;> decide

private theorem next4_ne (x : Fin 4) : next4 x ≠ x := by
  fin_cases x <;> decide

private theorem card_bond44 : (Finset.univ : Finset (Bond 4 4)).card = 32 := by
  simp [Bond, Fintype.card_prod]

/-- Number of `4 × 4` bonds containing a given site `p` is 4. -/
private theorem card_bonds_containing (p : Fin 4 × Fin 4) :
    ((Finset.univ : Finset (Bond 4 4)).filter fun b ↦ p ∈ bondEnds44 b).card = 4 := by
  rcases p with ⟨i, j⟩
  have hset : ((Finset.univ : Finset (Bond 4 4)).filter fun b ↦ (i, j) ∈ bondEnds44 b) =
      {(false, i, j), (false, prev4 i, j), (true, i, j), (true, i, prev4 j)} := by
    ext ⟨d, x, y⟩
    rw [Finset.mem_filter]
    cases d <;>
      simp only [Finset.mem_univ, true_and, bondEnds44, Bool.false_eq_true, ↓reduceIte,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, eq_next4_iff,
        Bool.true_eq_false, false_and, or_false, false_or, true_and] <;>
      (constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [h1, h2])
  rw [hset]
  have h1 : (false, i, j) ∉ ({(false, prev4 i, j), (true, i, j),
      (true, i, prev4 j)} : Finset (Bond 4 4)) := by
    simp [(prev4_ne i).symm]
  have h2 : (false, prev4 i, j) ∉ ({(true, i, j), (true, i, prev4 j)} : Finset (Bond 4 4)) := by
    simp
  have h3 : (true, i, j) ∉ ({(true, i, prev4 j)} : Finset (Bond 4 4)) := by
    simp [(prev4_ne j).symm]
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]

/-- Number of bonds `b` with `bondEnds44 b ⊆ s` is at most `s.card.choose 2`. -/
private theorem card_bonds_subset_le (s : Finset (Fin 4 × Fin 4)) :
    ((Finset.univ : Finset (Bond 4 4)).filter fun b ↦ bondEnds44 b ⊆ s).card ≤
      Nat.choose s.card 2 := by
  have hsub : ((Finset.univ : Finset (Bond 4 4)).filter fun b ↦ bondEnds44 b ⊆ s).image
      bondEnds44 ⊆ s.powersetCard 2 := by
    intro t ht
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ht
    exact Finset.mem_powersetCard.2 ⟨(Finset.mem_filter.1 hb).2, bondEnds44_card b⟩
  calc ((Finset.univ : Finset (Bond 4 4)).filter fun b ↦ bondEnds44 b ⊆ s).card
      = (((Finset.univ : Finset (Bond 4 4)).filter fun b ↦ bondEnds44 b ⊆ s).image
          bondEnds44).card := (Finset.card_image_of_injective _ bondEnds44_inj).symm
    _ ≤ (s.powersetCard 2).card := Finset.card_le_card hsub
    _ = Nat.choose s.card 2 := Finset.card_powersetCard 2 s

/-- Number of bonds `b` meeting `s` is at most `4 * s.card`. -/
private theorem card_bonds_inter_le (s : Finset (Fin 4 × Fin 4)) :
    ((Finset.univ : Finset (Bond 4 4)).filter fun b ↦ ¬Disjoint (bondEnds44 b) s).card ≤
      4 * s.card := by
  have hsub : ((Finset.univ : Finset (Bond 4 4)).filter fun b ↦ ¬Disjoint (bondEnds44 b) s) ⊆
      s.biUnion (fun p ↦ (Finset.univ : Finset (Bond 4 4)).filter fun b ↦ p ∈ bondEnds44 b) := by
    intro b hb
    obtain ⟨p, hp1, hp2⟩ := Finset.not_disjoint_iff.1 (Finset.mem_filter.1 hb).2
    exact Finset.mem_biUnion.2 ⟨p, hp2, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp1⟩⟩
  calc _ ≤ (s.biUnion fun p ↦ (Finset.univ : Finset (Bond 4 4)).filter
          fun b ↦ p ∈ bondEnds44 b).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ s, ((Finset.univ : Finset (Bond 4 4)).filter fun b ↦ p ∈ bondEnds44 b).card :=
        Finset.card_biUnion_le
    _ = ∑ _p ∈ s, 4 := Finset.sum_congr rfl fun p _ ↦ card_bonds_containing p
    _ = 4 * s.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Cardinality of `symmDiff s t` when `t.card = 2`. -/
private theorem card_symmDiff_two (s t : Finset (Fin 4 × Fin 4)) (ht : t.card = 2) :
    (symmDiff s t).card + 2 * (s ∩ t).card = s.card + 2 := by
  have h1 := Finset.card_sdiff_add_card_inter s t
  have h2 := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm] at h2
  have hdisj : Disjoint (s \ t) (t \ s) := disjoint_sdiff_sdiff
  have hunion : symmDiff s t = (s \ t) ∪ (t \ s) := rfl
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  omega

private theorem hamming44_flipB_eq (b : Bond 4 4) (σ : Cfg44) :
    hamming44 (flipB b σ) + 2 * (supp44 σ ∩ bondEnds44 b).card = hamming44 σ + 2 := by
  rw [hamming44, supp44_flipB, hamming44]
  exact card_symmDiff_two (supp44 σ) (bondEnds44 b) (bondEnds44_card b)

/-- For any fixed bond `b₀`, exactly 6 bonds share 1 endpoint with `b₀` and 25 are disjoint. -/
private theorem bond_overlap_counts (b₀ : Bond 4 4) :
    ((Finset.univ : Finset (Bond 4 4)).filter fun b ↦
      (bondEnds44 b₀ ∩ bondEnds44 b).card = 1).card = 6 ∧
    ((Finset.univ : Finset (Bond 4 4)).filter fun b ↦
      (bondEnds44 b₀ ∩ bondEnds44 b).card = 0).card = 25 := by
  have hpq : ∃ p q : Fin 4 × Fin 4, p ≠ q ∧ bondEnds44 b₀ = {p, q} := by
    rcases b₀ with ⟨_ | _, x, y⟩
    · exact ⟨(x, y), (next4 x, y), by simp [(next4_ne x).symm], by simp [bondEnds44]⟩
    · exact ⟨(x, y), (x, next4 y), by simp [(next4_ne y).symm], by simp [bondEnds44]⟩
  rcases hpq with ⟨p, q, _, hb0⟩
  let A : Finset (Bond 4 4) :=
    ((Finset.univ : Finset (Bond 4 4)).filter fun b ↦ p ∈ bondEnds44 b).erase b₀
  let B : Finset (Bond 4 4) :=
    ((Finset.univ : Finset (Bond 4 4)).filter fun b ↦ q ∈ bondEnds44 b).erase b₀
  have hA_card : A.card = 3 := by
    have hm : b₀ ∈ (Finset.univ : Finset (Bond 4 4)).filter fun b ↦ p ∈ bondEnds44 b :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [hb0]⟩
    rw [Finset.card_erase_of_mem hm, card_bonds_containing p]
  have hB_card : B.card = 3 := by
    have hm : b₀ ∈ (Finset.univ : Finset (Bond 4 4)).filter fun b ↦ q ∈ bondEnds44 b :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [hb0]⟩
    rw [Finset.card_erase_of_mem hm, card_bonds_containing q]
  have hboth : ∀ b : Bond 4 4, p ∈ bondEnds44 b → q ∈ bondEnds44 b → b = b₀ := fun b hp hq ↦ by
    have hsub : bondEnds44 b₀ ⊆ bondEnds44 b := by
      rw [hb0]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have heq : bondEnds44 b₀ = bondEnds44 b :=
      Finset.eq_of_subset_of_card_le hsub (by rw [bondEnds44_card, bondEnds44_card])
    exact (bondEnds44_inj heq).symm
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro b hA hB
    have hne : b ≠ b₀ := (Finset.mem_erase.1 hA).1
    have hp : p ∈ bondEnds44 b := (Finset.mem_filter.1 (Finset.mem_erase.1 hA).2).2
    have hq : q ∈ bondEnds44 b := (Finset.mem_filter.1 (Finset.mem_erase.1 hB).2).2
    exact hne (hboth b hp hq)
  have hAB_card : (A ∪ B).card = 6 := by
    rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card]
  have hS1 : ((Finset.univ : Finset (Bond 4 4)).filter fun b ↦
      (bondEnds44 b₀ ∩ bondEnds44 b).card = 1) = A ∪ B := by
    ext b
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_erase, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    by_cases hbb : b = b₀
    · subst hbb; simp [Finset.inter_self, bondEnds44_card]
    · constructor
      · intro hc
        obtain ⟨z, hz⟩ := Finset.card_pos.1 (by omega : 0 < (bondEnds44 b₀ ∩ bondEnds44 b).card)
        have hz1 : z ∈ bondEnds44 b₀ := (Finset.mem_inter.1 hz).1
        have hz2 : z ∈ bondEnds44 b := (Finset.mem_inter.1 hz).2
        rw [hb0, Finset.mem_insert, Finset.mem_singleton] at hz1
        rcases hz1 with rfl | rfl
        · exact Or.inl ⟨hbb, hz2⟩
        · exact Or.inr ⟨hbb, hz2⟩
      · rintro (⟨-, hp⟩ | ⟨-, hq⟩)
        · have hnq : q ∉ bondEnds44 b := fun hq ↦ hbb (hboth b hp hq)
          have hinter : bondEnds44 b₀ ∩ bondEnds44 b = {p} := by
            ext z; rw [Finset.mem_inter, hb0, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hz⟩
              · rfl
              · exact (hnq hz).elim
            · rintro rfl; exact ⟨Or.inl rfl, hp⟩
          rw [hinter, Finset.card_singleton]
        · have hnp : p ∉ bondEnds44 b := fun hp ↦ hbb (hboth b hp hq)
          have hinter : bondEnds44 b₀ ∩ bondEnds44 b = {q} := by
            ext z; rw [Finset.mem_inter, hb0, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hz⟩
              · exact (hnp hz).elim
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, hq⟩
          rw [hinter, Finset.card_singleton]
  have hS0 : ((Finset.univ : Finset (Bond 4 4)).filter fun b ↦
      (bondEnds44 b₀ ∩ bondEnds44 b).card = 0) = Finset.univ \ insert b₀ (A ∪ B) := by
    ext b
    rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union,
      Finset.mem_erase, Finset.mem_erase, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
      Finset.mem_inter, hb0, Finset.mem_insert, Finset.mem_singleton]
    by_cases hbb : b = b₀
    · subst hbb
      simp only [true_or, not_true_eq_false, iff_false]
      intro h; exact h p ⟨Or.inl rfl, Or.inl rfl⟩
    · simp only [hbb, false_or, ne_eq, not_false_eq_true, true_and, not_or]
      constructor
      · intro h; exact ⟨fun hp ↦ h p ⟨Or.inl rfl, hp⟩, fun hq ↦ h q ⟨Or.inr rfl, hq⟩⟩
      · rintro ⟨hnp, hnq⟩ z ⟨rfl | rfl, hz⟩
        · exact hnp hz
        · exact hnq hz
  have hb0_not : b₀ ∉ A ∪ B := by simp [A, B]
  refine ⟨by rw [hS1, hAB_card], ?_⟩
  rw [hS0, Finset.card_sdiff_of_subset (Finset.subset_univ _), card_bond44,
    Finset.card_insert_of_notMem hb0_not, hAB_card]

/-- 8-bin label on excited `Cfg44` states for cardinality grouping. -/
private def bin44 (σ : Cfg44) : Fin 8 :=
  if σ ∈ E32 then 0
  else match hamming44 σ with
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 6
  | _ => 7

private theorem hamming44_eq_zero_iff (σ : Cfg44) : hamming44 σ = 0 ↔ σ = zero44 := by
  constructor
  · intro h
    have hs : supp44 σ = ∅ := Finset.card_eq_zero.1 h
    exact supp44Equiv.injective (by simp [supp44Equiv, hs, supp44_zero44])
  · rintro rfl; rw [hamming44, supp44_zero44, Finset.card_empty]

private theorem card_bin44_0 :
    ((Finset.univ.erase zero44).filter fun σ ↦ bin44 σ = 0).card = 32 := by
  have hf : (Finset.univ.erase zero44).filter (fun σ ↦ bin44 σ = 0) = E32 := by
    ext σ; rw [Finset.mem_filter, Finset.mem_erase]
    simp only [Finset.mem_univ, and_true, bin44]
    by_cases hE : σ ∈ E32
    · exact ⟨fun _ ↦ hE, fun _ ↦ ⟨fun h ↦ zero44_not_mem_E32 (h ▸ hE), by simp [hE]⟩⟩
    · simp only [hE, ↓reduceIte, iff_false]
      rintro ⟨-, hb⟩
      generalize hamming44 σ = k at hb
      match k with
      | 1 | 2 | 3 | 4 | 5 | 6 => exact (by decide : _ ≠ (0 : Fin 8)) hb
      | 0 | _ + 7 => exact (by decide : (7 : Fin 8) ≠ 0) hb
  rw [hf, card_E32]

private theorem card_bin44_2 :
    ((Finset.univ.erase zero44).filter fun σ ↦ bin44 σ = 2).card = 88 := by
  have hEsub : E32 ⊆ Finset.univ.filter (fun σ : Cfg44 ↦ hamming44 σ = 2) := fun σ hσ ↦
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hamming44_of_mem_E32 hσ⟩
  have hf : (Finset.univ.erase zero44).filter (fun σ ↦ bin44 σ = 2) =
      (Finset.univ.filter fun σ : Cfg44 ↦ hamming44 σ = 2) \ E32 := by
    ext σ; rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_filter]
    simp only [Finset.mem_univ, and_true, true_and, bin44]
    by_cases hE : σ ∈ E32
    · simp [hE]
    · simp only [hE, ↓reduceIte, not_false_eq_true, and_true]
      constructor
      · rintro ⟨-, hb⟩
        generalize hk : hamming44 σ = k at hb ⊢
        match k with
        | 2 => rfl
        | 1 | 3 | 4 | 5 | 6 => exact (by decide : _ ≠ (2 : Fin 8)) hb |>.elim
        | 0 | _ + 7 => exact (by decide : (7 : Fin 8) ≠ 2) hb |>.elim
      · intro h2
        have hne : σ ≠ zero44 := fun h ↦ by have := (hamming44_eq_zero_iff σ).2 h; omega
        exact ⟨hne, by simp [h2]⟩
  rw [hf, Finset.card_sdiff_of_subset hEsub, card_hamming44, card_E32]; rfl

private theorem card_bin44_ham {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) (hk2 : k ≠ 2) :
    ((Finset.univ.erase zero44).filter fun σ ↦ bin44 σ = ⟨k, by omega⟩).card =
      Nat.choose 16 k := by
  have hf : (Finset.univ.erase zero44).filter (fun σ ↦ bin44 σ = ⟨k, by omega⟩) =
      Finset.univ.filter (fun σ : Cfg44 ↦ hamming44 σ = k) := by
    ext σ; rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
    simp only [Finset.mem_univ, and_true, true_and, bin44]
    constructor
    · rintro ⟨-, hb⟩
      by_cases hE : σ ∈ E32
      · simp only [hE, ↓reduceIte] at hb
        have := congrArg Fin.val hb; simp at this; omega
      · simp only [hE, ↓reduceIte] at hb
        generalize hm : hamming44 σ = m at hb ⊢
        match m with
        | 1 | 2 | 3 | 4 | 5 | 6 =>
          have := congrArg Fin.val hb; simp at this; omega
        | 0 | _ + 7 =>
          have := congrArg Fin.val hb; simp at this; omega
    · intro hm
      have hne : σ ≠ zero44 := fun h ↦ by have := (hamming44_eq_zero_iff σ).2 h; omega
      have hnE : σ ∉ E32 := fun h ↦ by have := hamming44_of_mem_E32 h; omega
      refine ⟨hne, ?_⟩
      simp only [hnE, ↓reduceIte, hm]
      interval_cases k <;> first | rfl | omega
  rw [hf, card_hamming44]

private theorem card_bin44 (c : Fin 8) :
    ((Finset.univ.erase zero44).filter fun σ ↦ bin44 σ = c).card =
      ![32, 16, 88, 560, 1820, 4368, 8008, 50643] c := by
  have h0 := card_bin44_0
  have h1 : ((Finset.univ.erase zero44).filter fun σ ↦ bin44 σ = 1).card = 16 :=
    card_bin44_ham (k := 1) (by omega) (by omega) (by omega)
  have h2 := card_bin44_2
  have h3 : ((Finset.univ.erase zero44).filter fun σ ↦ bin44 σ = 3).card = 560 :=
    card_bin44_ham (k := 3) (by omega) (by omega) (by omega)
  have h4 : ((Finset.univ.erase zero44).filter fun σ ↦ bin44 σ = 4).card = 1820 :=
    card_bin44_ham (k := 4) (by omega) (by omega) (by omega)
  have h5 : ((Finset.univ.erase zero44).filter fun σ ↦ bin44 σ = 5).card = 4368 :=
    card_bin44_ham (k := 5) (by omega) (by omega) (by omega)
  have h6 : ((Finset.univ.erase zero44).filter fun σ ↦ bin44 σ = 6).card = 8008 :=
    card_bin44_ham (k := 6) (by omega) (by omega) (by omega)
  have h7 : ((Finset.univ.erase zero44).filter fun σ ↦ bin44 σ = 7).card = 50643 := by
    have htot' := Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ.erase zero44)
      (t := (Finset.univ : Finset (Fin 8))) (g := bin44)
    simp only [Finset.mem_univ, Finset.filter_true] at htot'
    have htot65535 : (Finset.univ.erase zero44).card = 65535 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have : Fintype.card Cfg44 = 65536 := by
        simp [Cfg44, Fintype.card_fun, Fintype.card_fin]
      omega
    rw [htot65535, Fin.sum_univ_eight, h0, h1, h2, h3, h4, h5, h6] at htot'
    omega
  fin_cases c <;> simp [h0, h1, h2, h3, h4, h5, h6, h7]

/-- Diagonal lower bound function for `Z_44_le_analytic`. -/
private noncomputable def ell44 (g γ₂ γ₄ η : ℝ) (σ : Cfg44) : ℝ :=
  if σ = zero44 then -16 * g
  else if σ ∈ E32 then -12 * g - (6 * γ₂ + 25 * γ₄)
  else match hamming44 σ with
  | 1 => -14 * g - 4 - 28 * η
  | 2 => -12 * g - 8 / γ₂ - 24
  | 3 => -10 * g - 3 / η - 29
  | 4 => -8 * g - 6 / γ₄ - 26
  | 5 => -6 * g - 32
  | 6 => -4 * g - 32
  | _ => -2 * g - 32

private theorem ell44_le_E32 {g γ₂ γ₄ η : ℝ} {σ : Cfg44} (h0 : σ ≠ zero44) (hE : σ ∈ E32) :
    ell44 g γ₂ γ₄ η σ ≤ -g * (16 - 2 * (hamming44 σ : ℝ)) -
      ∑ b : Bond 4 4, if flipB b σ = zero44 then 0 else
        classWeight γ₂ γ₄ η (cls44 σ) (cls44 (flipB b σ)) := by
  set sE := 6 * γ₂ + 25 * γ₄
  obtain ⟨b₀, -, rfl⟩ := Finset.mem_image.1 hE
  have hcls1 : cls44 (flipB b₀ zero44) = 1 := by simp [cls44, h0, hE]
  have hℓ1 : ell44 g γ₂ γ₄ η (flipB b₀ zero44) = -12 * g - sE := by simp [ell44, h0, hE, sE]
  have hh2 : hamming44 (flipB b₀ zero44) = 2 := hamming44_of_mem_E32 hE
  rw [hℓ1, hh2, hcls1]
  have hsum_le : (∑ b : Bond 4 4, if flipB b (flipB b₀ zero44) = zero44 then 0 else
      classWeight γ₂ γ₄ η 1 (cls44 (flipB b (flipB b₀ zero44)))) ≤ sE := by
    have hterm : ∀ b : Bond 4 4,
        (if flipB b (flipB b₀ zero44) = zero44 then 0 else
          classWeight γ₂ γ₄ η 1 (cls44 (flipB b (flipB b₀ zero44)))) =
        (if (bondEnds44 b₀ ∩ bondEnds44 b).card = 1 then γ₂ else 0) +
        (if (bondEnds44 b₀ ∩ bondEnds44 b).card = 0 then γ₄ else 0) := fun b ↦ by
      have hcard_le : (bondEnds44 b₀ ∩ bondEnds44 b).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq (bondEnds44_card b₀))
      have hham := hamming44_flipB_eq b (flipB b₀ zero44)
      rw [supp44_flipB_zero44, hh2] at hham
      have hnotE : flipB b (flipB b₀ zero44) ∉ E32 := flipB_not_mem_E32_of_mem_E32 hE b
      by_cases hc2 : (bondEnds44 b₀ ∩ bondEnds44 b).card = 2
      · have hfz : flipB b (flipB b₀ zero44) = zero44 := (hamming44_eq_zero_iff _).1 (by omega)
        simp [hfz, hc2]
      · have hne_z : flipB b (flipB b₀ zero44) ≠ zero44 := fun h ↦ by
          have := (hamming44_eq_zero_iff _).2 h; omega
        by_cases hc1 : (bondEnds44 b₀ ∩ bondEnds44 b).card = 1
        · have hham' : hamming44 (flipB b (flipB b₀ zero44)) = 2 := by omega
          have hcls' : cls44 (flipB b (flipB b₀ zero44)) = 3 := by
            simp [cls44, hne_z, hnotE, hham']
          simp [hne_z, hcls', classWeight, hc1]
        · have hc0 : (bondEnds44 b₀ ∩ bondEnds44 b).card = 0 := by omega
          have hham' : hamming44 (flipB b (flipB b₀ zero44)) = 4 := by omega
          have hcls' : cls44 (flipB b (flipB b₀ zero44)) = 5 := by
            simp [cls44, hne_z, hnotE, hham']
          simp [hne_z, hcls', classWeight, hc0]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [(bond_overlap_counts b₀).1, (bond_overlap_counts b₀).2]
    simp only [sE]; norm_num
  norm_num; linarith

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

private theorem ell44_ge_low {g γ₂ γ₄ η δ : ℝ} (hg : 0 < g) (hδ : 0 ≤ δ)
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
    linarith only [hg, hδ, hh32, hh1, hh2o, hh3, hh4, hh5]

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
  rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [ell44_eq_val44 (Finset.mem_erase.1 hσ).1],
    ← Finset.sum_fiberwise_of_maps_to (g := bin44) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  have hterm : ∀ c : Fin 8,
      ∑ σ ∈ (Finset.univ.erase zero44).filter (fun σ ↦ bin44 σ = c),
        Real.exp (-(β * val44 g γ₂ γ₄ η (bin44 σ))) =
      (((Finset.univ.erase zero44).filter (fun σ ↦ bin44 σ = c)).card : ℝ) *
        Real.exp (-(β * val44 g γ₂ γ₄ η c)) := fun c ↦ by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.1 hσ).2]
  simp_rw [hterm, card_bin44, Fin.sum_univ_eight]
  simp only [val44, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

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
      exact ell44_ge_low hg hδ_pos hh32 hh1 hh2o hh3 hh4 hh5 hne)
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
