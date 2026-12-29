/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import Leaderboard.TwoDim.SquareTFIMBounds

/-!
# Combinatorial helpers for the `4 × 4` square-lattice TFIM upper bound

This module contains the `4 × 4` torus bond-counting lemmas, `bin44` fiber cardinalities,
`ell44` diagonal lower bound, and the `E₃₂` bond-overlap case `ell44_le_E32`, split out from
`Leaderboard.TwoDim.SquareTFIMBounds44` to keep per-module compilation memory low.
-/

open Matrix CertifiedGaps CertifiedGaps.Spectral Leaderboard.TwoDim.SquareTFIM

set_option Elab.async false

namespace Leaderboard.TwoDim.SquareTFIMBounds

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

theorem card_bond44 : (Finset.univ : Finset (Bond 4 4)).card = 32 := by
  simp [Bond, Fintype.card_prod]

/-- Number of `4 × 4` bonds containing a given site `p` is 4. -/
theorem card_bonds_containing (p : Fin 4 × Fin 4) :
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
theorem card_bonds_subset_le (s : Finset (Fin 4 × Fin 4)) :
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
theorem card_bonds_inter_le (s : Finset (Fin 4 × Fin 4)) :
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

theorem hamming44_flipB_eq (b : Bond 4 4) (σ : Cfg44) :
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
            ext z; simp only [Finset.mem_inter, hb0, Finset.mem_insert, Finset.mem_singleton]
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
      intro h; exact h p ⟨Or.inl rfl, by rw [hb0]; simp⟩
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
def bin44 (σ : Cfg44) : Fin 8 :=
  if σ ∈ E32 then 0
  else match hamming44 σ with
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 6
  | _ => 7

theorem hamming44_eq_zero_iff (σ : Cfg44) : hamming44 σ = 0 ↔ σ = zero44 := by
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

private theorem card_bin44_ham (c : Fin 8) (hc1 : 1 ≤ c.val) (hc6 : c.val ≤ 6) (hc2 : c.val ≠ 2) :
    ((Finset.univ.erase zero44).filter fun σ ↦ bin44 σ = c).card =
      Nat.choose 16 c.val := by
  have hf : (Finset.univ.erase zero44).filter (fun σ ↦ bin44 σ = c) =
      Finset.univ.filter (fun σ : Cfg44 ↦ hamming44 σ = c.val) := by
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
      rcases c with ⟨k, hk⟩
      dsimp only at hc1 hc6 hc2 ⊢
      interval_cases k <;> rfl
  rw [hf, card_hamming44]

private theorem card_bin44_seven_aux (S : Finset Cfg44) (hS : S.card = 65535)
    (h0 : (S.filter fun σ ↦ bin44 σ = 0).card = 32)
    (h1 : (S.filter fun σ ↦ bin44 σ = 1).card = 16)
    (h2 : (S.filter fun σ ↦ bin44 σ = 2).card = 88)
    (h3 : (S.filter fun σ ↦ bin44 σ = 3).card = 560)
    (h4 : (S.filter fun σ ↦ bin44 σ = 4).card = 1820)
    (h5 : (S.filter fun σ ↦ bin44 σ = 5).card = 4368)
    (h6 : (S.filter fun σ ↦ bin44 σ = 6).card = 8008) :
    (S.filter fun σ ↦ bin44 σ = 7).card = 50643 := by
  have htot' := Finset.sum_card_fiberwise_eq_card_filter
    (s := S) (t := (Finset.univ : Finset (Fin 8))) (g := bin44)
  simp only [Finset.mem_univ, Finset.filter_true] at htot'
  rw [hS, Fin.sum_univ_eight, h0, h1, h2, h3, h4, h5, h6] at htot'
  omega

theorem card_bin44 (c : Fin 8) :
    ((Finset.univ.erase zero44).filter fun σ ↦ bin44 σ = c).card =
      ![32, 16, 88, 560, 1820, 4368, 8008, 50643] c := by
  have h0 := card_bin44_0
  have h1 : ((Finset.univ.erase zero44).filter fun σ ↦ bin44 σ = 1).card = 16 :=
    (card_bin44_ham 1 (by decide) (by decide) (by decide)).trans (by decide)
  have h2 := card_bin44_2
  have h3 : ((Finset.univ.erase zero44).filter fun σ ↦ bin44 σ = 3).card = 560 :=
    (card_bin44_ham 3 (by decide) (by decide) (by decide)).trans (by decide)
  have h4 : ((Finset.univ.erase zero44).filter fun σ ↦ bin44 σ = 4).card = 1820 :=
    (card_bin44_ham 4 (by decide) (by decide) (by decide)).trans (by decide)
  have h5 : ((Finset.univ.erase zero44).filter fun σ ↦ bin44 σ = 5).card = 4368 :=
    (card_bin44_ham 5 (by decide) (by decide) (by decide)).trans (by decide)
  have h6 : ((Finset.univ.erase zero44).filter fun σ ↦ bin44 σ = 6).card = 8008 :=
    (card_bin44_ham 6 (by decide) (by decide) (by decide)).trans (by decide)
  have htot65535 : (Finset.univ.erase zero44).card = 65535 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have : Fintype.card Cfg44 = 65536 := by
      simp [Cfg44, Fintype.card_fin]
    omega
  have h7 := card_bin44_seven_aux (Finset.univ.erase zero44) htot65535 h0 h1 h2 h3 h4 h5 h6
  have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by
    fin_cases c <;> simp
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h0]; rfl
  · rw [h1]; rfl
  · rw [h2]; rfl
  · rw [h3]; rfl
  · rw [h4]; rfl
  · rw [h5]; rfl
  · rw [h6]; rfl
  · rw [h7]; rfl

/-- Diagonal lower bound function for `Z_44_le_analytic`. -/
noncomputable def ell44 (g γ₂ γ₄ η : ℝ) (σ : Cfg44) : ℝ :=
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

theorem ell44_le_E32 {g γ₂ γ₄ η : ℝ} {σ : Cfg44} (h0 : σ ≠ zero44) (hE : σ ∈ E32) :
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

end Leaderboard.TwoDim.SquareTFIMBounds
