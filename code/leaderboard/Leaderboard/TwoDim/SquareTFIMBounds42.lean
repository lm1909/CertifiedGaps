/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import Leaderboard.TwoDim.SquareTFIMBounds

/-!
# Analytic upper bound on `Z g 4 2 β` (`Fin 256` kernel-checked degree table)

This module proves `Z_42_le_analytic`, the purely analytic upper bound on the `4 × 2` partition
function `Z g 4 2 β` of the square-lattice TFIM, split out from
`Leaderboard.TwoDim.SquareTFIMBounds` so that `SquareTFIMBounds44` does not import the `Fin 256`
`decide +kernel` proof terms.
-/

open Matrix CertifiedGaps CertifiedGaps.Spectral Leaderboard.TwoDim.SquareTFIM

set_option Elab.async false

namespace Leaderboard.TwoDim.SquareTFIMBounds

/-! ### Part 2: Analytic upper bound on `Z g 4 2 β` (`Fin 256` kernel-checked degree table) -/

/-- Spin configurations on the `4 × 2` torus. -/
abbrev Cfg42 := Fin 4 → Fin 2 → Fin 2

/-- Bit-packing bijection `Cfg42 ≃ Fin 256` (`(i, j) ↦ bit 2*i + j`). -/
def enc42 (σ : Cfg42) : Fin 256 :=
  ⟨∑ i : Fin 4, ∑ j : Fin 2, (σ i j).val * 2 ^ (2 * i.val + j.val), by
    have h : ∑ i : Fin 4, ∑ j : Fin 2, (σ i j).val * 2 ^ (2 * i.val + j.val) ≤
        ∑ i : Fin 4, ∑ j : Fin 2, 1 * 2 ^ (2 * i.val + j.val) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (σ i j).isLt)
    have hmax : ∑ i : Fin 4, ∑ j : Fin 2, 1 * 2 ^ (2 * i.val + j.val) = 255 := by decide
    omega⟩

/-- Bit-unpacking inverse `Fin 256 → Cfg42`. -/
def dec42 (n : Fin 256) : Cfg42 :=
  fun i j ↦ ⟨(n.val / 2 ^ (2 * i.val + j.val)) % 2, Nat.mod_lt _ (by decide)⟩

/-- Pure-List list of all 16 `4 × 2` bonds for fast kernel reduction. -/
def bonds42List : List (Bond 4 2) :=
  [false, true].flatMap fun t ↦
    (List.finRange 4).flatMap fun i ↦
      (List.finRange 2).map fun j ↦ (t, i, j)

private theorem mem_bonds42List (b : Bond 4 2) : b ∈ bonds42List := by
  rcases b with ⟨_ | _, i, j⟩ <;> fin_cases i <;> fin_cases j <;> decide

private theorem nodup_bonds42List : bonds42List.Nodup := by decide +kernel

private theorem toFinset_bonds42List : bonds42List.toFinset = Finset.univ := by
  ext b; simp [mem_bonds42List]

/-- Bit-level bond flip on `Fin 256` (pure `Nat` arithmetic for fast kernel reduction). -/
def flipB42 (b : Bond 4 2) (n : Fin 256) : Fin 256 :=
  let bit1 := 2 * b.2.1.val + b.2.2.val
  let bit2 := if b.1 then 2 * b.2.1.val + (b.2.2.val + 1) % 2
              else 2 * ((b.2.1.val + 1) % 4) + b.2.2.val
  ⟨(n.val ^^^ (1 <<< bit1)) ^^^ (1 <<< bit2), by
    have h1 : n.val < 2 ^ 8 := n.isLt
    have hb1 : bit1 < 8 := by omega
    have hb2 : bit2 < 8 := by
      dsimp only [bit2]
      split_ifs <;> omega
    have hm1 : (1 <<< bit1) < 2 ^ 8 := by
      have : ∀ k < 8, (1 <<< k) < 2 ^ 8 := by decide
      exact this bit1 hb1
    have hm2 : (1 <<< bit2) < 2 ^ 8 := by
      have : ∀ k < 8, (1 <<< k) < 2 ^ 8 := by decide
      exact this bit2 hb2
    exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow h1 hm1) hm2⟩

private theorem finRotate_2_val (j : Fin 2) : (finRotate 2 j).val = (j.val + 1) % 2 := by
  fin_cases j <;> rfl

private theorem finRotate_4_val (i : Fin 4) : (finRotate 4 i).val = (i.val + 1) % 4 := by
  fin_cases i <;> rfl

private theorem dec42_enc42 (σ : Cfg42) : dec42 (enc42 σ) = σ := by
  funext i j
  ext
  simp only [dec42, enc42]
  have h1 : ∀ a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : Fin 2, ∀ k : Fin 8,
      ((a₀.val * 1 + a₁.val * 2 + a₂.val * 4 + a₃.val * 8 +
        a₄.val * 16 + a₅.val * 32 + a₆.val * 64 + a₇.val * 128) / 2 ^ k.val) % 2 =
        (![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇] k).val := by decide +kernel
  have hsum : ∑ i' : Fin 4, ∑ j' : Fin 2, (σ i' j').val * 2 ^ (2 * i'.val + j'.val) =
      (σ 0 0).val * 1 + (σ 0 1).val * 2 + (σ 1 0).val * 4 + (σ 1 1).val * 8 +
      (σ 2 0).val * 16 + (σ 2 1).val * 32 + (σ 3 0).val * 64 + (σ 3 1).val * 128 := by
    simp [Fin.sum_univ_four, Fin.sum_univ_two]; ring
  rw [hsum]
  have h2 := h1 (σ 0 0) (σ 0 1) (σ 1 0) (σ 1 1) (σ 2 0) (σ 2 1) (σ 3 0) (σ 3 1)
    ⟨2 * i.val + j.val, by omega⟩
  fin_cases i <;> fin_cases j <;> simpa using h2

private theorem enc42_dec42 (n : Fin 256) : enc42 (dec42 n) = n := by
  revert n; decide +kernel

/-- Equivalence `Cfg42 ≃ Fin 256`. -/
def equiv42 : Cfg42 ≃ Fin 256 :=
  ⟨enc42, dec42, dec42_enc42, enc42_dec42⟩

private theorem enc42_flipB (b : Bond 4 2) (σ : Cfg42) :
    enc42 (flipB b σ) = flipB42 b (enc42 σ) := by
  have hbit : ∀ n : Fin 256, ∀ k : Fin 8,
      (((n.val ^^^ (1 <<< k.val)) / 2 ^ k.val) % 2 = 1 - (n.val / 2 ^ k.val) % 2) ∧
      ∀ k' : Fin 8, k' ≠ k →
        ((n.val ^^^ (1 <<< k.val)) / 2 ^ k'.val) % 2 = (n.val / 2 ^ k'.val) % 2 := by
    decide +kernel
  apply equiv42.symm.injective
  change dec42 (enc42 (flipB b σ)) = dec42 (flipB42 b (enc42 σ))
  rw [dec42_enc42]
  funext i j
  ext
  set n := enc42 σ
  have hσ : ∀ i' j', (σ i' j').val = (n.val / 2 ^ (2 * i'.val + j'.val)) % 2 := fun i' j' ↦ by
    have := congrFun (congrFun (dec42_enc42 σ) i') j'
    simpa [dec42, n] using congrArg Fin.val this.symm
  rcases b with ⟨_ | _, x, y⟩
  · have hnx : x ≠ finRotate 4 x := ne_finRotate (by decide) x
    simp only [flipB, Bool.false_eq_true, ↓reduceIte, flipH_apply (by decide : 2 ≤ 4),
      dec42, flipB42]
    let k1 : Fin 8 := ⟨2 * x.val + y.val, by omega⟩
    let k2 : Fin 8 := ⟨2 * ((x.val + 1) % 4) + y.val, by omega⟩
    let kij : Fin 8 := ⟨2 * i.val + j.val, by omega⟩
    have hk12 : k1 ≠ k2 := by
      intro h; have hv := congrArg Fin.val h; dsimp [k1, k2] at hv; omega
    have hstep1 : ((n.val ^^^ (1 <<< k1.val)) ^^^ (1 <<< k2.val)) / 2 ^ kij.val % 2 =
        if kij = k1 ∨ kij = k2 then 1 - (n.val / 2 ^ kij.val) % 2
        else (n.val / 2 ^ kij.val) % 2 := by
      have hm_lt : n.val ^^^ (1 <<< k1.val) < 2 ^ 8 := by
        have hlt : ∀ k < 8, (1 <<< k) < 2 ^ 8 := by decide
        exact Nat.xor_lt_two_pow (show n.val < 2 ^ 8 from n.isLt) (hlt k1.val k1.isLt)
      let m : Fin 256 := ⟨n.val ^^^ (1 <<< k1.val), hm_lt⟩
      by_cases h1 : kij = k1
      · rw [h1, ite_eq_left (Or.inl rfl)]
        have a2 := (hbit m k2).2 k1 hk12
        have a1 := (hbit n k1).1
        dsimp only [m] at a2
        exact a2.trans a1
      · by_cases h2 : kij = k2
        · rw [h2, ite_eq_left (Or.inr rfl)]
          have a2 := (hbit m k2).1
          have a1 := (hbit n k1).2 k2 hk12.symm
          dsimp only [m] at a2
          rw [a1] at a2
          exact a2
        · rw [ite_eq_right (not_or.2 ⟨h1, h2⟩)]
          have a2 := (hbit m k2).2 kij h2
          have a1 := (hbit n k1).2 kij h1
          dsimp only [m] at a2
          exact a2.trans a1
    have hcond : (kij = k1 ∨ kij = k2) ↔ ((i = x ∨ i = finRotate 4 x) ∧ j = y) := by
      simp only [Fin.ext_iff, kij, k1, k2, finRotate_4_val]
      omega
    have hfin : ∀ a : Fin 2, (1 - a).val = 1 - a.val := fun a ↦ by fin_cases a <;> rfl
    split_ifs with h
    · rw [hfin, hσ i j]
      rw [ite_eq_left (hcond.2 h)] at hstep1
      exact hstep1.symm
    · rw [hσ i j]
      rw [ite_eq_right (mt hcond.1 h)] at hstep1
      exact hstep1.symm
  · have hny : y ≠ finRotate 2 y := ne_finRotate (by decide) y
    simp only [flipB, ↓reduceIte, flipV_apply (by decide : 2 ≤ 2), dec42, flipB42]
    let k1 : Fin 8 := ⟨2 * x.val + y.val, by omega⟩
    let k2 : Fin 8 := ⟨2 * x.val + (y.val + 1) % 2, by omega⟩
    let kij : Fin 8 := ⟨2 * i.val + j.val, by omega⟩
    have hk12 : k1 ≠ k2 := by
      intro h; have hv := congrArg Fin.val h; dsimp [k1, k2] at hv; omega
    have hstep1 : ((n.val ^^^ (1 <<< k1.val)) ^^^ (1 <<< k2.val)) / 2 ^ kij.val % 2 =
        if kij = k1 ∨ kij = k2 then 1 - (n.val / 2 ^ kij.val) % 2
        else (n.val / 2 ^ kij.val) % 2 := by
      have hm_lt : n.val ^^^ (1 <<< k1.val) < 2 ^ 8 := by
        have hlt : ∀ k < 8, (1 <<< k) < 2 ^ 8 := by decide
        exact Nat.xor_lt_two_pow (show n.val < 2 ^ 8 from n.isLt) (hlt k1.val k1.isLt)
      let m : Fin 256 := ⟨n.val ^^^ (1 <<< k1.val), hm_lt⟩
      by_cases h1 : kij = k1
      · rw [h1, ite_eq_left (Or.inl rfl)]
        have a2 := (hbit m k2).2 k1 hk12
        have a1 := (hbit n k1).1
        dsimp only [m] at a2
        exact a2.trans a1
      · by_cases h2 : kij = k2
        · rw [h2, ite_eq_left (Or.inr rfl)]
          have a2 := (hbit m k2).1
          have a1 := (hbit n k1).2 k2 hk12.symm
          dsimp only [m] at a2
          rw [a1] at a2
          exact a2
        · rw [ite_eq_right (not_or.2 ⟨h1, h2⟩)]
          have a2 := (hbit m k2).2 kij h2
          have a1 := (hbit n k1).2 kij h1
          dsimp only [m] at a2
          exact a2.trans a1
    have hcond : (kij = k1 ∨ kij = k2) ↔ (i = x ∧ (j = y ∨ j = finRotate 2 y)) := by
      simp only [Fin.ext_iff, kij, k1, k2, finRotate_2_val]
      omega
    have hfin : ∀ a : Fin 2, (1 - a).val = 1 - a.val := fun a ↦ by fin_cases a <;> rfl
    split_ifs with h
    · rw [hfin, hσ i j]
      rw [ite_eq_left (hcond.2 h)] at hstep1
      exact hstep1.symm
    · rw [hσ i j]
      rw [ite_eq_right (mt hcond.1 h)] at hstep1
      exact hstep1.symm

/-- Hamming weight on `Fin 256` (pure arithmetic for fast kernel reduction). -/
def ham42 (n : Fin 256) : ℕ :=
  (n.val % 2) + ((n.val / 2) % 2) + ((n.val / 4) % 2) + ((n.val / 8) % 2) +
  ((n.val / 16) % 2) + ((n.val / 32) % 2) + ((n.val / 64) % 2) + ((n.val / 128) % 2)

private theorem zSum2D_42 (σ : Cfg42) : (zSum2D σ : ℝ) = 8 - 2 * (ham42 (enc42 σ) : ℝ) := by
  have h : ∀ n : Fin 256,
      (∑ i : Fin 4, ∑ j : Fin 2, if dec42 n i j = 0 then (1 : ℤ) else -1) =
        8 - 2 * (ham42 n : ℤ) := by decide +kernel
  have := h (enc42 σ)
  simp only [dec42_enc42] at this
  exact_mod_cast this

/-- Class label `Fin 7` for `Fin 256` states:
`0`: `k=0` (1), `1`: `E₁₂` (12), `2`: `k=1` (8), `3`: `k=2\E₁₂` (16),
`4`: `k=3` (56), `5`: `k=4` (70), `6`: `k≥5` (93). -/
def cls42 (n : Fin 256) : Fin 7 :=
  if n = 0 then 0
  else if bonds42List.any (fun b ↦ flipB42 b 0 == n) then 1
  else match ham42 n with
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | _ => 6

/-- Number of `4 × 2` bonds from `n` to states in class `c` (list-backed for fast kernel check). -/
def deg42 (n : Fin 256) (c : Fin 7) : ℕ :=
  bonds42List.countP fun b ↦ cls42 (flipB42 b n) == c

private theorem deg42_eq_card (n : Fin 256) (c : Fin 7) :
    deg42 n c =
      ((Finset.univ : Finset (Bond 4 2)).filter fun b ↦ cls42 (flipB42 b n) = c).card := by
  rw [deg42, ← toFinset_bonds42List]
  have h := List.countP_eq_length_filter (l := bonds42List) (p := fun b ↦ cls42 (flipB42 b n) == c)
  rw [h, ← List.toFinset_card_of_nodup (nodup_bonds42List.filter _)]
  congr 1; ext b; simp

/-- Kernel-checked combinatorial specification of `Fin 256` classes and degrees (pure `List`). -/
private def check42 : Bool :=
  let all256 := List.finRange 256
  let cardC (c : Fin 7) : ℕ := all256.countP fun n ↦ cls42 n == c
  decide (cardC 0 = 1) &&
  decide (cardC 1 = 12) &&
  decide (cardC 2 = 8) &&
  decide (cardC 3 = 16) &&
  decide (cardC 4 = 56) &&
  decide (cardC 5 = 70) &&
  decide (cardC 6 = 93) &&
  decide ((all256.map fun n ↦ if cls42 n == 1 then (deg42 n 0) ^ 2 else 0).sum = 24) &&
  all256.all fun n ↦
    match cls42 n with
    | 0 => decide (n = 0) && decide (ham42 n = 0)
    | 1 => decide (ham42 n = 2) && decide (deg42 n 1 = 0) && decide (deg42 n 2 = 0) &&
           decide (deg42 n 3 ≤ 6) && decide (deg42 n 4 = 0) &&
           decide (deg42 n 5 ≤ 10) && decide (deg42 n 6 = 0)
    | 2 => decide (ham42 n = 1) && decide (deg42 n 0 = 0) && decide (deg42 n 1 = 0) &&
           decide (deg42 n 2 ≤ 4) && decide (deg42 n 3 = 0) &&
           decide (deg42 n 4 ≤ 12) && decide (deg42 n 5 = 0) && decide (deg42 n 6 = 0)
    | 3 => decide (ham42 n = 2) && decide (deg42 n 0 = 0) && decide (deg42 n 1 ≤ 6) &&
           decide (deg42 n 2 = 0) && decide (deg42 n 4 = 0)
    | 4 => decide (ham42 n = 3) && decide (deg42 n 0 = 0) && decide (deg42 n 1 = 0) &&
           decide (deg42 n 2 ≤ 3) && decide (deg42 n 3 = 0) && decide (deg42 n 5 = 0)
    | 5 => decide (ham42 n = 4) && decide (deg42 n 0 = 0) && decide (deg42 n 1 ≤ 6) &&
           decide (deg42 n 2 = 0) && decide (deg42 n 4 = 0)
    | 6 => decide (5 ≤ ham42 n) && decide (deg42 n 0 = 0) && decide (deg42 n 1 = 0) &&
           decide (deg42 n 2 = 0)

private theorem check42_ok : check42 = true := by decide +kernel

private theorem card_cls42 (c : Fin 7) :
    ((Finset.univ : Finset (Fin 256)).filter fun n ↦ cls42 n = c).card =
      ![1, 12, 8, 16, 56, 70, 93] c := by
  have hchk := check42_ok
  simp only [check42, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, -⟩, -⟩
  have hcl : ∀ c' : Fin 7,
      ((Finset.univ : Finset (Fin 256)).filter fun n ↦ cls42 n = c').card =
        (List.finRange 256).countP fun n ↦ cls42 n == c' := fun c' ↦ by
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange 256).filter _)]
    apply congrArg Finset.card; ext n; simp
  rw [hcl]
  fin_cases c
  · exact hc0
  · exact hc1
  · exact hc2
  · exact hc3
  · exact hc4
  · exact hc5
  · exact hc6

private theorem sum_deg42_sq :
    (∑ n : Fin 256, if cls42 n = 1 then (deg42 n 0) ^ 2 else 0 : ℕ) = 24 := by
  have hchk := check42_ok
  simp only [check42, Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hw2 := hchk.1.2
  have h1 : (∑ n : Fin 256, if cls42 n = 1 then (deg42 n 0) ^ 2 else 0 : ℕ) =
      ((List.finRange 256).map fun n ↦ if cls42 n == 1 then (deg42 n 0) ^ 2 else 0).sum := by
    rw [← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun n _ ↦ by simp
  rw [h1, hw2]

private theorem cls42_spec (n : Fin 256) :
    (match cls42 n with
    | 0 => decide (n = 0) && decide (ham42 n = 0)
    | 1 => decide (ham42 n = 2) && decide (deg42 n 1 = 0) && decide (deg42 n 2 = 0) &&
           decide (deg42 n 3 ≤ 6) && decide (deg42 n 4 = 0) &&
           decide (deg42 n 5 ≤ 10) && decide (deg42 n 6 = 0)
    | 2 => decide (ham42 n = 1) && decide (deg42 n 0 = 0) && decide (deg42 n 1 = 0) &&
           decide (deg42 n 2 ≤ 4) && decide (deg42 n 3 = 0) &&
           decide (deg42 n 4 ≤ 12) && decide (deg42 n 5 = 0) && decide (deg42 n 6 = 0)
    | 3 => decide (ham42 n = 2) && decide (deg42 n 0 = 0) && decide (deg42 n 1 ≤ 6) &&
           decide (deg42 n 2 = 0) && decide (deg42 n 4 = 0)
    | 4 => decide (ham42 n = 3) && decide (deg42 n 0 = 0) && decide (deg42 n 1 = 0) &&
           decide (deg42 n 2 ≤ 3) && decide (deg42 n 3 = 0) && decide (deg42 n 5 = 0)
    | 5 => decide (ham42 n = 4) && decide (deg42 n 0 = 0) && decide (deg42 n 1 ≤ 6) &&
           decide (deg42 n 2 = 0) && decide (deg42 n 4 = 0)
    | 6 => decide (5 ≤ ham42 n) && decide (deg42 n 0 = 0) && decide (deg42 n 1 = 0) &&
           decide (deg42 n 2 = 0)) = true := by
  have hchk := check42_ok
  simp only [check42, Bool.and_eq_true, List.all_eq_true] at hchk
  exact hchk.2 n (List.mem_finRange n)

private theorem cls42_eq_zero_iff (n : Fin 256) : cls42 n = 0 ↔ n = 0 := by
  constructor
  · intro h
    have hs := cls42_spec n
    rw [h] at hs
    exact (by simpa using hs : n = 0 ∧ _).1
  · rintro rfl; decide

/-- **Analytic upper bound on `Z g 4 2 β`** for any `g > 0`, `β ≥ 0`, and weights
`γ₂, γ₄, η ∈ (0, 1]` satisfying positivity of all 6 excitation gaps. -/
theorem Z_42_le_analytic {g β γ₂ γ₄ η : ℝ} (hg : 0 < g) (hβ : 0 ≤ β)
    (hγ₂ : 0 < γ₂) (hγ₂1 : γ₂ ≤ 1) (hγ₄ : 0 < γ₄) (hγ₄1 : γ₄ ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hg12 : 0 < 4 * g - (6 * γ₂ + 10 * γ₄))
    (hg1 : 0 < 2 * g - 4 - 12 * η)
    (hg2o : 0 < 4 * g - 6 / γ₂ - 10)
    (hg3 : 0 < 6 * g - 3 / η - 13)
    (hg4 : 0 < 8 * g - 6 / γ₄ - 10)
    (_hg5 : 0 < 10 * g - 16) :
    let sE := 6 * γ₂ + 10 * γ₄
    let δ := 24 / (4 * g - sE)
    Z g 4 2 β ≤ Real.exp (β * (8 * g + δ)) *
      (1 + 12 * Real.exp (-(β * (4 * g - sE))) +
        8 * Real.exp (-(β * (2 * g - 4 - 12 * η))) +
        16 * Real.exp (-(β * (4 * g - 6 / γ₂ - 10))) +
        56 * Real.exp (-(β * (6 * g - 3 / η - 13))) +
        70 * Real.exp (-(β * (8 * g - 6 / γ₄ - 10))) +
        93 * Real.exp (-(β * (10 * g - 16)))) := by
  intro sE δ
  let σ₀ : Cfg42 := dec42 0
  have hσ₀_enc : enc42 σ₀ = 0 := enc42_dec42 0
  let S : Finset Cfg42 := Finset.univ.filter fun σ ↦ cls42 (enc42 σ) = 1
  have hσ₀_S : σ₀ ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hσ₀_enc]
    decide
  let w : Cfg42 → ℝ := fun σ ↦ (deg42 (enc42 σ) 0 : ℝ)
  let ℓc : Fin 7 → ℝ := fun c ↦
    if c = 0 then -8 * g
    else if c = 1 then -4 * g - sE
    else if c = 2 then -6 * g - 4 - 12 * η
    else if c = 3 then -4 * g - 6 / γ₂ - 10
    else if c = 4 then -2 * g - 3 / η - 13
    else if c = 5 then -(6 / γ₄) - 10
    else 2 * g - 16
  let ℓ : Cfg42 → ℝ := fun σ ↦ ℓc (cls42 (enc42 σ))
  have hℓ0 : ℓ σ₀ = -8 * g := by simp [ℓ, hσ₀_enc, cls42, ℓc]
  have hδ_pos : 0 ≤ δ := by positivity
  -- Verify star coupling sum equals `∑ s ∈ S, w s * Re(x(σ₀)* x s)`
  have hcouple : ∀ x : Cfg42 → ℂ,
      ∑ b : Bond 4 2, (star (x σ₀) * x (flipB b σ₀)).re =
      ∑ s ∈ S, w s * (star (x σ₀) * x s).re := fun x ↦ by
    have hmap : ∀ b : Bond 4 2, flipB b σ₀ ∈ S := fun b ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, enc42_flipB, hσ₀_enc]
      have hne : flipB42 b 0 ≠ 0 := by revert b; decide
      simp only [cls42, hne, ↓reduceIte]
      have hany : bonds42List.any (fun b' ↦ flipB42 b' 0 == flipB42 b 0) = true :=
        List.any_eq_true.2 ⟨b, mem_bonds42List b, beq_self_eq_true _⟩
      simp [hany]
    rw [← Finset.sum_fiberwise_of_maps_to (fun b _ ↦ hmap b)]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hfib :
        (Finset.univ.filter fun b : Bond 4 2 ↦ flipB b σ₀ = s).card = deg42 (enc42 s) 0 := by
      rw [deg42_eq_card]
      apply congrArg Finset.card
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        have h1 : flipB b s = σ₀ := by rw [← h, flipB_involutive (by decide) (by decide)]
        have h2 := congrArg enc42 h1
        rw [enc42_flipB, hσ₀_enc] at h2
        exact (cls42_eq_zero_iff _).2 h2
      · intro h
        have hzero : flipB42 b (enc42 s) = 0 := (cls42_eq_zero_iff _).1 h
        have h1 : flipB b s = σ₀ := equiv42.injective (by
          change enc42 (flipB b s) = enc42 σ₀
          rw [enc42_flipB, hσ₀_enc, hzero])
        rw [← h1, flipB_involutive (by decide) (by decide)]
    have hconst : ∑ b ∈ Finset.univ.filter (fun b : Bond 4 2 ↦ flipB b σ₀ = s),
        (star (x σ₀) * x (flipB b σ₀)).re =
        ((Finset.univ.filter fun b : Bond 4 2 ↦ flipB b σ₀ = s).card : ℝ) *
          (star (x σ₀) * x s).re := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun b hb ↦ by rw [(Finset.mem_filter.1 hb).2]
    rw [hconst, hfib]
  -- Verify `ℓ σ` lower bounds the shifted diagonal for every `σ : Cfg42`
  have hℓ_le : ∀ σ : Cfg42, ℓ σ ≤ -g * (zSum2D σ : ℝ) -
      if σ = σ₀ then 0 else
        ∑ b : Bond 4 2, if flipB b σ = σ₀ then 0 else
          classWeight γ₂ γ₄ η (cls42 (enc42 σ)) (cls42 (enc42 (flipB b σ))) := fun σ ↦ by
    set n := enc42 σ
    have hspec := cls42_spec n
    by_cases h0 : σ = σ₀
    · subst h0
      have hz : (zSum2D σ₀ : ℝ) = 8 := by
        rw [zSum2D_42, hσ₀_enc]; norm_num [ham42]
      rw [hℓ0, ite_eq_left rfl, hz]; linarith
    · have hn0 : n ≠ 0 := fun h ↦ h0 (equiv42.injective (h.trans hσ₀_enc.symm))
      rw [ite_eq_right h0]
      have hsum_deg : (∑ b : Bond 4 2, if flipB b σ = σ₀ then 0 else
          classWeight γ₂ γ₄ η (cls42 n) (cls42 (enc42 (flipB b σ)))) =
          ∑ c : Fin 7, if c = 0 then 0 else (deg42 n c : ℝ) * classWeight γ₂ γ₄ η (cls42 n) c := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun b : Bond 4 2 ↦ cls42 (flipB42 b n))
          (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases hc : c = 0
        · subst hc
          rw [ite_eq_left rfl]
          refine Finset.sum_eq_zero fun b hb ↦ ?_
          have hcls : cls42 (flipB42 b n) = 0 := (Finset.mem_filter.1 hb).2
          have hf0 : flipB42 b n = 0 := (cls42_eq_zero_iff _).1 hcls
          have hfeq : flipB b σ = σ₀ := equiv42.injective (by
            change enc42 (flipB b σ) = enc42 σ₀
            rw [enc42_flipB, hσ₀_enc, hf0])
          simp [hfeq]
        · rw [ite_eq_right hc]
          have h1 : ∀ b ∈ Finset.univ.filter (fun b : Bond 4 2 ↦ cls42 (flipB42 b n) = c),
              (if flipB b σ = σ₀ then (0 : ℝ) else
                classWeight γ₂ γ₄ η (cls42 n) (cls42 (enc42 (flipB b σ)))) =
              classWeight γ₂ γ₄ η (cls42 n) c := fun b hb ↦ by
            have hcls : cls42 (flipB42 b n) = c := (Finset.mem_filter.1 hb).2
            have hne : flipB b σ ≠ σ₀ := fun heq ↦ by
              have := congrArg enc42 heq
              rw [enc42_flipB, hσ₀_enc] at this
              rw [this] at hcls
              exact hc ((cls42_eq_zero_iff 0).2 rfl ▸ hcls.symm)
            rw [ite_eq_right hne, enc42_flipB, hcls]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, deg42_eq_card]
      have htot : ∑ c : Fin 7, deg42 n c = 16 := by
        simp_rw [deg42_eq_card]
        have h := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Bond 4 2)))
          (t := (Finset.univ : Finset (Fin 7))) (g := fun b ↦ cls42 (flipB42 b n))
        simpa using h
      have htotR : ∑ c : Fin 7, (deg42 n c : ℝ) = 16 := by exact_mod_cast htot
      rw [hsum_deg, zSum2D_42]
      change ℓc (cls42 n) ≤ -g * (8 - 2 * (ham42 n : ℝ)) - _
      generalize hcn : cls42 n = cn at hspec ⊢
      fin_cases cn
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec
        exact (hn0 hspec.1).elim
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec
        rcases hspec with ⟨⟨⟨⟨⟨⟨hh, hd1⟩, hd2⟩, hd3⟩, hd4⟩, hd5⟩, hd6⟩
        have hd3R : (deg42 n 3 : ℝ) ≤ 6 := by exact_mod_cast hd3
        have hd5R : (deg42 n 5 : ℝ) ≤ 10 := by exact_mod_cast hd5
        simp only [Fin.sum_univ_seven, Fin.isValue, Fin.reduceEq, ℓc, classWeight, and_false,
          ↓reduceIte, hh, hd1, hd2, hd4, hd6, Nat.cast_zero, zero_mul, zero_add, add_zero, sE]
        norm_num; nlinarith only [hd3R, hd5R, hγ₂, hγ₄]
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec
        rcases hspec with ⟨⟨⟨⟨⟨⟨⟨hh, _⟩, hd1⟩, hd2⟩, hd3⟩, hd4⟩, hd5⟩, hd6⟩
        have hd2R : (deg42 n 2 : ℝ) ≤ 4 := by exact_mod_cast hd2
        have hd4R : (deg42 n 4 : ℝ) ≤ 12 := by exact_mod_cast hd4
        simp only [Fin.sum_univ_seven, Fin.isValue, Fin.reduceEq, ℓc, classWeight, and_false,
          ↓reduceIte, hh, hd1, hd3, hd5, hd6, Nat.cast_zero, zero_mul, mul_one, zero_add, add_zero]
        norm_num; nlinarith only [hd2R, hd4R, hη]
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec
        rcases hspec with ⟨⟨⟨⟨hh, hd0⟩, hd1⟩, hd2⟩, hd4⟩
        have hd1R : (deg42 n 1 : ℝ) ≤ 6 := by exact_mod_cast hd1
        have hinv : (1 : ℝ) ≤ γ₂⁻¹ := (one_le_inv₀ hγ₂).2 hγ₂1
        simp only [Fin.sum_univ_seven, Fin.isValue, Fin.reduceEq, ℓc, classWeight, and_false,
          ↓reduceIte, hh, hd0, hd2, hd4, Nat.cast_zero, zero_mul, mul_one, zero_add,
          add_zero] at htotR ⊢
        norm_num at htotR ⊢; rw [div_eq_mul_inv]; nlinarith only [hd1R, hinv, htotR]
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec
        rcases hspec with ⟨⟨⟨⟨⟨hh, hd0⟩, hd1⟩, hd2⟩, hd3⟩, hd5⟩
        have hd2R : (deg42 n 2 : ℝ) ≤ 3 := by exact_mod_cast hd2
        have hinv : (1 : ℝ) ≤ η⁻¹ := (one_le_inv₀ hη).2 hη1
        simp only [Fin.sum_univ_seven, Fin.isValue, Fin.reduceEq, ℓc, classWeight, and_false,
          ↓reduceIte, hh, hd0, hd1, hd3, hd5, Nat.cast_zero, zero_mul, mul_one, zero_add,
          add_zero] at htotR ⊢
        norm_num at htotR ⊢; rw [div_eq_mul_inv]; nlinarith only [hd2R, hinv, htotR]
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec
        rcases hspec with ⟨⟨⟨⟨hh, hd0⟩, hd1⟩, hd2⟩, hd4⟩
        have hd1R : (deg42 n 1 : ℝ) ≤ 6 := by exact_mod_cast hd1
        have hinv : (1 : ℝ) ≤ γ₄⁻¹ := (one_le_inv₀ hγ₄).2 hγ₄1
        simp only [Fin.sum_univ_seven, Fin.isValue, Fin.reduceEq, ℓc, classWeight, and_false,
          ↓reduceIte, hh, hd0, hd2, hd4, Nat.cast_zero, zero_mul, mul_one, zero_add,
          add_zero] at htotR ⊢
        norm_num at htotR ⊢; rw [div_eq_mul_inv]; nlinarith only [hd1R, hinv, htotR]
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec
        rcases hspec with ⟨⟨⟨hh, hd0⟩, hd1⟩, hd2⟩
        have hhR : (5 : ℝ) ≤ (ham42 n : ℝ) := by exact_mod_cast hh
        simp only [Fin.sum_univ_seven, Fin.isValue, Fin.reduceEq, ℓc, classWeight, and_false,
          ↓reduceIte, hd0, hd1, hd2, Nat.cast_zero, zero_mul, mul_one, zero_add,
          add_zero] at htotR ⊢
        norm_num at htotR ⊢; nlinarith only [hg, hhR, htotR]
  -- Apply `trace_exp_le_of_star_bound`
  have htr := trace_exp_le_of_star_bound ((rowModel 2 g).hamiltonian_isHermitian 4) hβ
    σ₀ S hσ₀_S w ℓ hδ_pos
    (fun s hs ↦ by
      have hs1 : cls42 (enc42 s) = 1 := (Finset.mem_filter.1 hs).2
      rw [hℓ0]; simp only [ℓ, hs1, ℓc, Fin.isValue, Fin.reduceEq, ↓reduceIte]; linarith)
    (by
      have hden : ∀ s ∈ S, ℓ s - ℓ σ₀ = 4 * g - sE := fun s hs ↦ by
        have hs1 : cls42 (enc42 s) = 1 := (Finset.mem_filter.1 hs).2
        rw [hℓ0]; simp only [ℓ, hs1, ℓc, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
      rw [Finset.sum_congr rfl fun s hs ↦ by rw [hden s hs], ← Finset.sum_div]
      have hnum : ∑ s ∈ S, w s ^ 2 = 24 := by
        have heq : ∑ s ∈ S, w s ^ 2 =
            ∑ n : Fin 256, if cls42 n = 1 then (deg42 n 0 : ℝ) ^ 2 else 0 := by
          rw [← Fintype.sum_equiv equiv42 (fun σ ↦ if cls42 (enc42 σ) = 1 then w σ ^ 2 else 0)
            (fun n ↦ if cls42 n = 1 then (deg42 n 0 : ℝ) ^ 2 else 0) (fun σ ↦ rfl),
            ← Finset.sum_filter]
        rw [heq]
        have hcast : ((∑ n : Fin 256, if cls42 n = 1 then (deg42 n 0) ^ 2 else 0 : ℕ) : ℝ) =
            ∑ n : Fin 256, if cls42 n = 1 then (deg42 n 0 : ℝ) ^ 2 else 0 := by
          push_cast; refine Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> simp
        rw [← hcast, sum_deg42_sq]; norm_num
      rw [hnum])
    (fun σ hne ↦ by
      rw [hℓ0]
      have hcls_ne : cls42 (enc42 σ) ≠ 0 := fun h ↦ by
        have h0 : enc42 σ = 0 := (cls42_eq_zero_iff _).1 h
        exact hne (equiv42.injective (h0.trans hσ₀_enc.symm))
      change -8 * g - δ ≤ ℓc (cls42 (enc42 σ))
      generalize hcn : cls42 (enc42 σ) = cn at hcls_ne ⊢
      fin_cases cn
      · exact (hcls_ne rfl).elim
      all_goals simp only [ℓc, sE]; norm_num; linarith)
    (fun x ↦ by
      have hq := qform_rectHam_ge_of_weights g (by decide) (by decide) σ₀
        (fun σ τ ↦ classWeight γ₂ γ₄ η (cls42 (enc42 σ)) (cls42 (enc42 τ)))
        (fun σ τ ↦ classWeight_pos hγ₂ hγ₄ hη _ _)
        (fun σ τ ↦ classWeight_inv _ _) x
      rw [hcouple x] at hq
      change _ ≤ qform ((rowModel 2 g).hamiltonian 4) x at hq
      have hle : ∑ σ : Cfg42, ℓ σ * ‖x σ‖ ^ 2 ≤
          ∑ σ : Cfg42, (-g * (zSum2D σ : ℝ) -
            if σ = σ₀ then 0 else ∑ b : Bond 4 2, if flipB b σ = σ₀ then 0 else
              classWeight γ₂ γ₄ η (cls42 (enc42 σ)) (cls42 (enc42 (flipB b σ)))) * ‖x σ‖ ^ 2 :=
        Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_right (hℓ_le σ) (sq_nonneg _)
      linarith)
  -- Group `∑_{σ ≠ σ₀} exp(-β ℓ σ)` by class `c ∈ {1..6}` and factor out `exp(β (8g + δ))`
  rw [Z, RPRing.partitionFunction_eq_sum]
  refine htr.trans ?_
  have hgroup : ∑ σ ∈ Finset.univ.erase σ₀, Real.exp (-(β * ℓ σ)) =
      12 * Real.exp (-(β * (-4 * g - sE))) +
      8 * Real.exp (-(β * (-6 * g - 4 - 12 * η))) +
      16 * Real.exp (-(β * (-4 * g - 6 / γ₂ - 10))) +
      56 * Real.exp (-(β * (-2 * g - 3 / η - 13))) +
      70 * Real.exp (-(β * (-(6 / γ₄) - 10))) +
      93 * Real.exp (-(β * (2 * g - 16))) := by
    have h1 : ∑ σ ∈ Finset.univ.erase σ₀, Real.exp (-(β * ℓ σ)) =
        ∑ n ∈ Finset.univ.erase (0 : Fin 256), Real.exp (-(β * ℓc (cls42 n))) := by
      refine Finset.sum_equiv equiv42 (fun σ ↦ ?_) (fun σ _ ↦ rfl)
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, equiv42, Equiv.coe_fn_mk]
      exact ⟨fun h heq ↦ h (equiv42.injective (heq.trans hσ₀_enc.symm)),
        fun h heq ↦ h (by rw [heq, hσ₀_enc])⟩
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := cls42) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    have hfib : ∀ c : Fin 7, c ≠ 0 →
        ((Finset.univ.erase (0 : Fin 256)).filter fun n ↦ cls42 n = c).card =
        ((Finset.univ : Finset (Fin 256)).filter fun n ↦ cls42 n = c).card := fun c hc ↦ by
      apply congrArg Finset.card; ext n
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun h0 ↦ hc (by rw [← h, h0]; decide), h⟩⟩
    have hfib0 : ((Finset.univ.erase (0 : Fin 256)).filter fun n ↦ cls42 n = 0) = ∅ := by
      ext n; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.notMem_empty, iff_false, not_and]
      intro hne hcls
      exact hne ((cls42_eq_zero_iff n).1 hcls)
    rw [Fin.sum_univ_seven]
    have hterm : ∀ c : Fin 7,
        ∑ n ∈ (Finset.univ.erase (0 : Fin 256)).filter (fun n ↦ cls42 n = c),
          Real.exp (-(β * ℓc (cls42 n))) =
        (((Finset.univ.erase (0 : Fin 256)).filter (fun n ↦ cls42 n = c)).card : ℝ) *
          Real.exp (-(β * ℓc c)) := fun c ↦ by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun n hn ↦ by rw [(Finset.mem_filter.1 hn).2]
    simp_rw [hterm]
    rw [hfib0, Finset.card_empty, hfib 1 (by decide), hfib 2 (by decide), hfib 3 (by decide),
      hfib 4 (by decide), hfib 5 (by decide), hfib 6 (by decide),
      card_cls42 1, card_cls42 2, card_cls42 3, card_cls42 4, card_cls42 5, card_cls42 6]
    simp only [ℓc, Fin.isValue, Fin.reduceEq, ↓reduceIte, Nat.cast_zero, zero_mul, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  rw [hℓ0, hgroup, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_one]
  have h0eq : Real.exp (-(β * (-8 * g - δ))) = Real.exp (β * (8 * g + δ)) := by
    congr 1; ring
  have hshift : ∀ a : ℝ, Real.exp (-(β * (-8 * g + a))) ≤
      Real.exp (β * (8 * g + δ)) * Real.exp (-(β * a)) := fun a ↦ by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith only [hβ, hδ_pos])
  rw [h0eq]
  have s1 := hshift (4 * g - sE)
  have s2 := hshift (2 * g - 4 - 12 * η)
  have s3 := hshift (4 * g - 6 / γ₂ - 10)
  have s4 := hshift (6 * g - 3 / η - 13)
  have s5 := hshift (8 * g - 6 / γ₄ - 10)
  have s6 := hshift (10 * g - 16)
  have e1 : -8 * g + (4 * g - sE) = -4 * g - sE := by ring
  have e2 : -8 * g + (2 * g - 4 - 12 * η) = -6 * g - 4 - 12 * η := by ring
  have e3 : -8 * g + (4 * g - 6 / γ₂ - 10) = -4 * g - 6 / γ₂ - 10 := by ring
  have e4 : -8 * g + (6 * g - 3 / η - 13) = -2 * g - 3 / η - 13 := by ring
  have e5 : -8 * g + (8 * g - 6 / γ₄ - 10) = -(6 / γ₄) - 10 := by ring
  have e6 : -8 * g + (10 * g - 16) = 2 * g - 16 := by ring
  rw [e1] at s1; rw [e2] at s2; rw [e3] at s3; rw [e4] at s4; rw [e5] at s5; rw [e6] at s6
  linarith only [s1, s2, s3, s4, s5, s6]

end Leaderboard.TwoDim.SquareTFIMBounds
