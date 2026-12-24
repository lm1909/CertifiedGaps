/-
Copyright (c) 2026 thermal-mpo-gap contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: thermal-mpo-gap contributors
-/
import Leaderboard.TailEnclosure
import CertifiedGaps.Heisenberg.BoundaryThermal

/-!
# Rational certificates for the tail enclosure

`TailEnclosure.sum_exp_enclosure` encloses `∑ᵢ exp (-β Eᵢ)` from eigenvalue windows and a bound
on the sum at a smaller `β'`. Here the data are rational and the conditions decidable:

* `Level`: a window `(c - ρ, c + ρ)` with a number `m` of eigenvalues claimed inside;
* `LevelEnclosure`: the levels, the two inverse temperatures with `β / β' = p / q`, an energy
  shift, the bound `U` at `β'`, a bound `T` on the tail, and the claimed interval `[lo, hi]`;
* `LevelEnclosure.Valid`: the windows are pairwise separated, the exponentials are enclosed by
  the Taylor bounds `expLo`, `expHi` of `CertifiedGaps.SpinOneHeisenberg.BoundaryThermal`,
  `(U - listed')^p ≤ T^q`, and `[lo, hi]` contains the resulting interval.

`LevelEnclosure.sum_mem` and `LevelEnclosure.gibbsTrace_mem` state the enclosure. The spectral
inputs that remain are the window counts `m ≤ #{i | |Eᵢ - c| < ρ}` (from Ritz vectors by
`TailEnclosure.card_le_card_window`) and the one bound `U`.
-/

open Finset

namespace Leaderboard

open CertifiedGaps CertifiedGaps.SpinOneHeisenberg.BoundaryThermal TailEnclosure

/-! ### The exponential on `[-40, 40]` -/

/-- A nonnegative rational lower bound of `e^y` for `|y| ≤ 40`. -/
def expLo2 (y : ℚ) : ℚ := max 0 (expLo (y / 2)) ^ 2

/-- A rational upper bound of `e^y` for `|y| ≤ 40`. -/
def expHi2 (y : ℚ) : ℚ := expHi (y / 2) ^ 2

theorem expLo2_nonneg (y : ℚ) : 0 ≤ expLo2 y := sq_nonneg _

theorem exp_mem_expLo2_expHi2 {y : ℚ} (hy : |y| ≤ 40) :
    (expLo2 y : ℝ) ≤ Real.exp y ∧ Real.exp y ≤ expHi2 y := by
  have hy2 : |y / 2| ≤ 20 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 2)]
    linarith
  obtain ⟨h1, h2⟩ := exp_mem_expLo_expHi hy2
  have he : Real.exp (y : ℝ) = Real.exp ((y / 2 : ℚ) : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hpos := Real.exp_pos ((y / 2 : ℚ) : ℝ)
  rw [he]
  unfold expLo2 expHi2
  push_cast at h1 h2 hpos ⊢
  exact ⟨pow_le_pow_left₀ (le_max_left _ _) (max_le hpos.le h1) 2,
    pow_le_pow_left₀ hpos.le h2 2⟩

/-! ### The exponential on `(-∞, 40]` -/

/-- A nonnegative rational lower bound of `e^y` for `y ≤ 40`: `0` below `-40`. -/
def expLoT (y : ℚ) : ℚ := if y < -40 then 0 else expLo2 y

/-- A rational upper bound of `e^y` for `y ≤ 40`: the bound of `e^{-40}` below `-40`. -/
def expHiT (y : ℚ) : ℚ := if y < -40 then expHi2 (-40) else expHi2 y

theorem exp_mem_expLoT_expHiT {y : ℚ} (hy : y ≤ 40) :
    (expLoT y : ℝ) ≤ Real.exp y ∧ Real.exp y ≤ expHiT y := by
  unfold expLoT expHiT
  split_ifs with h
  · have h40 := (exp_mem_expLo2_expHi2 (y := -40) (by norm_num)).2
    have hy' : (y : ℝ) ≤ ((-40 : ℚ) : ℝ) := by exact_mod_cast h.le
    exact ⟨by simpa using (Real.exp_pos (y : ℝ)).le, (Real.exp_le_exp.2 hy').trans h40⟩
  · exact exp_mem_expLo2_expHi2 (abs_le.2 ⟨not_lt.1 h, hy⟩)

/-! ### Certificates -/

/-- A window `(c - ρ, c + ρ)` with `m` eigenvalues claimed inside. -/
structure Level where
  /-- The center. -/
  c : ℚ
  /-- The radius. -/
  ρ : ℚ
  /-- The number of eigenvalues. -/
  m : ℕ
  deriving DecidableEq

/-- The rational data of a tail enclosure of `e^{-β s} ∑ᵢ e^{-β Eᵢ}`. -/
structure LevelEnclosure where
  /-- The windows. -/
  levels : List Level
  /-- The inverse temperature of the enclosure. -/
  β : ℚ
  /-- The smaller inverse temperature of the bound `U`. -/
  β' : ℚ
  /-- Numerator of `β / β'`. -/
  p : ℕ
  /-- Denominator of `β / β'`. -/
  q : ℕ
  /-- The energy shift `s`. -/
  shift : ℚ
  /-- The bound on `e^{-β' s} ∑ᵢ e^{-β' Eᵢ}`. -/
  U : ℚ
  /-- The bound on the weight at `β` of the levels not listed. -/
  T : ℚ
  /-- The claimed lower bound. -/
  lo : ℚ
  /-- The claimed upper bound. -/
  hi : ℚ

namespace LevelEnclosure

variable (C : LevelEnclosure)

/-- The exponent of the lower weight of a level at inverse temperature `b`. -/
def argLo (b : ℚ) (l : Level) : ℚ := -(b * (l.c + C.shift + l.ρ))

/-- The exponent of the upper weight of a level at inverse temperature `b`. -/
def argHi (b : ℚ) (l : Level) : ℚ := -(b * (l.c + C.shift - l.ρ))

/-- The lower bound on the listed weight at inverse temperature `b`. -/
def listedLo (b : ℚ) : ℚ := (C.levels.map fun l ↦ (l.m : ℚ) * expLoT (C.argLo b l)).sum

/-- The upper bound on the listed weight at inverse temperature `b`. -/
def listedHi (b : ℚ) : ℚ := (C.levels.map fun l ↦ (l.m : ℚ) * expHiT (C.argHi b l)).sum

/-- The rational conditions of a tail enclosure. -/
def Valid : Prop :=
  0 < C.β' ∧ C.β' ≤ C.β ∧ 0 < C.q ∧ C.β * C.q = C.β' * C.p ∧
    C.levels.Pairwise (fun l l' ↦ l.ρ + l'.ρ ≤ |l.c - l'.c|) ∧
    (∀ l ∈ C.levels, C.argLo C.β l ≤ 40 ∧ C.argHi C.β l ≤ 40 ∧ C.argLo C.β' l ≤ 40) ∧
    0 ≤ C.T ∧ (C.U - C.listedLo C.β') ^ C.p ≤ C.T ^ C.q ∧
    C.lo ≤ C.listedLo C.β ∧ C.listedHi C.β + C.T ≤ C.hi

instance : Decidable C.Valid := by unfold Valid; infer_instance

variable {C}

theorem sum_fin_eq (f : Level → ℝ) :
    ∑ j : Fin C.levels.length, f C.levels[j.1] = (C.levels.map f).sum :=
  Fin.sum_univ_fun_getElem C.levels f

theorem cast_listedLo (b : ℚ) :
    (C.listedLo b : ℝ) = (C.levels.map fun l ↦ (l.m : ℝ) * (expLoT (C.argLo b l) : ℝ)).sum := by
  rw [listedLo, Rat.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun l _ ↦ ?_
  simp

theorem cast_listedHi (b : ℚ) :
    (C.listedHi b : ℝ) = (C.levels.map fun l ↦ (l.m : ℝ) * (expHiT (C.argHi b l) : ℝ)).sum := by
  rw [listedHi, Rat.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun l _ ↦ ?_
  simp

/-- **The rational tail enclosure.** For real numbers `E i`, if every listed window contains at
least its claimed number of them and `e^{-β' s} ∑ᵢ e^{-β' Eᵢ} ≤ U`, then
`lo ≤ e^{-β s} ∑ᵢ e^{-β Eᵢ} ≤ hi`. -/
theorem sum_mem (hC : C.Valid) {ι : Type*} [Fintype ι] (E : ι → ℝ)
    (hcount : ∀ l ∈ C.levels, l.m ≤ (window E l.c l.ρ).card)
    (hU : ∑ i, Real.exp (-(C.β' * (E i + C.shift))) ≤ C.U) :
    (C.lo : ℝ) ≤ ∑ i, Real.exp (-(C.β * (E i + C.shift))) ∧
      ∑ i, Real.exp (-(C.β * (E i + C.shift))) ≤ C.hi := by
  obtain ⟨hβ', hβ, hq, hpq, hsep, harg, hT, hD, hlo, hhi⟩ := hC
  have hβ'r : (0 : ℝ) < C.β' := by exact_mod_cast hβ'
  have hβr : (C.β' : ℝ) ≤ C.β := by exact_mod_cast hβ
  set L := C.levels with hL
  -- The windows and counts in the form of `sum_exp_enclosure`, for the shifted energies.
  have hsep' : ∀ j l : Fin L.length, j ≠ l →
      ((L[j.1].ρ : ℝ) + L[l.1].ρ ≤ |((L[j.1].c : ℝ) + C.shift) - (L[l.1].c + C.shift)|) := by
    intro j l hjl
    rw [add_sub_add_right_eq_sub]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjl) with h | h
    · have := List.pairwise_iff_getElem.1 hsep j.1 l.1 j.2 l.2 h
      exact_mod_cast this
    · have := List.pairwise_iff_getElem.1 hsep l.1 j.1 l.2 j.2 h
      rw [abs_sub_comm, add_comm]
      exact_mod_cast this
  have hcount' : ∀ j : Fin L.length, L[j.1].m ≤
      (window (fun i ↦ E i + C.shift) ((L[j.1].c : ℝ) + C.shift) L[j.1].ρ).card := by
    intro j
    have h := hcount L[j.1] (List.getElem_mem j.2)
    have hw : window (fun i ↦ E i + C.shift) ((L[j.1].c : ℝ) + C.shift) L[j.1].ρ =
        window E L[j.1].c L[j.1].ρ := by
      ext i
      rw [mem_window, mem_window, add_sub_add_right_eq_sub]
    rwa [hw]
  have main (b : ℝ) (hb : (C.β' : ℝ) ≤ b) := sum_exp_enclosure (fun i ↦ E i + C.shift)
    (fun j : Fin L.length ↦ (L[j.1].c : ℝ) + C.shift) (fun j ↦ (L[j.1].ρ : ℝ))
    (fun j ↦ L[j.1].m) hsep' hcount' hβ'r hb hU
  obtain ⟨h1, h2⟩ := main C.β hβr
  obtain ⟨h1', -⟩ := main C.β' le_rfl
  rw [sum_fin_eq (C := C) (fun l ↦ (l.m : ℝ) * Real.exp (-(C.β * ((l.c : ℝ) + C.shift + l.ρ))))]
    at h1
  rw [sum_fin_eq (C := C) (fun l ↦ (l.m : ℝ) * Real.exp (-(C.β * ((l.c : ℝ) + C.shift - l.ρ)))),
    sum_fin_eq (C := C)
      (fun l ↦ (l.m : ℝ) * Real.exp (-(C.β' * ((l.c : ℝ) + C.shift + l.ρ))))] at h2
  rw [sum_fin_eq (C := C)
    (fun l ↦ (l.m : ℝ) * Real.exp (-(C.β' * ((l.c : ℝ) + C.shift + l.ρ))))] at h1'
  -- Rational bounds on the listed weights.
  have eLo (b : ℚ) (hb : ∀ l ∈ L, C.argLo b l ≤ 40) : (C.listedLo b : ℝ) ≤
      (L.map fun l ↦ (l.m : ℝ) * Real.exp (-(b * ((l.c : ℝ) + C.shift + l.ρ)))).sum := by
    rw [cast_listedLo]
    refine List.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have := (exp_mem_expLoT_expHiT (hb l hl)).1
    simpa [argLo] using this
  have eHi : (L.map fun l ↦ (l.m : ℝ) * Real.exp (-(C.β * ((l.c : ℝ) + C.shift - l.ρ)))).sum ≤
      C.listedHi C.β := by
    rw [cast_listedHi]
    refine List.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have := (exp_mem_expLoT_expHiT (harg l hl).2.1).2
    simpa [argHi] using this
  have hlo' : (C.lo : ℝ) ≤ C.listedLo C.β := by exact_mod_cast hlo
  have hhi' : (C.listedHi C.β : ℝ) + C.T ≤ C.hi := by exact_mod_cast hhi
  refine ⟨hlo'.trans ((eLo C.β fun l hl ↦ (harg l hl).1).trans h1), h2.trans ?_⟩
  -- The tail: `D ^ (β / β') ≤ T`.
  set Dr := (C.U : ℝ) -
    (L.map fun l ↦ (l.m : ℝ) * Real.exp (-(C.β' * ((l.c : ℝ) + C.shift + l.ρ)))).sum with hDr
  have hDr0 : 0 ≤ Dr := by
    have := h1'.trans hU
    linarith
  have hDle : Dr ≤ (C.U : ℝ) - C.listedLo C.β' := by
    have := eLo C.β' fun l hl ↦ (harg l hl).2.2
    linarith
  have hq' : (0 : ℝ) < C.q := by exact_mod_cast hq
  have hexp : (C.β : ℝ) / C.β' = (C.p : ℝ) * (C.q : ℝ)⁻¹ := by
    have : (C.β : ℝ) * C.q = C.β' * C.p := by exact_mod_cast hpq
    field_simp
    linarith
  have hTr : (0 : ℝ) ≤ C.T := by exact_mod_cast hT
  have hDp : ((C.U : ℝ) - C.listedLo C.β') ^ C.p ≤ (C.T : ℝ) ^ C.q := by exact_mod_cast hD
  have htail : Dr ^ ((C.β : ℝ) / C.β') ≤ C.T := by
    rw [hexp, Real.rpow_mul hDr0, Real.rpow_natCast]
    calc (Dr ^ C.p) ^ ((C.q : ℝ)⁻¹) ≤ ((C.T : ℝ) ^ C.q) ^ ((C.q : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg hDr0 _)
            ((pow_le_pow_left₀ hDr0 hDle _).trans hDp) (inv_nonneg.2 hq'.le)
      _ = C.T := Real.pow_rpow_inv_natCast hTr hq.ne'
  linarith

/-- **The rational tail enclosure of a Gibbs trace.** For a Hermitian `H`, if every listed
window contains at least its claimed number of eigenvalues and
`e^{-β' s} Tr e^{-β' H} ≤ U`, then `lo ≤ e^{-β s} Tr e^{-β H} ≤ hi`. -/
theorem gibbsTrace_mem (hC : C.Valid) {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (hcount : ∀ l ∈ C.levels, l.m ≤ (window hH.eigenvalues l.c l.ρ).card)
    (hU : Real.exp (-(C.β' * C.shift)) * gibbsTrace H C.β' ≤ C.U) :
    (C.lo : ℝ) ≤ Real.exp (-(C.β * C.shift)) * gibbsTrace H C.β ∧
      Real.exp (-(C.β * C.shift)) * gibbsTrace H C.β ≤ C.hi := by
  have e (b : ℝ) : Real.exp (-(b * C.shift)) * gibbsTrace H b =
      ∑ i, Real.exp (-(b * (hH.eigenvalues i + C.shift))) := by
    rw [gibbsTrace_eq_sum hH, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← Real.exp_add]
    ring_nf
  rw [e] at hU ⊢
  exact sum_mem hC hH.eigenvalues hcount hU

end LevelEnclosure

end Leaderboard
