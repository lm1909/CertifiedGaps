/-
Copyright (c) 2026 thermal-mpo-gap contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: thermal-mpo-gap contributors
-/
import Leaderboard.TailEnclosure
import CertifiedGaps.Heisenberg.BoundaryThermal

/-!
# The tail enclosure in fixed-point arithmetic

`LevelEnclosure` evaluates every Boltzmann weight as a rational Taylor polynomial, which costs
the kernel about 50 ms and 3 MB per weight. Here the same enclosure is evaluated in natural
numbers: windows have integer endpoints in units `1/S`, weights are natural numbers in units
`1/wscale`, and each step of the Horner form of the Taylor polynomial is rounded down (for a
lower bound) or up (for an upper bound). The kernel then needs about 1 ms per weight.

* `loAux`, `hiAux`: the rounded Horner recursions, with `loAux_le` and `le_hiAux`;
* `expLoN`, `expHiN`: bounds on `wscale · e^{±p/q}` (`expLoN_le`, `le_expHiN`);
* `Window`, `FixedEnclosure`, `FixedEnclosure.Valid`: the data and the decidable conditions;
* `FixedEnclosure.sum_mem`, `FixedEnclosure.gibbsTrace_mem`: the enclosure.
-/

open Finset

namespace Leaderboard

open CertifiedGaps CertifiedGaps.SpinOneHeisenberg.BoundaryThermal TailEnclosure

/-! ### Fixed-point exponentials -/

/-- The scale of the fixed-point weights. -/
def wscale : ℕ := 10 ^ 30

theorem wscale_pos : 0 < wscale := by decide

/-- Horner form of `wscale · ∑_{j<k} xʲ/j! + a xᵏ/k!` for `x = p/q`, rounded down. -/
def loAux (p q : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | k + 1, a => loAux p q k (wscale + p * a / (q * (k + 1)))

/-- Horner form of `wscale · ∑_{j<k} xʲ/j! + a xᵏ/k!` for `x = p/q`, rounded up. -/
def hiAux (p q : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | k + 1, a => hiAux p q k (wscale + p * a / (q * (k + 1)) + 1)

theorem natCast_div_lt (m n : ℕ) : (m : ℝ) / n ≤ ((m / n : ℕ) : ℝ) + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn']
    have h : (m : ℝ) < (n : ℝ) * (((m / n : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ m hn
    rw [mul_comm] at h
    exact h.le

/-- One Horner step in exact arithmetic. -/
theorem horner_step (x a : ℝ) (k : ℕ) :
    x * a / (k + 1) * (x ^ k / (k.factorial : ℝ)) = a * x ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem loAux_le (p q : ℕ) (hq : 0 < q) (k a : ℕ) :
    (loAux p q k a : ℝ) ≤ wscale * ∑ j ∈ range k, ((p : ℝ) / q) ^ j / (j.factorial : ℝ) +
      a * ((p : ℝ) / q) ^ k / (k.factorial : ℝ) := by
  induction k generalizing a with
  | zero => simp [loAux]
  | succ k ih =>
    rw [loAux]
    refine (ih _).trans ?_
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have ht0 : 0 ≤ ((p : ℝ) / q) ^ k / (k.factorial : ℝ) := by positivity
    have hfl : ((p * a / (q * (k + 1)) : ℕ) : ℝ) ≤ (p : ℝ) / q * a / (k + 1) := by
      refine Nat.cast_div_le.trans (le_of_eq ?_)
      push_cast
      field_simp
    have e := horner_step ((p : ℝ) / q) a k
    rw [sum_range_succ]
    push_cast
    have := mul_le_mul_of_nonneg_right hfl ht0
    rw [e] at this
    have e2 : ((wscale : ℝ) + ((p * a / (q * (k + 1)) : ℕ) : ℝ)) * ((p : ℝ) / q) ^ k /
        (k.factorial : ℝ) = wscale * (((p : ℝ) / q) ^ k / (k.factorial : ℝ)) +
          ((p * a / (q * (k + 1)) : ℕ) : ℝ) * (((p : ℝ) / q) ^ k / (k.factorial : ℝ)) := by ring
    rw [e2]
    linarith

theorem le_hiAux (p q : ℕ) (hq : 0 < q) (k a : ℕ) :
    wscale * ∑ j ∈ range k, ((p : ℝ) / q) ^ j / (j.factorial : ℝ) +
      a * ((p : ℝ) / q) ^ k / (k.factorial : ℝ) ≤ (hiAux p q k a : ℝ) := by
  induction k generalizing a with
  | zero => simp [hiAux]
  | succ k ih =>
    rw [hiAux]
    refine le_trans ?_ (ih _)
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have ht0 : 0 ≤ ((p : ℝ) / q) ^ k / (k.factorial : ℝ) := by positivity
    have hfl : (p : ℝ) / q * a / (k + 1) ≤ ((p * a / (q * (k + 1)) : ℕ) : ℝ) + 1 := by
      refine le_trans (le_of_eq ?_) (natCast_div_lt (p * a) (q * (k + 1)))
      push_cast
      field_simp
    have e := horner_step ((p : ℝ) / q) a k
    rw [sum_range_succ]
    push_cast
    have := mul_le_mul_of_nonneg_right hfl ht0
    rw [e] at this
    have e2 : ((wscale : ℝ) + ((p * a / (q * (k + 1)) : ℕ) : ℝ) + 1) * ((p : ℝ) / q) ^ k /
        (k.factorial : ℝ) = wscale * (((p : ℝ) / q) ^ k / (k.factorial : ℝ)) +
          (((p * a / (q * (k + 1)) : ℕ) : ℝ) + 1) * (((p : ℝ) / q) ^ k / (k.factorial : ℝ)) := by
      ring
    rw [e2]
    linarith

theorem wscale_le_loAux (p q : ℕ) (k a : ℕ) (ha : wscale ≤ a) : wscale ≤ loAux p q k a := by
  induction k generalizing a with
  | zero => simpa [loAux] using ha
  | succ k ih => rw [loAux]; exact ih _ (Nat.le_add_right _ _)

/-- `loAux p q 40 wscale ≤ wscale · e^{p/q}`. -/
theorem loAux_le_exp (p q : ℕ) (hq : 0 < q) :
    (loAux p q 40 wscale : ℝ) ≤ wscale * Real.exp ((p : ℝ) / q) := by
  have h := loAux_le p q hq 40 wscale
  have hx : (0 : ℝ) ≤ (p : ℝ) / q := by positivity
  have hs := Real.sum_le_exp_of_nonneg hx 41
  rw [sum_range_succ] at hs
  have hw : (0 : ℝ) ≤ wscale := by positivity
  have := mul_le_mul_of_nonneg_left hs hw
  rw [mul_add] at this
  have e : (wscale : ℝ) * ((p : ℝ) / q) ^ 40 / (Nat.factorial 40 : ℝ) =
      wscale * (((p : ℝ) / q) ^ 40 / (Nat.factorial 40 : ℝ)) := by ring
  rw [e] at h
  linarith

/-- `wscale · e^{p/q} ≤ hiAux p q 40 (2 wscale)` for `p/q ≤ 20`. -/
theorem exp_le_hiAux (p q : ℕ) (hq : 0 < q) (h20 : p ≤ 20 * q) :
    wscale * Real.exp ((p : ℝ) / q) ≤ (hiAux p q 40 (2 * wscale) : ℝ) := by
  have h := le_hiAux p q hq 40 (2 * wscale)
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hy0 : (0 : ℚ) ≤ (p : ℚ) / q := by positivity
  have hy : (p : ℚ) / q ≤ 20 := by
    rw [div_le_iff₀ hq']
    exact_mod_cast h20
  have ht := (exp_mem_taylor hy0 hy).2
  rw [taylorQ_cast, sum_range_succ] at ht
  push_cast at ht h
  have hw : (0 : ℝ) ≤ wscale := by positivity
  have := mul_le_mul_of_nonneg_left ht hw
  have e : (2 * (wscale : ℝ)) * ((p : ℝ) / q) ^ 40 / (Nat.factorial 40 : ℝ) =
      wscale * (((p : ℝ) / q) ^ 40 / (Nat.factorial 40 : ℝ) +
        ((p : ℝ) / q) ^ 40 / (Nat.factorial 40 : ℝ)) := by ring
  rw [e] at h
  linarith [mul_add (wscale : ℝ) (∑ j ∈ range 40, ((p : ℝ) / q) ^ j / (j.factorial : ℝ))
    (((p : ℝ) / q) ^ 40 / (Nat.factorial 40 : ℝ)),
    mul_add (wscale : ℝ) (∑ j ∈ range 40, ((p : ℝ) / q) ^ j / (j.factorial : ℝ) +
      ((p : ℝ) / q) ^ 40 / (Nat.factorial 40 : ℝ)) (((p : ℝ) / q) ^ 40 / (Nat.factorial 40 : ℝ)),
    mul_add (wscale : ℝ) (((p : ℝ) / q) ^ 40 / (Nat.factorial 40 : ℝ))
      (((p : ℝ) / q) ^ 40 / (Nat.factorial 40 : ℝ))]

/-- A lower bound of `wscale · e^{-p/q}` (if `neg`) or of `wscale · e^{p/q}`. -/
def expLoN (neg : Bool) (p q : ℕ) : ℕ :=
  if neg then
    if 40 * q < p then 0 else wscale ^ 3 / hiAux p (2 * q) 40 (2 * wscale) ^ 2
  else loAux p (2 * q) 40 wscale ^ 2 / wscale

/-- An upper bound of `wscale · e^{-p/q}` (if `neg`) or of `wscale · e^{p/q}` (for
`p/q ≤ 40`). -/
def expHiN (neg : Bool) (p q : ℕ) : ℕ :=
  if neg then wscale ^ 3 / loAux p (2 * q) 40 wscale ^ 2 + 1
  else hiAux p (2 * q) 40 (2 * wscale) ^ 2 / wscale + 1

/-- The exponent `∓p/q`. -/
noncomputable def sgnExp (neg : Bool) (p q : ℕ) : ℝ := if neg then -((p : ℝ) / q) else (p : ℝ) / q

theorem exp_half_sq (p q : ℕ) :
    Real.exp ((p : ℝ) / q) = Real.exp ((p : ℝ) / (2 * (q : ℝ))) ^ 2 := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  by_cases hq : (q : ℝ) = 0
  · simp [hq]
  · field_simp

theorem expLoN_le (neg : Bool) (p q : ℕ) (hq : 0 < q) :
    (expLoN neg p q : ℝ) ≤ wscale * Real.exp (sgnExp neg p q) := by
  have h2q : 0 < 2 * q := by omega
  have hw : (0 : ℝ) < wscale := by exact_mod_cast wscale_pos
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (p : ℝ) / (2 * (q : ℝ)) := ⟨_, rfl⟩
  have hex : 0 < Real.exp x := Real.exp_pos x
  unfold expLoN sgnExp
  rcases neg with _ | _
  · -- positive exponent
    simp only [Bool.false_eq_true, ite_false]
    have hL := loAux_le_exp p (2 * q) h2q
    push_cast at hL
    rw [← hx] at hL
    have hL0 : (0 : ℝ) ≤ loAux p (2 * q) 40 wscale := by positivity
    rw [exp_half_sq, ← hx]
    refine Nat.cast_div_le.trans ?_
    push_cast
    rw [div_le_iff₀ hw]
    calc (loAux p (2 * q) 40 wscale : ℝ) ^ 2 ≤ (wscale * Real.exp x) ^ 2 :=
          pow_le_pow_left₀ hL0 hL 2
      _ = wscale * Real.exp x ^ 2 * wscale := by ring
  · simp only [ite_true]
    split_ifs with h40
    · simp only [Nat.cast_zero]
      positivity
    · have hU := exp_le_hiAux p (2 * q) h2q (by omega)
      rw [Real.exp_neg, exp_half_sq, ← hx]
      refine Nat.cast_div_le.trans ?_
      push_cast
      have hU' : (wscale : ℝ) * Real.exp x ≤ hiAux p (2 * q) 40 (2 * wscale) := by
        push_cast at hU
        rw [← hx] at hU
        exact hU
      have hpos : 0 < (wscale : ℝ) * Real.exp x := by positivity
      have hU0 : (0 : ℝ) < hiAux p (2 * q) 40 (2 * wscale) := hpos.trans_le hU'
      rw [div_le_iff₀ (by positivity)]
      have hsq : ((wscale : ℝ) * Real.exp x) ^ 2 ≤
          (hiAux p (2 * q) 40 (2 * wscale) : ℝ) ^ 2 := pow_le_pow_left₀ hpos.le hU' 2
      have hinv : (wscale : ℝ) * (Real.exp x ^ 2)⁻¹ * ((wscale : ℝ) * Real.exp x) ^ 2 =
          (wscale : ℝ) ^ 3 := by
        field_simp
      calc (wscale : ℝ) ^ 3 = (wscale : ℝ) * (Real.exp x ^ 2)⁻¹ *
            ((wscale : ℝ) * Real.exp x) ^ 2 := hinv.symm
        _ ≤ (wscale : ℝ) * (Real.exp x ^ 2)⁻¹ * (hiAux p (2 * q) 40 (2 * wscale) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)

theorem le_expHiN (neg : Bool) (p q : ℕ) (hq : 0 < q) (h : neg = false → p ≤ 40 * q) :
    wscale * Real.exp (sgnExp neg p q) ≤ (expHiN neg p q : ℝ) := by
  have h2q : 0 < 2 * q := by omega
  have hw : (0 : ℝ) < wscale := by exact_mod_cast wscale_pos
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (p : ℝ) / (2 * (q : ℝ)) := ⟨_, rfl⟩
  have hex : 0 < Real.exp x := Real.exp_pos x
  unfold expHiN sgnExp
  rcases neg with _ | _
  · simp only [Bool.false_eq_true, ite_false]
    have hU := exp_le_hiAux p (2 * q) h2q (by have := h rfl; omega)
    have hU' : (wscale : ℝ) * Real.exp x ≤ hiAux p (2 * q) 40 (2 * wscale) := by
      push_cast at hU
      rw [← hx] at hU
      exact hU
    have hpos : 0 < (wscale : ℝ) * Real.exp x := by positivity
    rw [exp_half_sq, ← hx]
    push_cast
    refine le_trans ?_ (by
      have := natCast_div_lt (hiAux p (2 * q) 40 (2 * wscale) ^ 2) wscale
      push_cast at this
      exact this)
    rw [le_div_iff₀ hw]
    calc (wscale : ℝ) * Real.exp x ^ 2 * wscale = ((wscale : ℝ) * Real.exp x) ^ 2 := by ring
      _ ≤ (hiAux p (2 * q) 40 (2 * wscale) : ℝ) ^ 2 := pow_le_pow_left₀ hpos.le hU' 2
  · simp only [ite_true]
    have hL := loAux_le_exp p (2 * q) h2q
    have hL' : (loAux p (2 * q) 40 wscale : ℝ) ≤ wscale * Real.exp x := by
      push_cast at hL
      rw [← hx] at hL
      exact hL
    have hLpos : (0 : ℝ) < loAux p (2 * q) 40 wscale :=
      hw.trans_le (by exact_mod_cast wscale_le_loAux p (2 * q) 40 wscale le_rfl)
    rw [Real.exp_neg, exp_half_sq, ← hx]
    push_cast
    refine le_trans ?_ (by
      have := natCast_div_lt (wscale ^ 3) (loAux p (2 * q) 40 wscale ^ 2)
      push_cast at this
      exact this)
    rw [le_div_iff₀ (by positivity)]
    have hsq : (loAux p (2 * q) 40 wscale : ℝ) ^ 2 ≤ ((wscale : ℝ) * Real.exp x) ^ 2 :=
      pow_le_pow_left₀ hLpos.le hL' 2
    have hinv : (wscale : ℝ) * (Real.exp x ^ 2)⁻¹ * ((wscale : ℝ) * Real.exp x) ^ 2 =
        (wscale : ℝ) ^ 3 := by
      field_simp
    calc (wscale : ℝ) * (Real.exp x ^ 2)⁻¹ * (loAux p (2 * q) 40 wscale : ℝ) ^ 2 ≤
          (wscale : ℝ) * (Real.exp x ^ 2)⁻¹ * ((wscale : ℝ) * Real.exp x) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (wscale : ℝ) ^ 3 := hinv

/-! ### Weights of window endpoints -/

/-- A lower bound of `wscale · e^{-(bn/bd)(e/S)}`. -/
def wLo (bn bd S : ℕ) (e : ℤ) : ℕ := expLoN (decide (0 ≤ e)) (bn * e.natAbs) (bd * S)

/-- An upper bound of `wscale · e^{-(bn/bd)(e/S)}`, for `-(bn/bd)(e/S) ≤ 40`. -/
def wHi (bn bd S : ℕ) (e : ℤ) : ℕ := expHiN (decide (0 ≤ e)) (bn * e.natAbs) (bd * S)

theorem sgnExp_endpoint (bn bd S : ℕ) (e : ℤ) :
    sgnExp (decide (0 ≤ e)) (bn * e.natAbs) (bd * S) = -((bn : ℝ) / bd * ((e : ℝ) / S)) := by
  unfold sgnExp
  have habs : ((e.natAbs : ℕ) : ℝ) = |(e : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  by_cases he : 0 ≤ e
  · have he' : (0 : ℝ) ≤ e := by exact_mod_cast he
    simp only [he, decide_true, ite_true]
    push_cast
    rw [habs, abs_of_nonneg he']
    by_cases hb : (bd : ℝ) = 0
    · simp [hb]
    by_cases hS : (S : ℝ) = 0
    · simp [hS]
    field_simp
  · have he' : (e : ℝ) < 0 := by exact_mod_cast not_le.1 he
    simp only [he, decide_false, Bool.false_eq_true, ite_false]
    push_cast
    rw [habs, abs_of_neg he']
    by_cases hb : (bd : ℝ) = 0
    · simp [hb]
    by_cases hS : (S : ℝ) = 0
    · simp [hS]
    field_simp

theorem wLo_le {bn bd S : ℕ} (hbd : 0 < bd) (hS : 0 < S) (e : ℤ) :
    (wLo bn bd S e : ℝ) ≤ wscale * Real.exp (-((bn : ℝ) / bd * ((e : ℝ) / S))) := by
  rw [← sgnExp_endpoint]
  exact expLoN_le _ _ _ (Nat.mul_pos hbd hS)

theorem le_wHi {bn bd S : ℕ} (hbd : 0 < bd) (hS : 0 < S) (e : ℤ)
    (h : e < 0 → bn * e.natAbs ≤ 40 * (bd * S)) :
    wscale * Real.exp (-((bn : ℝ) / bd * ((e : ℝ) / S))) ≤ (wHi bn bd S e : ℝ) := by
  rw [← sgnExp_endpoint]
  refine le_expHiN _ _ _ (Nat.mul_pos hbd hS) fun hneg ↦ h ?_
  simpa using hneg

/-! ### Certificates -/

/-- The open window `(lo/S, hi/S)` with `m` eigenvalues claimed inside. -/
structure Window where
  /-- The lower endpoint in units `1/S`. -/
  lo : ℤ
  /-- The upper endpoint in units `1/S`. -/
  hi : ℤ
  /-- The number of eigenvalues. -/
  m : ℕ
  deriving DecidableEq

/-- The center of a window. -/
def Window.c (S : ℕ) (w : Window) : ℚ := ((w.lo + w.hi : ℤ) : ℚ) / (2 * S)

/-- The radius of a window. -/
def Window.ρ (S : ℕ) (w : Window) : ℚ := ((w.hi - w.lo : ℤ) : ℚ) / (2 * S)

/-- The windows are nonempty intervals in increasing order, starting at or above `b`. -/
def sortedFrom (b : ℤ) : List Window → Prop
  | [] => True
  | w :: l => b ≤ w.lo ∧ w.lo ≤ w.hi ∧ sortedFrom w.hi l

instance decSortedFrom : ∀ (b : ℤ) (l : List Window), Decidable (sortedFrom b l)
  | _, [] => isTrue trivial
  | b, w :: l =>
    haveI := decSortedFrom w.hi l
    inferInstanceAs (Decidable (b ≤ w.lo ∧ w.lo ≤ w.hi ∧ sortedFrom w.hi l))

theorem sortedFrom_bounds {b : ℤ} {l : List Window} (h : sortedFrom b l) :
    ∀ w ∈ l, b ≤ w.lo ∧ w.lo ≤ w.hi := by
  induction l generalizing b with
  | nil => simp
  | cons w l ih =>
    obtain ⟨h1, h2, h3⟩ := h
    intro w' hw'
    rcases List.mem_cons.1 hw' with rfl | hmem
    · exact ⟨h1, h2⟩
    · obtain ⟨h4, h5⟩ := ih h3 w' hmem
      exact ⟨by omega, h5⟩

theorem sortedFrom_pairwise {b : ℤ} {l : List Window} (h : sortedFrom b l) :
    l.Pairwise fun w w' ↦ w.hi ≤ w'.lo := by
  induction l generalizing b with
  | nil => exact List.Pairwise.nil
  | cons w l ih =>
    obtain ⟨-, -, h3⟩ := h
    exact List.Pairwise.cons (fun w' hw' ↦ (sortedFrom_bounds h3 w' hw').1) (ih h3)

/-- The integer data of a tail enclosure of `e^{-β s} ∑ᵢ e^{-β Eᵢ}`, with `β = bn/bd`,
`β' = bn'/bd'` and the shift `s = shift/S`. -/
structure FixedEnclosure where
  /-- The windows, in increasing order. -/
  windows : List Window
  /-- The energy unit is `1/S`. -/
  S : ℕ
  /-- The energy shift in units `1/S`. -/
  shift : ℤ
  /-- Numerator of `β`. -/
  bn : ℕ
  /-- Denominator of `β`. -/
  bd : ℕ
  /-- Numerator of `β'`. -/
  bn' : ℕ
  /-- Denominator of `β'`. -/
  bd' : ℕ
  /-- Numerator of `β / β'`. -/
  p : ℕ
  /-- Denominator of `β / β'`. -/
  q : ℕ
  /-- The bound on `e^{-β' s} ∑ᵢ e^{-β' Eᵢ}`. -/
  U : ℚ
  /-- The bound on the weight at `β` of the levels not listed. -/
  T : ℚ
  /-- The claimed lower bound. -/
  lo : ℚ
  /-- The claimed upper bound. -/
  hi : ℚ

namespace FixedEnclosure

variable (C : FixedEnclosure)

/-- The inverse temperature `β`. -/
def β : ℚ := (C.bn : ℚ) / C.bd

/-- The inverse temperature `β'`. -/
def β' : ℚ := (C.bn' : ℚ) / C.bd'

/-- The energy shift. -/
def s : ℚ := (C.shift : ℚ) / C.S

/-- The lower bound on the listed weight at `bn/bd`, in units `1/wscale`. -/
def listedLoN (bn bd : ℕ) : ℕ :=
  (C.windows.map fun w ↦ w.m * wLo bn bd C.S (w.hi + C.shift)).sum

/-- The upper bound on the listed weight at `bn/bd`, in units `1/wscale`. -/
def listedHiN (bn bd : ℕ) : ℕ :=
  (C.windows.map fun w ↦ w.m * wHi bn bd C.S (w.lo + C.shift)).sum

/-- The conditions of a tail enclosure, in integers. -/
def Valid : Prop :=
  0 < C.S ∧ 0 < C.bd ∧ 0 < C.bd' ∧ 0 < C.bn' ∧ 0 < C.q ∧ C.bn' * C.bd ≤ C.bn * C.bd' ∧
    C.bn * C.bd' * C.q = C.bn' * C.bd * C.p ∧
    sortedFrom (C.windows.headD ⟨0, 0, 0⟩).lo C.windows ∧
    (∀ w ∈ C.windows, w.lo + C.shift < 0 →
      C.bn * (w.lo + C.shift).natAbs ≤ 40 * (C.bd * C.S)) ∧
    0 ≤ C.T ∧ (C.U - (C.listedLoN C.bn' C.bd' : ℚ) / wscale) ^ C.p ≤ C.T ^ C.q ∧
    C.lo ≤ (C.listedLoN C.bn C.bd : ℚ) / wscale ∧
    (C.listedHiN C.bn C.bd : ℚ) / wscale + C.T ≤ C.hi

instance : Decidable C.Valid := by unfold Valid; infer_instance

variable {C}

theorem sum_fin_eq (f : Window → ℝ) :
    ∑ j : Fin C.windows.length, f C.windows[j.1] = (C.windows.map f).sum :=
  Fin.sum_univ_fun_getElem C.windows f

theorem cast_c_add_ρ (hS : 0 < C.S) (w : Window) :
    ((w.c C.S : ℚ) : ℝ) + (C.s : ℝ) + ((w.ρ C.S : ℚ) : ℝ) =
      ((w.hi + C.shift : ℤ) : ℝ) / C.S := by
  have hS' : (C.S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  simp only [Window.c, Window.ρ, s]
  push_cast
  field_simp
  ring

theorem cast_c_sub_ρ (hS : 0 < C.S) (w : Window) :
    ((w.c C.S : ℚ) : ℝ) + (C.s : ℝ) - ((w.ρ C.S : ℚ) : ℝ) =
      ((w.lo + C.shift : ℤ) : ℝ) / C.S := by
  have hS' : (C.S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  simp only [Window.c, Window.ρ, s]
  push_cast
  field_simp
  ring

/-- The listed lower weights are below the real ones. -/
theorem listedLoN_le (hS : 0 < C.S) {bn bd : ℕ} (hbd : 0 < bd) :
    (C.listedLoN bn bd : ℝ) / wscale ≤ (C.windows.map fun w ↦ (w.m : ℝ) * Real.exp
      (-((bn : ℝ) / bd * (((w.c C.S : ℚ) : ℝ) + (C.s : ℝ) + ((w.ρ C.S : ℚ) : ℝ))))).sum := by
  have hw : (0 : ℝ) < wscale := by exact_mod_cast wscale_pos
  rw [div_le_iff₀ hw, ← List.sum_map_mul_right, listedLoN, Nat.cast_list_sum, List.map_map]
  refine List.sum_le_sum fun w _ ↦ ?_
  simp only [Function.comp_apply, Nat.cast_mul]
  rw [cast_c_add_ρ hS, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [mul_comm]
  exact wLo_le hbd hS _

/-- The listed upper weights are above the real ones. -/
theorem le_listedHiN (hS : 0 < C.S) {bn bd : ℕ} (hbd : 0 < bd)
    (harg : ∀ w ∈ C.windows, w.lo + C.shift < 0 →
      bn * (w.lo + C.shift).natAbs ≤ 40 * (bd * C.S)) :
    (C.windows.map fun w ↦ (w.m : ℝ) * Real.exp
      (-((bn : ℝ) / bd * (((w.c C.S : ℚ) : ℝ) + (C.s : ℝ) - ((w.ρ C.S : ℚ) : ℝ))))).sum ≤
      (C.listedHiN bn bd : ℝ) / wscale := by
  have hw : (0 : ℝ) < wscale := by exact_mod_cast wscale_pos
  rw [le_div_iff₀ hw, ← List.sum_map_mul_right, listedHiN, Nat.cast_list_sum, List.map_map]
  refine List.sum_le_sum fun w hmem ↦ ?_
  simp only [Function.comp_apply, Nat.cast_mul]
  rw [cast_c_sub_ρ hS, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [mul_comm]
  exact le_wHi hbd hS _ (harg w hmem)

/-- **The fixed-point tail enclosure.** For real numbers `E i`, if every listed window contains
at least its claimed number of them and `e^{-β' s} ∑ᵢ e^{-β' Eᵢ} ≤ U`, then
`lo ≤ e^{-β s} ∑ᵢ e^{-β Eᵢ} ≤ hi`. -/
theorem sum_mem (hC : C.Valid) {ι : Type*} [Fintype ι] (E : ι → ℝ)
    (hcount : ∀ w ∈ C.windows, w.m ≤ (window E (w.c C.S) (w.ρ C.S)).card)
    (hU : ∑ i, Real.exp (-(C.β' * (E i + C.s))) ≤ C.U) :
    (C.lo : ℝ) ≤ ∑ i, Real.exp (-(C.β * (E i + C.s))) ∧
      ∑ i, Real.exp (-(C.β * (E i + C.s))) ≤ C.hi := by
  obtain ⟨hS, hbd, hbd', hbn', hq, hββ, hpq, hsort, harg, hT, hD, hlo, hhi⟩ := hC
  have hSr : (0 : ℝ) < C.S := by exact_mod_cast hS
  have hbdr : (0 : ℝ) < C.bd := by exact_mod_cast hbd
  have hbdr' : (0 : ℝ) < C.bd' := by exact_mod_cast hbd'
  have hβ'r : (0 : ℝ) < C.β' := by
    have : (0 : ℝ) < C.bn' := by exact_mod_cast hbn'
    simp only [β']
    push_cast
    positivity
  have hβr : (C.β' : ℝ) ≤ C.β := by
    simp only [β', β]
    push_cast
    rw [div_le_div_iff₀ hbdr' hbdr]
    exact_mod_cast hββ
  have eβ : (C.β : ℝ) = (C.bn : ℝ) / C.bd := by simp [β]
  have eβ' : (C.β' : ℝ) = (C.bn' : ℝ) / C.bd' := by simp [β']
  set L := C.windows with hL
  have hpair := sortedFrom_pairwise hsort
  have hbounds := sortedFrom_bounds hsort
  -- The windows in the form of `sum_exp_enclosure`, for the shifted energies.
  have key : ∀ w w' : Window, w.lo ≤ w.hi → w'.lo ≤ w'.hi → w.hi ≤ w'.lo →
      ((w.ρ C.S : ℚ) : ℝ) + ((w'.ρ C.S : ℚ) : ℝ) ≤
        |(((w.c C.S : ℚ) : ℝ) + (C.s : ℝ)) - (((w'.c C.S : ℚ) : ℝ) + (C.s : ℝ))| := by
    intro w w' h1 h2 h3
    have h3' : (w.hi : ℝ) ≤ w'.lo := by exact_mod_cast h3
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    have h2S : (0 : ℝ) < 2 * (C.S : ℝ) := by positivity
    have h4 := div_le_div_of_nonneg_right h3' h2S.le
    simp only [Window.c, Window.ρ]
    push_cast
    rw [add_sub_add_right_eq_sub, sub_div, add_div, add_div]
    linarith [sub_div (w'.hi : ℝ) (w'.lo : ℝ) (2 * (C.S : ℝ))]
  have hsep' : ∀ j l : Fin L.length, j ≠ l →
      (((L[j.1].ρ C.S : ℚ) : ℝ) + ((L[l.1].ρ C.S : ℚ) : ℝ) ≤
        |(((L[j.1].c C.S : ℚ) : ℝ) + (C.s : ℝ)) - (((L[l.1].c C.S : ℚ) : ℝ) + (C.s : ℝ))|) := by
    intro j l hjl
    have hj := (hbounds L[j.1] (List.getElem_mem j.2)).2
    have hl := (hbounds L[l.1] (List.getElem_mem l.2)).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjl) with h | h
    · exact key _ _ hj hl (List.pairwise_iff_getElem.1 hpair j.1 l.1 j.2 l.2 h)
    · have := key _ _ hl hj (List.pairwise_iff_getElem.1 hpair l.1 j.1 l.2 j.2 h)
      rw [abs_sub_comm, add_comm]
      exact this
  have hcount' : ∀ j : Fin L.length, L[j.1].m ≤
      (window (fun i ↦ E i + (C.s : ℝ)) (((L[j.1].c C.S : ℚ) : ℝ) + (C.s : ℝ))
        ((L[j.1].ρ C.S : ℚ) : ℝ)).card := by
    intro j
    have h := hcount L[j.1] (List.getElem_mem j.2)
    have hw : window (fun i ↦ E i + (C.s : ℝ)) (((L[j.1].c C.S : ℚ) : ℝ) + (C.s : ℝ))
        ((L[j.1].ρ C.S : ℚ) : ℝ) = window E (L[j.1].c C.S) (L[j.1].ρ C.S) := by
      ext i
      rw [mem_window, mem_window, add_sub_add_right_eq_sub]
    rwa [hw]
  have main (b : ℝ) (hb : (C.β' : ℝ) ≤ b) := sum_exp_enclosure (fun i ↦ E i + (C.s : ℝ))
    (fun j : Fin L.length ↦ ((L[j.1].c C.S : ℚ) : ℝ) + (C.s : ℝ))
    (fun j ↦ ((L[j.1].ρ C.S : ℚ) : ℝ)) (fun j ↦ L[j.1].m) hsep' hcount' hβ'r hb hU
  obtain ⟨h1, h2⟩ := main C.β hβr
  obtain ⟨h1', -⟩ := main C.β' le_rfl
  rw [sum_fin_eq (C := C) (fun w ↦ (w.m : ℝ) *
    Real.exp (-(C.β * (((w.c C.S : ℚ) : ℝ) + (C.s : ℝ) + ((w.ρ C.S : ℚ) : ℝ)))))] at h1
  rw [sum_fin_eq (C := C) (fun w ↦ (w.m : ℝ) *
      Real.exp (-(C.β * (((w.c C.S : ℚ) : ℝ) + (C.s : ℝ) - ((w.ρ C.S : ℚ) : ℝ))))),
    sum_fin_eq (C := C) (fun w ↦ (w.m : ℝ) *
      Real.exp (-(C.β' * (((w.c C.S : ℚ) : ℝ) + (C.s : ℝ) + ((w.ρ C.S : ℚ) : ℝ)))))] at h2
  rw [sum_fin_eq (C := C) (fun w ↦ (w.m : ℝ) *
    Real.exp (-(C.β' * (((w.c C.S : ℚ) : ℝ) + (C.s : ℝ) + ((w.ρ C.S : ℚ) : ℝ)))))] at h1'
  have eLo := listedLoN_le (C := C) hS (bn := C.bn) hbd
  have eLo' := listedLoN_le (C := C) hS (bn := C.bn') hbd'
  have eHi := le_listedHiN (C := C) hS (bn := C.bn) hbd harg
  rw [← eβ] at eLo eHi
  rw [← eβ'] at eLo'
  have hlo' : (C.lo : ℝ) ≤ (C.listedLoN C.bn C.bd : ℝ) / wscale := by
    have := (Rat.cast_le (K := ℝ)).2 hlo
    push_cast at this
    exact this
  have hhi' : (C.listedHiN C.bn C.bd : ℝ) / wscale + C.T ≤ C.hi := by
    have := (Rat.cast_le (K := ℝ)).2 hhi
    push_cast at this
    exact this
  refine ⟨hlo'.trans (eLo.trans h1), h2.trans ?_⟩
  -- The tail: `D ^ (β / β') ≤ T`.
  set Dr := (C.U : ℝ) - (L.map fun w ↦ (w.m : ℝ) *
    Real.exp (-(C.β' * (((w.c C.S : ℚ) : ℝ) + (C.s : ℝ) + ((w.ρ C.S : ℚ) : ℝ))))).sum with hDr
  have hDr0 : 0 ≤ Dr := by
    have := h1'.trans hU
    linarith
  have hDle : Dr ≤ (C.U : ℝ) - (C.listedLoN C.bn' C.bd' : ℝ) / wscale := by linarith
  have hq' : (0 : ℝ) < C.q := by exact_mod_cast hq
  have hexp : (C.β : ℝ) / C.β' = (C.p : ℝ) * (C.q : ℝ)⁻¹ := by
    have hpq' : (C.bn : ℝ) * C.bd' * C.q = C.bn' * C.bd * C.p := by exact_mod_cast hpq
    have hbn'r : (0 : ℝ) < C.bn' := by exact_mod_cast hbn'
    rw [eβ, eβ']
    field_simp
    linarith
  have hTr : (0 : ℝ) ≤ C.T := by exact_mod_cast hT
  have hDp : ((C.U : ℝ) - (C.listedLoN C.bn' C.bd' : ℝ) / wscale) ^ C.p ≤
      (C.T : ℝ) ^ C.q := by
    have := (Rat.cast_le (K := ℝ)).2 hD
    push_cast at this
    exact this
  have htail : Dr ^ ((C.β : ℝ) / C.β') ≤ C.T := by
    rw [hexp, Real.rpow_mul hDr0, Real.rpow_natCast]
    calc (Dr ^ C.p) ^ ((C.q : ℝ)⁻¹) ≤ ((C.T : ℝ) ^ C.q) ^ ((C.q : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg hDr0 _)
            ((pow_le_pow_left₀ hDr0 hDle _).trans hDp) (inv_nonneg.2 hq'.le)
      _ = C.T := Real.pow_rpow_inv_natCast hTr hq.ne'
  linarith

/-- **The fixed-point tail enclosure of a Gibbs trace.** For a Hermitian `H`, if every listed
window contains at least its claimed number of eigenvalues and
`e^{-β' s} Tr e^{-β' H} ≤ U`, then `lo ≤ e^{-β s} Tr e^{-β H} ≤ hi`. -/
theorem gibbsTrace_mem (hC : C.Valid) {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (hcount : ∀ w ∈ C.windows, w.m ≤ (window hH.eigenvalues (w.c C.S) (w.ρ C.S)).card)
    (hU : Real.exp (-(C.β' * C.s)) * gibbsTrace H C.β' ≤ C.U) :
    (C.lo : ℝ) ≤ Real.exp (-(C.β * C.s)) * gibbsTrace H C.β ∧
      Real.exp (-(C.β * C.s)) * gibbsTrace H C.β ≤ C.hi := by
  have e (b : ℝ) : Real.exp (-(b * C.s)) * gibbsTrace H b =
      ∑ i, Real.exp (-(b * (hH.eigenvalues i + C.s))) := by
    rw [gibbsTrace_eq_sum hH, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← Real.exp_add]
    ring_nf
  rw [e] at hU ⊢
  exact sum_mem hC hH.eigenvalues hcount hU

end FixedEnclosure

end Leaderboard
