/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import Leaderboard.TwoDim.SquareTFIM
import CertifiedGaps.Spectral.TraceBounds

/-!
# Common analytic finite-volume bounds for the square-lattice TFIM

This module provides the shared matrix-squaring-free exponential, variational, and weighted
Cauchy–Schwarz machinery for the Hadamard-rotated square-lattice TFIM `rectHam g n m`, together
with the 33-state variational lower bound `Z_44_ge_of_trial` on `Z g 4 4 β`:

`exp (β * (16 * g + 8 * g / (g ^ 2 + 2))) ≤ Z g 4 4 β` for all `g > 0`, `β ≥ 0`.

The finite-volume upper bounds live in the companion modules
`Leaderboard.TwoDim.SquareTFIMBounds42` (`Z_42_le_analytic`, `Fin 256` kernel-checked table) and
`Leaderboard.TwoDim.SquareTFIMBounds44` (`Z_44_le_analytic`, symbolic `65,536`-state bound).
-/

open Matrix CertifiedGaps CertifiedGaps.Spectral Leaderboard.TwoDim.SquareTFIM

set_option Elab.async false

namespace Leaderboard.TwoDim.SquareTFIMBounds

/-! ### Elementary exponential and quadratic-form inequalities -/

/-- Rational Taylor partial sum `∑_{k=0}^N y^k / k!`, defined recursively for fast kernel
reduction. -/
def expSumQ : ℕ → ℚ → ℚ
  | 0, _ => 1
  | k + 1, y => expSumQ k y + y ^ (k + 1) / (Nat.factorial (k + 1) : ℚ)

private theorem expSumQ_cast (N : ℕ) (y : ℚ) :
    (expSumQ N y : ℝ) = ∑ k ∈ Finset.range (N + 1), (y : ℝ) ^ k / (Nat.factorial k : ℝ) := by
  induction N with
  | zero => simp [expSumQ]
  | succ k ih =>
    rw [expSumQ, Finset.sum_range_succ, Rat.cast_add, ih]
    push_cast; rfl

/-- Rational Taylor reciprocal upper bound on `exp (-y)`: `(∑_{k=0}^N y^k / k!)⁻¹`. -/
def invExpSumQ (N : ℕ) (y : ℚ) : ℚ := (expSumQ N y)⁻¹

/-- For `y ≥ 0`, `exp (-y) ≤ (∑_{k=0}^N y^k / k!)⁻¹`. -/
theorem exp_neg_le_invExpSumQ (N : ℕ) {y : ℚ} (hy : 0 ≤ y) :
    Real.exp (-(y : ℝ)) ≤ (invExpSumQ N y : ℝ) := by
  have hyr : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hsum : ∑ k ∈ Finset.range (N + 1), (y : ℝ) ^ k / (Nat.factorial k : ℝ) ≤
      Real.exp (y : ℝ) := Real.sum_le_exp_of_nonneg hyr (N + 1)
  have hpos : 0 < ∑ k ∈ Finset.range (N + 1), (y : ℝ) ^ k / (Nat.factorial k : ℝ) := by
    have h0 : (1 : ℝ) ≤ ∑ k ∈ Finset.range (N + 1), (y : ℝ) ^ k / (Nat.factorial k : ℝ) := by
      calc (1 : ℝ) = (y : ℝ) ^ 0 / (Nat.factorial 0 : ℝ) := by simp
        _ ≤ _ := Finset.single_le_sum
            (fun k _ ↦ div_nonneg (pow_nonneg hyr k) (Nat.cast_nonneg _))
            (Finset.mem_range.2 (Nat.zero_lt_succ N))
    linarith
  rw [Real.exp_neg, invExpSumQ, Rat.cast_inv, expSumQ_cast]
  exact inv_anti₀ hpos hsum

/-- For `0 ≤ x ≤ 1`, `1 - x + x^2 / 2 - x^3 / 6 ≤ exp (-x)`. -/
theorem exp_neg_ge_cubic {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  have habs : |-x| ≤ 1 := by rw [abs_neg, abs_of_nonneg hx]; exact hx1
  have hb := Real.exp_bound habs (n := 5) (by decide)
  rw [abs_neg, abs_of_nonneg hx] at hb
  have hlow := (abs_sub_le_iff.1 hb).2
  rw [show (∑ m ∈ Finset.range 5, (-x) ^ m / (m.factorial : ℝ)) =
      1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 by
    simp [Finset.sum_range_succ, Nat.factorial]; ring] at hlow
  norm_num [Nat.factorial] at hlow
  have hx4 : 0 ≤ x ^ 4 := pow_nonneg hx 4
  have hx5 : x ^ 5 ≤ x ^ 4 := by
    calc x ^ 5 = x ^ 4 * x := by ring
      _ ≤ x ^ 4 * 1 := mul_le_mul_of_nonneg_left hx1 hx4
      _ = x ^ 4 := mul_one _
  linarith

/-- Zero-`sqrt` weighted Cauchy–Schwarz: for `a > 0`, `Re(z* w) ≤ (a ‖z‖² + a⁻¹ ‖w‖²) / 2`. -/
theorem re_star_mul_le (z w : ℂ) {a : ℝ} (ha : 0 < a) :
    (star z * w).re ≤ (a * ‖z‖ ^ 2 + a⁻¹ * ‖w‖ ^ 2) / 2 := by
  have h0 : 0 ≤ ‖(a : ℂ) * z - w‖ ^ 2 := sq_nonneg _
  have hexp : ‖(a : ℂ) * z - w‖ ^ 2 =
      a ^ 2 * ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * a * (star z * w).re := by
    have hns : ∀ u : ℂ, ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := fun u ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp only [hns, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [hexp] at h0
  have h1 : 2 * a * (star z * w).re ≤ a ^ 2 * ‖z‖ ^ 2 + ‖w‖ ^ 2 := by linarith
  have h2 : (star z * w).re ≤ (a ^ 2 * ‖z‖ ^ 2 + ‖w‖ ^ 2) / (2 * a) :=
    (le_div_iff₀ (by positivity)).2 (by linarith)
  calc (star z * w).re ≤ (a ^ 2 * ‖z‖ ^ 2 + ‖w‖ ^ 2) / (2 * a) := h2
    _ = (a * ‖z‖ ^ 2 + a⁻¹ * ‖w‖ ^ 2) / 2 := by field_simp [ha.ne']

/-- Variational lower bound on `∑ exp(-β λᵢ)` from any single nonzero trial vector `v`. -/
theorem trace_exp_ge_of_rayleigh {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {β : ℝ} (hβ : 0 ≤ β) {v : ι → ℂ} (hv : v ≠ 0) :
    Real.exp (-(β * (qform H v / nsq v))) ≤ ∑ i, Real.exp (-(β * hH.eigenvalues i)) := by
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  set y := (eigU hH)ᴴ *ᵥ v
  have hv_eq : v = eigU hH *ᵥ y := (eigU_mulVec_star hH v).symm
  have hq : hH.eigenvalues i₀ * nsq v ≤ qform H v := by
    rw [hv_eq, qform_eigU, nsq_eigU, nsq_eq_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hmin i (Finset.mem_univ i))
      (sq_nonneg _)
  have hle : hH.eigenvalues i₀ ≤ qform H v / nsq v :=
    (le_div_iff₀ (nsq_pos hv)).2 hq
  calc Real.exp (-(β * (qform H v / nsq v)))
      ≤ Real.exp (-(β * hH.eigenvalues i₀)) := antitone_exp_neg_mul hβ hle
    _ ≤ ∑ i, Real.exp (-(β * hH.eigenvalues i)) :=
        Finset.single_le_sum (f := fun i ↦ Real.exp (-(β * hH.eigenvalues i)))
          (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)

/-- **Master star-coupled trace upper bound (zero `Real.sqrt`).**
If `qform H x ≥ ∑ σ, ℓ σ ‖x σ‖² - 2 ∑_{s ∈ S} w s Re(x(σ₀)* x(s))` with `σ₀ ∉ S`,
`ℓ s > ℓ σ₀` on `S`, `∑_{s ∈ S} w s² / (ℓ s - ℓ σ₀) ≤ δ`, and `ℓ σ ≥ ℓ σ₀ - δ` for all `σ ≠ σ₀`,
then `∑ exp(-β λᵢ(H)) ≤ exp(-β (ℓ σ₀ - δ)) + ∑_{σ ≠ σ₀} exp(-β ℓ σ)`. -/
theorem trace_exp_le_of_star_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {β : ℝ} (hβ : 0 ≤ β)
    (σ₀ : ι) (S : Finset ι) (hσ₀ : σ₀ ∉ S) (w ℓ : ι → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hS : ∀ s ∈ S, ℓ σ₀ < ℓ s)
    (hschur : ∑ s ∈ S, w s ^ 2 / (ℓ s - ℓ σ₀) ≤ δ)
    (hlow : ∀ σ, σ ≠ σ₀ → ℓ σ₀ - δ ≤ ℓ σ)
    (hqform : ∀ x : ι → ℂ,
      ∑ σ, ℓ σ * ‖x σ‖ ^ 2 - 2 * ∑ s ∈ S, w s * (star (x σ₀) * x s).re ≤ qform H x) :
    ∑ i, Real.exp (-(β * hH.eigenvalues i)) ≤
      Real.exp (-(β * (ℓ σ₀ - δ))) + ∑ σ ∈ Finset.univ.erase σ₀, Real.exp (-(β * ℓ σ)) := by
  let ℓ_eff : ι → ℝ := fun σ ↦ if σ = σ₀ then ℓ σ₀ - δ else ℓ σ
  have hcount : ∀ t, eigCount hH t ≤ countBelow Finset.univ ℓ_eff t := fun t ↦ by
    set B := Finset.univ.filter fun σ ↦ ℓ_eff σ < t
    refine eigCount_le_card_of_vanishing hH B fun x hx ↦ ?_
    have hq := hqform x
    by_cases h0 : σ₀ ∈ B
    · have hx0 : x σ₀ = 0 := hx σ₀ h0
      have hcouple : ∑ s ∈ S, w s * (star (x σ₀) * x s).re = 0 := by simp [hx0]
      rw [hcouple, mul_zero, sub_zero] at hq
      rw [nsq_eq_sum, Finset.mul_sum]
      refine (Finset.sum_le_sum fun σ _ ↦ ?_).trans hq
      by_cases hσ : σ ∈ B
      · simp [hx σ hσ]
      · have hne : σ ≠ σ₀ := fun h ↦ hσ (h ▸ h0)
        have hge : t ≤ ℓ σ := by
          have : ¬(ℓ_eff σ < t) := fun hlt ↦ hσ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
          simpa [ℓ_eff, hne] using not_lt.1 this
        exact mul_le_mul_of_nonneg_right hge (sq_nonneg _)
    · have ht : t ≤ ℓ σ₀ - δ := by
        have : ¬(ℓ_eff σ₀ < t) := fun hlt ↦ h0 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
        simpa [ℓ_eff] using not_lt.1 this
      have hcs : 2 * ∑ s ∈ S, w s * (star (x σ₀) * x s).re ≤
          (∑ s ∈ S, w s ^ 2 / (ℓ s - ℓ σ₀)) * ‖x σ₀‖ ^ 2 +
            ∑ s ∈ S, (ℓ s - ℓ σ₀) * ‖x s‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have ha : 0 < ℓ s - ℓ σ₀ := sub_pos.2 (hS s hs)
        have h0' : 0 ≤ ‖((w s : ℂ) * x σ₀) - ((ℓ s - ℓ σ₀ : ℝ) : ℂ) * x s‖ ^ 2 := sq_nonneg _
        have hns : ∀ u : ℂ, ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := fun u ↦ by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have hexp : ‖((w s : ℂ) * x σ₀) - ((ℓ s - ℓ σ₀ : ℝ) : ℂ) * x s‖ ^ 2 =
            w s ^ 2 * ‖x σ₀‖ ^ 2 + (ℓ s - ℓ σ₀) ^ 2 * ‖x s‖ ^ 2 -
              2 * w s * (ℓ s - ℓ σ₀) * (star (x σ₀) * x s).re := by
          simp only [hns, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
            Complex.conj_im]
          ring
        rw [hexp] at h0'
        have hdiv : 2 * w s * (star (x σ₀) * x s).re ≤
            (w s ^ 2 * ‖x σ₀‖ ^ 2 + (ℓ s - ℓ σ₀) ^ 2 * ‖x s‖ ^ 2) / (ℓ s - ℓ σ₀) :=
          (le_div_iff₀ ha).2 (by linarith)
        calc 2 * (w s * (star (x σ₀) * x s).re)
            = 2 * w s * (star (x σ₀) * x s).re := by ring
          _ ≤ (w s ^ 2 * ‖x σ₀‖ ^ 2 + (ℓ s - ℓ σ₀) ^ 2 * ‖x s‖ ^ 2) / (ℓ s - ℓ σ₀) := hdiv
          _ = w s ^ 2 / (ℓ s - ℓ σ₀) * ‖x σ₀‖ ^ 2 + (ℓ s - ℓ σ₀) * ‖x s‖ ^ 2 := by
              field_simp [ha.ne']
      have hterm : t * nsq x ≤ ∑ σ, ℓ σ * ‖x σ‖ ^ 2 -
          ((∑ s ∈ S, w s ^ 2 / (ℓ s - ℓ σ₀)) * ‖x σ₀‖ ^ 2 +
            ∑ s ∈ S, (ℓ s - ℓ σ₀) * ‖x s‖ ^ 2) := by
        rw [nsq_eq_sum, Finset.mul_sum]
        have hsplit : ∑ σ : ι, ℓ σ * ‖x σ‖ ^ 2 -
            ((∑ s ∈ S, w s ^ 2 / (ℓ s - ℓ σ₀)) * ‖x σ₀‖ ^ 2 +
              ∑ s ∈ S, (ℓ s - ℓ σ₀) * ‖x s‖ ^ 2) =
            ∑ σ : ι, (if σ = σ₀ then ℓ σ₀ - ∑ s ∈ S, w s ^ 2 / (ℓ s - ℓ σ₀)
              else if σ ∈ S then ℓ σ₀ else ℓ σ) * ‖x σ‖ ^ 2 := by
          have hSsum : ∑ σ : ι, (if σ ∈ S then (ℓ σ - ℓ σ₀) * ‖x σ‖ ^ 2 else 0) =
              ∑ s ∈ S, (ℓ s - ℓ σ₀) * ‖x s‖ ^ 2 := by
            rw [← Finset.sum_filter]; congr 1; ext σ; simp
          have h0sum : ∑ σ : ι, (if σ = σ₀ then
              (∑ s ∈ S, w s ^ 2 / (ℓ s - ℓ σ₀)) * ‖x σ₀‖ ^ 2 else 0) =
              (∑ s ∈ S, w s ^ 2 / (ℓ s - ℓ σ₀)) * ‖x σ₀‖ ^ 2 := by simp
          rw [← hSsum, ← h0sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          by_cases h1 : σ = σ₀
          · subst h1; simp [hσ₀]; ring
          · by_cases h2 : σ ∈ S
            · simp [h1, h2]; ring
            · simp [h1, h2]
        rw [hsplit]
        refine Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        split_ifs with h1 h2
        · linarith
        · linarith
        · exact ht.trans (hlow σ h1)
      linarith
  have hsum := sum_le_of_eigCount_le hH (antitone_exp_neg_mul hβ) (exp_neg_mul_nonneg β)
    Finset.univ ℓ_eff hcount
  rw [← Finset.add_sum_erase Finset.univ (fun σ ↦ Real.exp (-(β * ℓ_eff σ)))
    (Finset.mem_univ σ₀)] at hsum
  refine hsum.trans (le_of_eq ?_)
  congr 1
  · simp [ℓ_eff]
  · refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    simp [ℓ_eff, (Finset.mem_erase.1 hσ).1]

/-! ### Bonds and quadratic form of `rectHam g n m` -/

/-- Oriented bond index on an `n × m` torus (`false` = horizontal, `true` = vertical). -/
abbrev Bond (n m : ℕ) := Bool × Fin n × Fin m

/-- Flip the two spins connected by bond `b`. -/
def flipB {n m : ℕ} (b : Bond n m) (σ : Fin n → Fin m → Fin 2) : Fin n → Fin m → Fin 2 :=
  if b.1 then flipV b.2.1 b.2.2 σ else flipH b.2.1 b.2.2 σ

private theorem fin2_sub_sub (a : Fin 2) : 1 - (1 - a) = a := by fin_cases a <;> rfl

theorem flipH_involutive {n m : ℕ} (hn : 2 ≤ n) (x : Fin n) (y : Fin m)
    (σ : Fin n → Fin m → Fin 2) : flipH x y (flipH x y σ) = σ := by
  funext i j; simp only [flipH_apply hn]; split_ifs <;> simp only [fin2_sub_sub]

theorem flipV_involutive {n m : ℕ} (hm : 2 ≤ m) (x : Fin n) (y : Fin m)
    (σ : Fin n → Fin m → Fin 2) : flipV x y (flipV x y σ) = σ := by
  funext i j; simp only [flipV_apply hm]; split_ifs <;> simp only [fin2_sub_sub]

theorem flipB_involutive {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (b : Bond n m)
    (σ : Fin n → Fin m → Fin 2) : flipB b (flipB b σ) = σ := by
  rcases b with ⟨_ | _, x, y⟩
  · exact flipH_involutive hn x y σ
  · exact flipV_involutive hm x y σ

private theorem fin2_one_sub_ne (a : Fin 2) : 1 - a ≠ a := by fin_cases a <;> decide

theorem flipB_ne {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (b : Bond n m)
    (σ : Fin n → Fin m → Fin 2) : flipB b σ ≠ σ := by
  intro heq
  rcases b with ⟨_ | _, x, y⟩
  · have h := congrFun (congrFun heq x) y
    simp only [flipB, Bool.false_eq_true, ↓reduceIte, flipH_apply hn, true_or, and_self,
      ↓reduceIte] at h
    exact fin2_one_sub_ne (σ x y) h
  · have h := congrFun (congrFun heq x) y
    simp only [flipB, ↓reduceIte, flipV_apply hm, true_or, and_self, ↓reduceIte] at h
    exact fin2_one_sub_ne (σ x y) h

/-- Exact quadratic form of `rectHam g n m` in terms of `zSum2D` and `flipB`. -/
theorem qform_rectHam (g : ℝ) {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (x : (Fin n → Fin m → Fin 2) → ℂ) :
    qform (rectHam g n m) x =
      ∑ σ, (-g * (zSum2D σ : ℝ)) * ‖x σ‖ ^ 2 -
        ∑ σ, ∑ b : Bond n m, (star (x σ) * x (flipB b σ)).re := by
  unfold qform
  simp only [dotProduct, mulVec, Pi.star_apply, RCLike.re_to_complex, map_sum,
    rectHam_apply g hn hm]
  have hterm : ∀ σ, (star (x σ) * ∑ τ,
      (-(∑ i : Fin n, ∑ j : Fin m, if τ = flipH i j σ then (1 : ℂ) else 0) -
       (∑ i : Fin n, ∑ j : Fin m, if τ = flipV i j σ then (1 : ℂ) else 0) -
       (if σ = τ then (g : ℂ) * (zSum2D σ : ℂ) else 0)) * x τ).re =
      (-g * (zSum2D σ : ℝ)) * ‖x σ‖ ^ 2 -
        ∑ b : Bond n m, (star (x σ) * x (flipB b σ)).re := fun σ ↦ by
    have hsum_τ : ∑ τ, (-(∑ i : Fin n, ∑ j : Fin m, if τ = flipH i j σ then (1 : ℂ) else 0) -
        (∑ i : Fin n, ∑ j : Fin m, if τ = flipV i j σ then (1 : ℂ) else 0) -
        (if σ = τ then (g : ℂ) * (zSum2D σ : ℂ) else 0)) * x τ =
        -(∑ i : Fin n, ∑ j : Fin m, x (flipH i j σ)) -
        (∑ i : Fin n, ∑ j : Fin m, x (flipV i j σ)) -
        (g : ℂ) * (zSum2D σ : ℂ) * x σ := by
      simp only [sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        Finset.sum_mul, ite_mul, one_mul, zero_mul]
      congr 1
      · congr 1
        · congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp
      · simp
    rw [hsum_τ, mul_sub, mul_sub, mul_neg, Complex.sub_re, Complex.sub_re, Complex.neg_re,
      Finset.mul_sum, Finset.mul_sum]
    have hdiag : (star (x σ) * ((g : ℂ) * (zSum2D σ : ℂ) * x σ)).re =
        g * (zSum2D σ : ℝ) * ‖x σ‖ ^ 2 := by
      have hmul : star (x σ) * ((g : ℂ) * (zSum2D σ : ℂ) * x σ) =
          (((g * (zSum2D σ : ℝ) * ‖x σ‖ ^ 2 : ℝ) : ℂ)) := by
        have hcnj : star (x σ) * x σ = ((‖x σ‖ ^ 2 : ℝ) : ℂ) := by
          rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow]; rfl
        calc star (x σ) * ((g : ℂ) * (zSum2D σ : ℂ) * x σ)
            = (g : ℂ) * (zSum2D σ : ℂ) * (star (x σ) * x σ) := by ring
          _ = (g : ℂ) * (zSum2D σ : ℂ) * ((‖x σ‖ ^ 2 : ℝ) : ℂ) := by rw [hcnj]
          _ = _ := by push_cast; ring
      rw [hmul, Complex.ofReal_re]
    have hbond : ∑ b : Bond n m, (star (x σ) * x (flipB b σ)).re =
        (∑ i : Fin n, ∑ j : Fin m, star (x σ) * x (flipH i j σ)).re +
        (∑ i : Fin n, ∑ j : Fin m, star (x σ) * x (flipV i j σ)).re := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [flipB, Bool.false_eq_true, ↓reduceIte, Complex.re_sum, add_comm]
    rw [hdiag, hbond]
    simp only [Finset.mul_sum]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib]

/-- **Generic weighted Cauchy–Schwarz lower bound on `qform (rectHam g n m)`.**
Given any reciprocal positive weight function `α : Cfg → Cfg → ℝ` (`α σ τ * α τ σ = 1`),
all off-diagonal bonds not incident to `σ₀` are absorbed into diagonal shifts
`∑_{flipB b σ ≠ σ₀} α σ (flipB b σ)`, leaving only the exact star coupling
`-2 ∑_b Re(x(σ₀)* x(flipB b σ₀))`. -/
theorem qform_rectHam_ge_of_weights (g : ℝ) {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (σ₀ : Fin n → Fin m → Fin 2)
    (α : (Fin n → Fin m → Fin 2) → (Fin n → Fin m → Fin 2) → ℝ)
    (hα_pos : ∀ σ τ, 0 < α σ τ)
    (hα_inv : ∀ σ τ, (α σ τ)⁻¹ = α τ σ)
    (x : (Fin n → Fin m → Fin 2) → ℂ) :
    ∑ σ, (-g * (zSum2D σ : ℝ) -
      if σ = σ₀ then 0 else ∑ b : Bond n m, if flipB b σ = σ₀ then 0 else α σ (flipB b σ)) *
      ‖x σ‖ ^ 2 -
    2 * ∑ b : Bond n m, (star (x σ₀) * x (flipB b σ₀)).re ≤
      qform (rectHam g n m) x := by
  rw [qform_rectHam g hn hm x]
  -- Split off-diagonal sum into: σ = σ₀, flipB b σ = σ₀, and both ≠ σ₀
  have hoff : ∑ σ, ∑ b : Bond n m, (star (x σ) * x (flipB b σ)).re ≤
      2 * ∑ b : Bond n m, (star (x σ₀) * x (flipB b σ₀)).re +
      ∑ σ, (if σ = σ₀ then 0 else
        ∑ b : Bond n m, if flipB b σ = σ₀ then 0 else α σ (flipB b σ)) * ‖x σ‖ ^ 2 := by
    have hsplit : ∑ σ, ∑ b : Bond n m, (star (x σ) * x (flipB b σ)).re =
        (∑ b : Bond n m, (star (x σ₀) * x (flipB b σ₀)).re) +
        (∑ σ, ∑ b : Bond n m, if flipB b σ = σ₀ then (star (x σ) * x (flipB b σ)).re else 0) +
        (∑ σ, ∑ b : Bond n m, if σ ≠ σ₀ ∧ flipB b σ ≠ σ₀ then
          (star (x σ) * x (flipB b σ)).re else 0) := by
      have h1 : ∀ σ, ∑ b : Bond n m, (star (x σ) * x (flipB b σ)).re =
          (if σ = σ₀ then ∑ b : Bond n m, (star (x σ₀) * x (flipB b σ₀)).re else 0) +
          (∑ b : Bond n m, if flipB b σ = σ₀ then (star (x σ) * x (flipB b σ)).re else 0) +
          (∑ b : Bond n m, if σ ≠ σ₀ ∧ flipB b σ ≠ σ₀ then
            (star (x σ) * x (flipB b σ)).re else 0) := fun σ ↦ by
        by_cases hσ : σ = σ₀
        · rw [hσ]
          have hne : ∀ b : Bond n m, flipB b σ₀ ≠ σ₀ := fun b ↦ flipB_ne hn hm b σ₀
          simp [hne]
        · simp only [hσ, ↓reduceIte, zero_add, ne_eq, not_false_eq_true, true_and,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
      rw [Finset.sum_congr rfl fun σ _ ↦ h1 σ, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq' Finset.univ σ₀, ite_eq_left (Finset.mem_univ _)]
    have hsecond : (∑ σ, ∑ b : Bond n m,
        if flipB b σ = σ₀ then (star (x σ) * x (flipB b σ)).re else 0) =
        ∑ b : Bond n m, (star (x σ₀) * x (flipB b σ₀)).re := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have heq : ∀ σ, (flipB b σ = σ₀) ↔ (σ = flipB b σ₀) := fun σ ↦
        ⟨fun h ↦ by rw [← h, flipB_involutive hn hm], fun h ↦ by rw [h, flipB_involutive hn hm]⟩
      simp_rw [heq]
      rw [Finset.sum_ite_eq' Finset.univ (flipB b σ₀), ite_eq_left (Finset.mem_univ _),
        flipB_involutive hn hm]
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hthird : (∑ σ, ∑ b : Bond n m, if σ ≠ σ₀ ∧ flipB b σ ≠ σ₀ then
        (star (x σ) * x (flipB b σ)).re else 0) ≤
        ∑ σ, (if σ = σ₀ then 0 else
          ∑ b : Bond n m, if flipB b σ = σ₀ then 0 else α σ (flipB b σ)) * ‖x σ‖ ^ 2 := by
      have hcs : (∑ σ, ∑ b : Bond n m, if σ ≠ σ₀ ∧ flipB b σ ≠ σ₀ then
          (star (x σ) * x (flipB b σ)).re else 0) ≤
          ∑ σ, ∑ b : Bond n m, if σ ≠ σ₀ ∧ flipB b σ ≠ σ₀ then
            (α σ (flipB b σ) * ‖x σ‖ ^ 2 + α (flipB b σ) σ * ‖x (flipB b σ)‖ ^ 2) / 2 else 0 := by
        refine Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
        split_ifs
        · have h := re_star_mul_le (x σ) (x (flipB b σ)) (hα_pos σ (flipB b σ))
          rwa [hα_inv] at h
        · exact le_rfl
      have hsym : (∑ σ, ∑ b : Bond n m, if σ ≠ σ₀ ∧ flipB b σ ≠ σ₀ then
          α (flipB b σ) σ * ‖x (flipB b σ)‖ ^ 2 else 0) =
          ∑ σ, ∑ b : Bond n m, if σ ≠ σ₀ ∧ flipB b σ ≠ σ₀ then
            α σ (flipB b σ) * ‖x σ‖ ^ 2 else 0 := by
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        refine Fintype.sum_equiv (Equiv.mk (flipB b) (flipB b)
          (flipB_involutive hn hm b) (flipB_involutive hn hm b)) _ _ fun σ ↦ ?_
        simp only [Equiv.coe_fn_mk, flipB_involutive hn hm, and_comm]
      have hcomb : (∑ σ, ∑ b : Bond n m, if σ ≠ σ₀ ∧ flipB b σ ≠ σ₀ then
          (α σ (flipB b σ) * ‖x σ‖ ^ 2 + α (flipB b σ) σ * ‖x (flipB b σ)‖ ^ 2) / 2 else 0) =
          ∑ σ, (if σ = σ₀ then 0 else
            ∑ b : Bond n m, if flipB b σ = σ₀ then 0 else α σ (flipB b σ)) * ‖x σ‖ ^ 2 := by
        have h1 : ∀ σ, (∑ b : Bond n m, if σ ≠ σ₀ ∧ flipB b σ ≠ σ₀ then
            (α σ (flipB b σ) * ‖x σ‖ ^ 2 + α (flipB b σ) σ * ‖x (flipB b σ)‖ ^ 2) / 2 else 0) =
            (∑ b : Bond n m, if σ ≠ σ₀ ∧ flipB b σ ≠ σ₀ then
              α σ (flipB b σ) * ‖x σ‖ ^ 2 else 0) / 2 +
            (∑ b : Bond n m, if σ ≠ σ₀ ∧ flipB b σ ≠ σ₀ then
              α (flipB b σ) σ * ‖x (flipB b σ)‖ ^ 2 else 0) / 2 := fun σ ↦ by
          rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_div, hsym, add_halves]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        by_cases hσ : σ = σ₀
        · simp [hσ]
        · simp only [hσ, ↓reduceIte, ne_eq, not_false_eq_true, true_and, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
      exact hcs.trans (le_of_eq hcomb)
    linarith
  have hsub : ∑ σ, (-g * (zSum2D σ : ℝ) -
      if σ = σ₀ then 0 else ∑ b : Bond n m, if flipB b σ = σ₀ then 0 else α σ (flipB b σ)) *
      ‖x σ‖ ^ 2 =
      ∑ σ, (-g * (zSum2D σ : ℝ)) * ‖x σ‖ ^ 2 -
      ∑ σ, (if σ = σ₀ then 0 else
        ∑ b : Bond n m, if flipB b σ = σ₀ then 0 else α σ (flipB b σ)) * ‖x σ‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ by ring
  linarith

/-! ### Part 1: 33-state trial lower bound on `Z g 4 4 β` -/

/-- Spin configurations on the `4 × 4` torus. -/
abbrev Cfg44 := Fin 4 → Fin 4 → Fin 2

/-- All-zero (`Z = +1`) reference configuration on `4 × 4`. -/
def zero44 : Cfg44 := fun _ _ ↦ 0

/-- Support (set of `σ = 1` sites) of a `4 × 4` configuration. -/
def supp44 (σ : Cfg44) : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun p ↦ σ p.1 p.2 = 1

/-- Hamming weight (number of flipped spins) on `4 × 4`. -/
def hamming44 (σ : Cfg44) : ℕ := (supp44 σ).card

/-- Equivalence between `4 × 4` configurations and subsets of `Fin 4 × Fin 4`. -/
def supp44Equiv : Cfg44 ≃ Finset (Fin 4 × Fin 4) where
  toFun := supp44
  invFun s i j := if (i, j) ∈ s then 1 else 0
  left_inv σ := by
    funext i j
    simp only [supp44, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize ha : σ i j = a; fin_cases a <;> simp
  right_inv s := by
    ext ⟨i, j⟩
    simp only [supp44, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : (i, j) ∈ s <;> simp [h]

theorem card_hamming44 (k : ℕ) :
    (Finset.univ.filter fun σ : Cfg44 ↦ hamming44 σ = k).card = Nat.choose 16 k := by
  have h1 : (Finset.univ.filter fun σ : Cfg44 ↦ hamming44 σ = k).card =
      (Finset.powersetCard k (Finset.univ : Finset (Fin 4 × Fin 4))).card := by
    refine Finset.card_equiv supp44Equiv fun σ ↦ ?_
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    simp [supp44Equiv, hamming44]
  rw [h1, Finset.card_powersetCard]
  simp [Fintype.card_prod]

theorem zSum2D_44 (σ : Cfg44) : (zSum2D σ : ℝ) = 16 - 2 * (hamming44 σ : ℝ) := by
  have hint : zSum2D σ = 16 - 2 * (hamming44 σ : ℤ) := by
    have hsum : zSum2D σ = ∑ p : Fin 4 × Fin 4, if σ p.1 p.2 = 0 then (1 : ℤ) else -1 := by
      rw [zSum2D, Fintype.sum_prod_type]
    have hterm : ∀ p : Fin 4 × Fin 4, (if σ p.1 p.2 = 0 then (1 : ℤ) else -1) =
        1 - 2 * (if σ p.1 p.2 = 1 then (1 : ℤ) else 0) := fun p ↦ by
      generalize ha : σ p.1 p.2 = a; fin_cases a <;> decide
    simp_rw [hsum, hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ _p : Fin 4 × Fin 4, (1 : ℤ) = 16 := by decide
    have h2 : ∑ p : Fin 4 × Fin 4, (if σ p.1 p.2 = 1 then (1 : ℤ) else 0) = (hamming44 σ : ℤ) := by
      rw [hamming44, supp44, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1, h2]
  exact_mod_cast hint

/-- Cyclic successor on `Fin 4` (pure arithmetic for fast kernel reduction). -/
def next4 (x : Fin 4) : Fin 4 := ⟨(x.val + 1) % 4, Nat.mod_lt _ (by decide)⟩

private theorem finRotate_4_eq_next4 (x : Fin 4) : finRotate 4 x = next4 x := by
  fin_cases x <;> rfl

/-- Endpoints of a `4 × 4` bond as a 2-element finset. -/
def bondEnds44 (b : Bond 4 4) : Finset (Fin 4 × Fin 4) :=
  if b.1 then {(b.2.1, b.2.2), (b.2.1, next4 b.2.2)}
  else {(b.2.1, b.2.2), (next4 b.2.1, b.2.2)}

theorem bondEnds44_inj : Function.Injective bondEnds44 := by
  decide

theorem bondEnds44_card (b : Bond 4 4) : (bondEnds44 b).card = 2 := by
  revert b; decide

theorem supp44_flipB (b : Bond 4 4) (σ : Cfg44) :
    supp44 (flipB b σ) = symmDiff (supp44 σ) (bondEnds44 b) := by
  ext ⟨i, j⟩
  rcases b with ⟨_ | _, x, y⟩
  · simp only [supp44, flipB, Bool.false_eq_true, ↓reduceIte, flipH_apply (by decide : 2 ≤ 4),
      bondEnds44, finRotate_4_eq_next4, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    by_cases h : (i = x ∨ i = next4 x) ∧ j = y
    · have h' : (i = x ∧ j = y) ∨ (i = next4 x ∧ j = y) := by tauto
      rw [ite_eq_left h]
      generalize ha : σ i j = a; fin_cases a <;> simp [h']
    · have h' : ¬((i = x ∧ j = y) ∨ (i = next4 x ∧ j = y)) := by tauto
      rw [ite_eq_right h]
      generalize ha : σ i j = a; fin_cases a <;> simp [h']
  · simp only [supp44, flipB, ↓reduceIte, flipV_apply (by decide : 2 ≤ 4), bondEnds44,
      finRotate_4_eq_next4, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    by_cases h : i = x ∧ (j = y ∨ j = next4 y)
    · have h' : (i = x ∧ j = y) ∨ (i = x ∧ j = next4 y) := by tauto
      rw [ite_eq_left h]
      generalize ha : σ i j = a; fin_cases a <;> simp [h']
    · have h' : ¬((i = x ∧ j = y) ∨ (i = x ∧ j = next4 y)) := by tauto
      rw [ite_eq_right h]
      generalize ha : σ i j = a; fin_cases a <;> simp [h']

/-- The 32 single-bond excitations `E₃₂ = {flipB b zero44 | b : Bond 4 4}`. -/
def E32 : Finset Cfg44 := Finset.univ.image (fun b : Bond 4 4 ↦ flipB b zero44)

theorem supp44_zero44 : supp44 zero44 = ∅ := by
  ext p; simp [supp44, zero44]

theorem supp44_flipB_zero44 (b : Bond 4 4) : supp44 (flipB b zero44) = bondEnds44 b := by
  ext p; simp [supp44_flipB, supp44_zero44, Finset.mem_symmDiff]

theorem flipB_zero44_inj : Function.Injective (fun b : Bond 4 4 ↦ flipB b zero44) := by
  intro b₁ b₂ h
  dsimp only at h
  apply bondEnds44_inj
  rw [← supp44_flipB_zero44, ← supp44_flipB_zero44, h]

theorem card_E32 : E32.card = 32 := by
  rw [E32, Finset.card_image_of_injective _ flipB_zero44_inj]; rfl

theorem hamming44_of_mem_E32 {σ : Cfg44} (hσ : σ ∈ E32) : hamming44 σ = 2 := by
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hσ
  rw [hamming44, supp44_flipB_zero44, bondEnds44_card]

theorem zero44_not_mem_E32 : zero44 ∉ E32 := by
  intro h
  have h2 := hamming44_of_mem_E32 h
  have h0 : hamming44 zero44 = 0 := by rw [hamming44, supp44_zero44, Finset.card_empty]
  omega

/-- Bipartite sublattice parity: every bond on `4 × 4` has exactly one even-parity endpoint,
so `E₃₂` is triangle-free (`flipB b σ ∉ E₃₂` for all `σ ∈ E₃₂`). -/
theorem bondEnds44_parity (b : Bond 4 4) :
    ((bondEnds44 b).filter fun p : Fin 4 × Fin 4 ↦ (p.1.val + p.2.val) % 2 = 0).card = 1 := by
  revert b; decide

private theorem card_symmDiff_filter_mod2 (s t : Finset (Fin 4 × Fin 4))
    (p : Fin 4 × Fin 4 → Prop) [DecidablePred p] :
    ((symmDiff s t).filter p).card % 2 = ((s.filter p).card + (t.filter p).card) % 2 := by
  have hf : (symmDiff s t).filter p = symmDiff (s.filter p) (t.filter p) := by
    ext x; simp [Finset.mem_symmDiff]; tauto
  rw [hf]
  have hcard : (symmDiff (s.filter p) (t.filter p)).card + 2 * (s.filter p ∩ t.filter p).card =
      (s.filter p).card + (t.filter p).card := by
    have h1 := Finset.card_sdiff_add_card_inter (s.filter p) (t.filter p)
    have h2 := Finset.card_sdiff_add_card_inter (t.filter p) (s.filter p)
    rw [Finset.inter_comm] at h2
    have hdisj : Disjoint (s.filter p \ t.filter p) (t.filter p \ s.filter p) :=
      disjoint_sdiff_sdiff
    have hunion : symmDiff (s.filter p) (t.filter p) =
        (s.filter p \ t.filter p) ∪ (t.filter p \ s.filter p) := rfl
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    omega
  omega

theorem flipB_not_mem_E32_of_mem_E32 {σ : Cfg44} (hσ : σ ∈ E32) (b : Bond 4 4) :
    flipB b σ ∉ E32 := by
  intro hmem
  obtain ⟨b₁, -, rfl⟩ := Finset.mem_image.1 hσ
  obtain ⟨b₂, -, heq⟩ := Finset.mem_image.1 hmem
  have hp := card_symmDiff_filter_mod2 (bondEnds44 b₁) (bondEnds44 b)
    (fun p : Fin 4 × Fin 4 ↦ (p.1.val + p.2.val) % 2 = 0)
  rw [← supp44_flipB_zero44 b₁, ← supp44_flipB b, ← heq, supp44_flipB_zero44 b₂,
    supp44_flipB_zero44 b₁, bondEnds44_parity b₂, bondEnds44_parity b₁, bondEnds44_parity b] at hp
  norm_num at hp

/-- **33-state variational lower bound on `Z g 4 4 β`.**
For every `g > 0` and `β ≥ 0`, `exp (β * (16 * g + 8 * g / (g ^ 2 + 2))) ≤ Z g 4 4 β`. -/
theorem Z_44_ge_of_trial {g : ℝ} (hg : 0 < g) {β : ℝ} (hβ : 0 ≤ β) :
    Real.exp (β * (16 * g + 8 * g / (g ^ 2 + 2))) ≤ Z g 4 4 β := by
  set c : ℝ := 1 / (4 * g)
  let v : Cfg44 → ℂ := fun σ ↦ if σ = zero44 then 1 else if σ ∈ E32 then (c : ℂ) else 0
  have hv_ne : v ≠ 0 := fun h ↦ by
    have := congrFun h zero44
    simp [v] at this
  have hnsq : nsq v = 1 + 32 * c ^ 2 := by
    rw [nsq_eq_sum]
    have hterm : ∀ σ : Cfg44, ‖v σ‖ ^ 2 =
        (if σ = zero44 then (1 : ℝ) else 0) + (if σ ∈ E32 then c ^ 2 else 0) := fun σ ↦ by
      by_cases h0 : σ = zero44
      · subst h0; simp [v, zero44_not_mem_E32]
      · by_cases hE : σ ∈ E32
        · simp [v, h0, hE, Complex.norm_real, sq_abs]
        · simp [v, h0, hE]
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq' Finset.univ zero44, ite_eq_left (Finset.mem_univ _),
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt : (Finset.univ.filter fun σ : Cfg44 ↦ σ ∈ E32) = E32 := by ext σ; simp
    rw [hfilt, card_E32]; norm_num
  have hq : qform (rectHam g 4 4) v = -16 * g - 64 * c - 384 * g * c ^ 2 := by
    rw [qform_rectHam g (by decide) (by decide) v]
    have hdiag : ∑ σ : Cfg44, (-g * (zSum2D σ : ℝ)) * ‖v σ‖ ^ 2 = -16 * g - 384 * g * c ^ 2 := by
      have hterm : ∀ σ : Cfg44, (-g * (zSum2D σ : ℝ)) * ‖v σ‖ ^ 2 =
          (if σ = zero44 then -16 * g else 0) + (if σ ∈ E32 then -12 * g * c ^ 2 else 0) :=
        fun σ ↦ by
          by_cases h0 : σ = zero44
          · subst h0
            have hz : (zSum2D zero44 : ℝ) = 16 := by
              rw [zSum2D_44, hamming44, supp44_zero44]; norm_num
            simp [v, zero44_not_mem_E32, hz]; ring
          · by_cases hE : σ ∈ E32
            · have hz : (zSum2D σ : ℝ) = 12 := by
                rw [zSum2D_44, hamming44_of_mem_E32 hE]; norm_num
              simp only [v, h0, hE, ↓reduceIte, hz, Complex.norm_real, Real.norm_eq_abs, sq_abs,
                zero_add]
              ring
            · simp [v, h0, hE]
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq' Finset.univ zero44, ite_eq_left (Finset.mem_univ _),
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.univ.filter fun σ : Cfg44 ↦ σ ∈ E32) = E32 := by ext σ; simp
      rw [hfilt, card_E32]; ring
    have hoff : ∑ σ : Cfg44, ∑ b : Bond 4 4, (star (v σ) * v (flipB b σ)).re = 64 * c := by
      have hterm : ∀ σ : Cfg44, ∑ b : Bond 4 4, (star (v σ) * v (flipB b σ)).re =
          (if σ = zero44 then 32 * c else 0) + (if σ ∈ E32 then c else 0) := fun σ ↦ by
        by_cases h0 : σ = zero44
        · subst h0
          simp only [↓reduceIte, zero44_not_mem_E32, add_zero]
          have h1 : ∀ b : Bond 4 4, (star (v zero44) * v (flipB b zero44)).re = c := fun b ↦ by
            have hne : flipB b zero44 ≠ zero44 := flipB_ne (by decide) (by decide) b zero44
            have hmem : flipB b zero44 ∈ E32 := Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩
            simp [v, hne, hmem]
          simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hc : Fintype.card (Bond 4 4) = 32 := by decide
          rw [hc]; norm_num
        · by_cases hE : σ ∈ E32
          · simp only [h0, hE, ↓reduceIte, zero_add]
            obtain ⟨b₀, -, rfl⟩ := Finset.mem_image.1 hE
            have h1 : ∀ b : Bond 4 4,
                (star (v (flipB b₀ zero44)) * v (flipB b (flipB b₀ zero44))).re =
                  if b = b₀ then c else 0 := fun b ↦ by
              by_cases hb : b = b₀
              · subst hb
                rw [flipB_involutive (by decide) (by decide)]
                simp [v, h0, hE]
              · have hne0 : flipB b (flipB b₀ zero44) ≠ zero44 := fun h ↦ by
                  have h1 := congrArg (flipB b) h
                  rw [flipB_involutive (by decide) (by decide)] at h1
                  exact hb (flipB_zero44_inj h1.symm)
                have hneE : flipB b (flipB b₀ zero44) ∉ E32 :=
                  flipB_not_mem_E32_of_mem_E32 hE b
                simp [v, hb, hne0, hneE]
            simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          · simp [v, h0, hE]
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq' Finset.univ zero44, ite_eq_left (Finset.mem_univ _),
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.univ.filter fun σ : Cfg44 ↦ σ ∈ E32) = E32 := by ext σ; simp
      rw [hfilt, card_E32]; ring
    linarith
  have hrat : qform (rectHam g 4 4) v / nsq v = -(16 * g + 8 * g / (g ^ 2 + 2)) := by
    rw [hq, hnsq]
    have hg0 : g ≠ 0 := hg.ne'
    have hg2 : g ^ 2 + 2 ≠ 0 := by positivity
    simp only [c]
    field_simp [hg0, hg2]
    ring
  have htrace := trace_exp_ge_of_rayleigh ((rowModel 4 g).hamiltonian_isHermitian 4) hβ hv_ne
  change qform ((rowModel 4 g).hamiltonian 4) v / nsq v = _ at hrat
  rw [hrat, mul_neg, neg_neg] at htrace
  rw [Z, RPRing.partitionFunction_eq_sum]
  exact htrace

/-- Shared 7-class reciprocal weight function for `4 × 2` and `4 × 4`. -/
noncomputable def classWeight (γ₂ γ₄ η : ℝ) (c₁ c₂ : Fin 7) : ℝ :=
  if c₁ = 1 ∧ c₂ = 3 then γ₂
  else if c₁ = 3 ∧ c₂ = 1 then γ₂⁻¹
  else if c₁ = 1 ∧ c₂ = 5 then γ₄
  else if c₁ = 5 ∧ c₂ = 1 then γ₄⁻¹
  else if c₁ = 2 ∧ c₂ = 4 then η
  else if c₁ = 4 ∧ c₂ = 2 then η⁻¹
  else 1

theorem classWeight_pos {γ₂ γ₄ η : ℝ} (h2 : 0 < γ₂) (h4 : 0 < γ₄) (hη : 0 < η)
    (c₁ c₂ : Fin 7) : 0 < classWeight γ₂ γ₄ η c₁ c₂ := by
  unfold classWeight
  split_ifs <;> positivity

theorem classWeight_inv {γ₂ γ₄ η : ℝ} (c₁ c₂ : Fin 7) :
    (classWeight γ₂ γ₄ η c₁ c₂)⁻¹ = classWeight γ₂ γ₄ η c₂ c₁ := by
  fin_cases c₁ <;> fin_cases c₂ <;> simp [classWeight]

end Leaderboard.TwoDim.SquareTFIMBounds
