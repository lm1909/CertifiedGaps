/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import Leaderboard.TwoDim.SquareTFIM
import CertifiedGaps.Spectral.TraceBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Analytic finite-volume partition-function bounds for the square-lattice TFIM

This module proves purely analytic (matrix-squaring-free) bounds on the finite-volume partition
functions `Z g 4 4 β` and `Z g 4 2 β` of the Hadamard-rotated square-lattice TFIM `rectHam g n m`
for all `g > 0` and `β ≥ 0`:

1. **Lower bound on `Z g 4 4 β`** (`Z_44_ge_of_trial`): the 33-state trial vector
   `ψ(c) = |0⟩ + c ∑_{e ∈ E₃₂} |e⟩` at `c = 1 / (4g)` together with the bipartite sublattice
   parity invariant (no triangles among `E₃₂`) yields
   `exp (β * (16 * g + 8 * g / (g ^ 2 + 2))) ≤ Z g 4 4 β`.
2. **Upper bound on `Z g 4 2 β`** (`Z_42_le_analytic`): a weighted Cauchy–Schwarz quadratic form
   lower bound on `rectHam g 4 2` preserving exact `|0⟩ ↔ E₁₂` couplings, combined with
   `CertifiedGaps.Spectral.eigCount_le_card_of_vanishing`, `sum_le_of_eigCount_le`, and a
   kernel-checked degree table on `Fin 256`.

The symbolic `65,536`-state upper bound `Z_44_le_analytic` lives in the companion module
`Leaderboard.TwoDim.SquareTFIMBounds44`.
-/

open Matrix CertifiedGaps CertifiedGaps.Spectral Leaderboard.TwoDim.SquareTFIM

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

/-- For `x ≥ 0`, `1 - x + x^2 / 2 - x^3 / 6 ≤ exp (-x)`. -/
theorem exp_neg_ge_cubic {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  have hd_exp : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s := fun s ↦ by
    have h := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
    simpa [Function.comp_def] using h
  have h1 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := fun t ht ↦ by
    let f : ℝ → ℝ := fun s ↦ 1 - s + s ^ 2 / 2 - Real.exp (-s)
    have hf_diff : Differentiable ℝ f := by fun_prop
    have hf : MonotoneOn f (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_diff.continuous.continuousOn
        hf_diff.differentiableOn fun s _ ↦ ?_
      have hpoly : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2) (-1 + s) s := by
        have ha : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) s :=
          (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
        have hb : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) ((2 : ℕ) * s ^ (2 - 1) / 2) s :=
          (hasDerivAt_pow 2 s).div_const 2
        have hab := ha.fun_add hb
        have heq : (0 - 1 : ℝ) + (2 : ℕ) * s ^ (2 - 1) / 2 = -1 + s := by norm_num
        rwa [heq] at hab
      have hd : HasDerivAt f (-1 + s + Real.exp (-s)) s := by
        have hsub := hpoly.fun_sub (hd_exp s)
        have heq : -1 + s - -Real.exp (-s) = -1 + s + Real.exp (-s) := by ring
        rwa [heq] at hsub
      rw [hd.deriv]
      linarith [Real.add_one_le_exp (-s)]
    have h0 : f 0 ≤ f t := hf (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
    simp only [f, neg_zero, Real.exp_zero] at h0
    linarith
  let g : ℝ → ℝ := fun s ↦ Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6)
  have hg_diff : Differentiable ℝ g := by fun_prop
  have hg : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_diff.continuous.continuousOn
      hg_diff.differentiableOn fun s hs ↦ ?_
    have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
    have hpoly : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2 - s ^ 3 / 6) (-1 + s - s ^ 2 / 2) s := by
      have ha : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) s :=
        (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
      have hb : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) ((2 : ℕ) * s ^ (2 - 1) / 2) s :=
        (hasDerivAt_pow 2 s).div_const 2
      have hc : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) ((3 : ℕ) * s ^ (3 - 1) / 6) s :=
        (hasDerivAt_pow 3 s).div_const 6
      have habc := (ha.fun_add hb).fun_sub hc
      have heq : (0 - 1 : ℝ) + (2 : ℕ) * s ^ (2 - 1) / 2 - (3 : ℕ) * s ^ (3 - 1) / 6 =
          -1 + s - s ^ 2 / 2 := by norm_num; ring
      rwa [heq] at habc
    have hd : HasDerivAt g (1 - s + s ^ 2 / 2 - Real.exp (-s)) s := by
      have hsub := (hd_exp s).fun_sub hpoly
      have heq : -Real.exp (-s) - (-1 + s - s ^ 2 / 2) = 1 - s + s ^ 2 / 2 - Real.exp (-s) := by
        ring
      rwa [heq] at hsub
    rw [hd.deriv]
    linarith [h1 s hs0]
  have h0 : g 0 ≤ g x := hg (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp only [g, neg_zero, Real.exp_zero] at h0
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

/-- **Analytic upper bound on `Z g 4 2 β`** for any `g > 0`, `β ≥ 0`, and weights
`γ₂, γ₄, η ∈ (0, 1]` satisfying positivity of all 6 excitation gaps. -/
theorem Z_42_le_analytic {g β γ₂ γ₄ η : ℝ} (hg : 0 < g) (hβ : 0 ≤ β)
    (hγ₂ : 0 < γ₂) (hγ₂1 : γ₂ ≤ 1) (hγ₄ : 0 < γ₄) (hγ₄1 : γ₄ ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hg12 : 0 < 4 * g - (6 * γ₂ + 10 * γ₄))
    (hg1  : 0 < 2 * g - 4 - 12 * η)
    (hg2o : 0 < 4 * g - 6 / γ₂ - 10)
    (hg3  : 0 < 6 * g - 3 / η - 13)
    (hg4  : 0 < 8 * g - 6 / γ₄ - 10)
    (hg5  : 0 < 10 * g - 16) :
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
