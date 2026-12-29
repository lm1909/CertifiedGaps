/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Elementary Half-Plane Stability for Spin-1/2 Strand Gates

This module develops a completely self-contained, elementary theory of upper half-plane stability
(`HStable`) for homogeneous multiaffine polynomials and the multiaffine symbols of Hamming-weight-
preserving spin-1/2 strand operators.

No complex analysis (neither Hurwitz's theorem nor Grace–Walsh–Szegő) is used:
* Stability of the elementary 2-strand gates (`edgeGate` and `swapAvg`) follows from an explicit
  3-square Lorentzian identity and Cauchy–Schwarz (`hstable_of_lorentz_decomp`).
* Preservation of stability under variable specialization (`coeffZero`, `coeffOne`) and wire
  contraction (`contractPair`, hence matrix multiplication `hstable_mul`) is proved directly via
  homogeneity, the quadratic formula in `ℂ`, and factoring out the multiplicity of `0` in a 1D
  polynomial slice.
* Extracting a 4-variable quadratic from a stable matrix symbol yields the closed minor inequality
  `√(M(A,A) M(A',A')) ≤ √(M(B,B) M(I,I)) + (M(A,A') + M(A',A)) / 2` (`minor_bound_of_hstable`),
  which passes to the Trotter and symmetrization limits by continuity alone.
-/

open scoped BigOperators
open Filter Topology Complex

namespace Leaderboard.TripletFirst

/-! ### 1. Elementary complex-plane helpers -/

/-- For `k ≥ 1` and `c ≠ 0`, there is a unit complex number `u₀` with `u₀ ^ k * c = I * ‖c‖`. -/
lemma exists_unit_pow_mul_eq_I {k : ℕ} (hk : 1 ≤ k) {c : ℂ} (_hc : c ≠ 0) :
    ∃ u₀ : ℂ, ‖u₀‖ = 1 ∧ u₀ ^ k * c = Complex.I * (‖c‖ : ℂ) := by
  let θ : ℝ := (Real.pi / 2 - Complex.arg c) / (k : ℝ)
  refine ⟨Complex.exp ((θ : ℂ) * Complex.I), Complex.norm_exp_ofReal_mul_I θ, ?_⟩
  rw [← Complex.exp_nat_mul]
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have harg : (k : ℂ) * ((θ : ℂ) * Complex.I) =
      (((Real.pi / 2 - Complex.arg c : ℝ) : ℂ) * Complex.I) := by
    have hk_ne' : (k : ℂ) ≠ 0 := by exact_mod_cast hk_ne
    simp only [θ]
    push_cast
    field_simp [hk_ne']
  rw [harg]
  conv_lhs => rhs; rw [← Complex.norm_mul_exp_arg_mul_I c]
  have hmul : Complex.exp (((Real.pi / 2 - Complex.arg c : ℝ) : ℂ) * Complex.I) *
      ((‖c‖ : ℂ) * Complex.exp ((Complex.arg c : ℂ) * Complex.I)) =
      (‖c‖ : ℂ) * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hmul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I, mul_comm]

/-- A nonzero polynomial vanishing at `0` factors as `X ^ k * q₁` with `k ≥ 1` and `q₁(0) ≠ 0`. -/
lemma poly_eval_zero_factors (q : Polynomial ℂ) (hq0 : q ≠ 0) (heval : q.eval 0 = 0) :
    ∃ (k : ℕ) (q₁ : Polynomial ℂ), 1 ≤ k ∧ q₁.eval 0 ≠ 0 ∧
      ∀ s : ℂ, q.eval s = s ^ k * q₁.eval s := by
  induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
  | h d ih =>
    have hdvd : Polynomial.X ∣ q := by
      rw [show (Polynomial.X : Polynomial ℂ) = Polynomial.X - Polynomial.C 0 by simp,
        Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
      exact heval
    obtain ⟨r, hr⟩ := hdvd
    have hr_ne : r ≠ 0 := by
      intro h; apply hq0; rw [hr, h, mul_zero]
    by_cases hr0 : r.eval 0 = 0
    · have hdeg : r.natDegree < d := by
        rw [← hn, hr, Polynomial.natDegree_X_mul hr_ne]
        omega
      obtain ⟨k, q₁, hk, hq₁, hfeq⟩ := ih r.natDegree hdeg r hr_ne hr0 rfl
      refine ⟨k + 1, q₁, by omega, hq₁, fun s ↦ ?_⟩
      rw [hr, Polynomial.eval_mul, Polynomial.eval_X, hfeq s, pow_succ']
      ring
    · refine ⟨1, r, le_rfl, hr0, fun s ↦ ?_⟩
      rw [hr, Polynomial.eval_mul, Polynomial.eval_X, pow_one]

/-- If `q ≠ 0`, `q(0) = 0`, and `p(0) ≠ 0`, then `Im (q(s) / p(s))` takes positive values
arbitrarily close to `0`. -/
lemma exists_norm_lt_im_div_pos {p q : Polynomial ℂ} (hp0 : p.eval 0 ≠ 0)
    (hq_ne : q ≠ 0) (hq0 : q.eval 0 = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : ℂ, ‖s‖ < δ ∧ 0 < (q.eval s / p.eval s).im := by
  obtain ⟨k, q₁, hk, hq₁0, hfac⟩ := poly_eval_zero_factors q hq_ne hq0
  set c : ℂ := q₁.eval 0 / p.eval 0
  have hc : c ≠ 0 := div_ne_zero hq₁0 hp0
  obtain ⟨u₀, hu₀_norm, hu₀_eq⟩ := exists_unit_pow_mul_eq_I hk hc
  let f : ℝ → ℝ := fun ε ↦
    (u₀ ^ k * (q₁.eval ((ε : ℂ) * u₀) / p.eval ((ε : ℂ) * u₀))).im
  have hf_cont : ContinuousAt f 0 := by
    have h1 : ContinuousAt (fun ε : ℝ ↦ (ε : ℂ) * u₀) 0 :=
      (Complex.continuous_ofReal.continuousAt).mul continuousAt_const
    have hq_cont : ContinuousAt (fun ε : ℝ ↦ q₁.eval ((ε : ℂ) * u₀)) 0 :=
      q₁.continuous.continuousAt.comp h1
    have hp_cont : ContinuousAt (fun ε : ℝ ↦ p.eval ((ε : ℂ) * u₀)) 0 :=
      p.continuous.continuousAt.comp h1
    have hp_ne0 : p.eval ((0 : ℝ) * u₀) ≠ 0 := by simpa using hp0
    have hdiv : ContinuousAt (fun ε : ℝ ↦ q₁.eval ((ε : ℂ) * u₀) / p.eval ((ε : ℂ) * u₀)) 0 :=
      hq_cont.div hp_cont hp_ne0
    exact Complex.continuous_im.continuousAt.comp (continuousAt_const.mul hdiv)
  have hf0 : 0 < f 0 := by
    simp only [f, Complex.ofReal_zero, zero_mul]
    change 0 < (u₀ ^ k * c).im
    rw [hu₀_eq]
    simp [norm_pos_iff.mpr hc]
  have hmem : {ε : ℝ | 0 < f ε} ∈ 𝓝 (0 : ℝ) :=
    hf_cont.eventually (Ioi_mem_nhds hf0)
  rw [Metric.mem_nhds_iff] at hmem
  obtain ⟨η, hη_pos, hη_sub⟩ := hmem
  set ε : ℝ := min (δ / 2) (η / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (half_pos hη_pos)
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hε_in : ε ∈ Metric.ball (0 : ℝ) η := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη_pos)
  have hfε : 0 < f ε := hη_sub hε_in
  refine ⟨(ε : ℂ) * u₀, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos, hu₀_norm, mul_one]
    exact hε_lt_δ
  · rw [hfac ((ε : ℂ) * u₀), mul_pow, ← Complex.ofReal_pow, mul_assoc, mul_div_assoc]
    rw [Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [mul_div_assoc]
    exact mul_pos (pow_pos hε_pos k) hfε

/-- Dual version: `Im (q(s) / p(s))` also takes negative values arbitrarily close to `0`. -/
lemma exists_norm_lt_im_div_neg {p q : Polynomial ℂ} (hp0 : p.eval 0 ≠ 0)
    (hq_ne : q ≠ 0) (hq0 : q.eval 0 = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : ℂ, ‖s‖ < δ ∧ (q.eval s / p.eval s).im < 0 := by
  have hnq_ne : -q ≠ 0 := neg_ne_zero.mpr hq_ne
  have hnq0 : (-q).eval 0 = 0 := by simp [hq0]
  obtain ⟨s, hs_norm, hs_pos⟩ := exists_norm_lt_im_div_pos hp0 hnq_ne hnq0 hδ
  refine ⟨s, hs_norm, ?_⟩
  simp only [Polynomial.eval_neg, neg_div, Complex.neg_im] at hs_pos
  linarith

/-- Every complex number has a square root in `ℂ`. -/
lemma exists_sq_eq (w : ℂ) : ∃ r : ℂ, r ^ 2 = w := by
  by_cases hw : w = 0
  · exact ⟨0, by simp [hw]⟩
  · refine ⟨(Real.sqrt ‖w‖ : ℂ) * Complex.exp ((Complex.arg w / 2 : ℝ) * Complex.I), ?_⟩
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg w), ← Complex.exp_nat_mul]
    have h2 : ((2 : ℕ) : ℂ) * (((Complex.arg w / 2 : ℝ) : ℂ) * Complex.I) =
        (Complex.arg w : ℂ) * Complex.I := by
      push_cast; ring
    rw [h2, Complex.norm_mul_exp_arg_mul_I]

/-- Every complex number outside `[0, ∞)` has a square root in the open upper half-plane. -/
lemma exists_sq_eq_im_pos {w : ℂ} (hw : ¬ (w.im = 0 ∧ 0 ≤ w.re)) :
    ∃ y : ℂ, 0 < y.im ∧ y ^ 2 = w := by
  obtain ⟨r, hr⟩ := exists_sq_eq w
  rcases lt_trichotomy r.im 0 with hlt | heq | hgt
  · exact ⟨-r, by simp [hlt], by rw [neg_sq, hr]⟩
  · exfalso
    apply hw
    have hr_real : r = (r.re : ℂ) := Complex.ext rfl (by simp [heq])
    rw [← hr, hr_real, ← Complex.ofReal_pow]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact sq_nonneg r.re⟩
  · exact ⟨r, hgt, hr⟩

/-- The negative inverse maps the open upper half-plane into itself. -/
lemma im_neg_inv_pos {z : ℂ} (hz : 0 < z.im) : 0 < (-z⁻¹).im := by
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hz (Complex.normSq_pos.mpr (by intro h; rw [h] at hz; simp at hz))

/-- If `Im u < 0`, then `Im (u⁻¹) > 0`. -/
lemma im_inv_pos_of_im_neg {u : ℂ} (hu : u.im < 0) : 0 < (u⁻¹).im := by
  rw [Complex.inv_im]
  exact div_pos (by linarith) (Complex.normSq_pos.mpr (by intro h; rw [h] at hu; simp at hu))

/-- Every complex number is a difference of two elements of the open upper half-plane. -/
lemma exists_uhp_sub_eq (w : ℂ) : ∃ y v : ℂ, 0 < y.im ∧ 0 < v.im ∧ y - v = w := by
  let t : ℝ := max 1 (1 - w.im)
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hwt : 0 < w.im + t := by
    have : 1 - w.im ≤ t := le_max_right _ _
    linarith
  refine ⟨w + (t : ℂ) * Complex.I, (t : ℂ) * Complex.I, ?_, ?_, by ring⟩
  · simp [hwt]
  · simp [ht]

/-- Every complex number is the difference `v⁻¹ - y⁻¹` for `y, v` in the open upper half-plane. -/
lemma exists_uhp_inv_sub_inv_eq (w : ℂ) :
    ∃ y v : ℂ, 0 < y.im ∧ 0 < v.im ∧ v⁻¹ - y⁻¹ = w := by
  obtain ⟨ζ₁, ζ₂, hζ₁, hζ₂, hsub⟩ := exists_uhp_sub_eq w
  refine ⟨-ζ₁⁻¹, -ζ₂⁻¹, im_neg_inv_pos hζ₁, im_neg_inv_pos hζ₂, ?_⟩
  simp only [inv_neg, inv_inv]
  linear_combination hsub

/-! ### 2. Homogeneous multiaffine polynomials and `HStable` -/

section Multiaffine

/-- Evaluate a multiaffine polynomial represented by its subset coefficients `c : Finset α → ℂ`. -/
def evalMA {α : Type*} [Fintype α] [DecidableEq α] (c : Finset α → ℂ) (z : α → ℂ) : ℂ :=
  ∑ S : Finset α, c S * ∏ i ∈ S, z i

/-- A multiaffine polynomial is homogeneous of degree `d` if all nonzero terms have size `d`. -/
def HomogMA {α : Type*} [Fintype α] [DecidableEq α] (d : ℕ) (c : Finset α → ℂ) : Prop :=
  ∀ S : Finset α, c S ≠ 0 → S.card = d

/-- Upper half-plane stability: nonvanishing on `{z : α → ℂ | ∀ i, 0 < (z i).im}`. -/
def HStable {α : Type*} [Fintype α] [DecidableEq α] (c : Finset α → ℂ) : Prop :=
  ∀ z : α → ℂ, (∀ i, 0 < (z i).im) → evalMA c z ≠ 0

/-- Nonnegative real coefficients (all entries in `[0, ∞) ⊂ ℂ`). -/
def NonnegRealMA {α : Type*} (c : Finset α → ℂ) : Prop :=
  ∀ S : Finset α, ∃ r : ℝ, 0 ≤ r ∧ c S = (r : ℂ)

/-- Evaluation of a homogeneous multiaffine polynomial scales by `λ ^ d`. -/
lemma evalMA_smul {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ} {c : Finset α → ℂ}
    (hc : HomogMA d c) (lam : ℂ) (z : α → ℂ) :
    evalMA c (fun i ↦ lam * z i) = lam ^ d * evalMA c z := by
  simp only [evalMA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : c S = 0
  · simp [hS]
  · rw [Finset.prod_mul_distrib, Finset.prod_const, hc S hS]
    ring

/-- The 1D polynomial slice `s ↦ evalMA c (fun i ↦ z₀ i + s)`. -/
noncomputable def slicePoly {α : Type*} [Fintype α] [DecidableEq α]
    (c : Finset α → ℂ) (z₀ : α → ℂ) : Polynomial ℂ :=
  ∑ S : Finset α, Polynomial.C (c S) * ∏ i ∈ S, (Polynomial.C (z₀ i) + Polynomial.X)

lemma slicePoly_eval {α : Type*} [Fintype α] [DecidableEq α]
    (c : Finset α → ℂ) (z₀ : α → ℂ) (s : ℂ) :
    (slicePoly c z₀).eval s = evalMA c (fun i ↦ z₀ i + s) := by
  unfold slicePoly evalMA
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_mul, map_prod]
  simp

/-- Evaluation `evalMA c` is continuous in `z`. -/
lemma continuous_evalMA {α : Type*} [Fintype α] [DecidableEq α] (c : Finset α → ℂ) :
    Continuous (evalMA c) := by
  unfold evalMA
  have hsum : ∀ (T : Finset (Finset α)),
      Continuous (fun z : α → ℂ ↦ ∑ S ∈ T, c S * ∏ i ∈ S, z i) := by
    intro T
    induction T using Finset.induction with
    | empty => simpa using continuous_const
    | insert S T hST ih =>
      simp_rw [Finset.sum_insert hST]
      have hprod : ∀ U : Finset α, Continuous (fun z : α → ℂ ↦ ∏ i ∈ U, z i) := by
        intro U
        induction U using Finset.induction with
        | empty => simpa using continuous_const
        | insert a U ha ihU =>
          simp_rw [Finset.prod_insert ha]
          exact (continuous_apply a).mul ihU
      exact (continuous_const.mul (hprod S)).add ih
  exact hsum Finset.univ

/-- If `c` is degree-`d` homogeneous and `evalMA c (fun _ ↦ 1) ≠ 0`, then `slicePoly c z₀ ≠ 0`. -/
lemma slicePoly_ne_zero {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ} {c : Finset α → ℂ}
    (hc : HomogMA d c) (h1 : evalMA c (fun _ ↦ 1) ≠ 0) (z₀ : α → ℂ) :
    slicePoly c z₀ ≠ 0 := by
  intro hzero
  have hlim : Tendsto (fun t : ℝ ↦ evalMA c (fun i ↦ (t : ℂ)⁻¹ * z₀ i + 1))
      atTop (𝓝 (evalMA c (fun _ ↦ 1))) := by
    have harg : Tendsto (fun t : ℝ ↦ fun i : α ↦ (t : ℂ)⁻¹ * z₀ i + 1)
        atTop (𝓝 (fun _ : α ↦ (1 : ℂ))) := by
      rw [tendsto_pi_nhds]
      intro i
      have ht0 : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹) atTop (𝓝 0) := by
        have h1' : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
        have h2' := (Complex.continuous_ofReal.tendsto 0).comp h1'
        simpa [Function.comp_def, Complex.ofReal_inv] using h2'
      simpa using (ht0.mul_const (z₀ i)).add_const 1
    exact ((continuous_evalMA c).tendsto _).comp harg
  have hev : ∀ᶠ t : ℝ in atTop, evalMA c (fun i ↦ (t : ℂ)⁻¹ * z₀ i + 1) = 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hsmul := evalMA_smul hc (t : ℂ)⁻¹ (fun i ↦ z₀ i + (t : ℂ))
    have hfun : (fun i ↦ (t : ℂ)⁻¹ * (z₀ i + (t : ℂ))) =
        (fun i ↦ (t : ℂ)⁻¹ * z₀ i + 1) := by
      ext i; rw [mul_add, inv_mul_cancel₀ ht_ne]
    have hz_ev : evalMA c (fun i ↦ z₀ i + (t : ℂ)) = 0 := by
      rw [← slicePoly_eval, hzero, Polynomial.eval_zero]
    rw [hfun, hz_ev, mul_zero] at hsmul
    exact hsmul
  have hlim0 : Tendsto (fun t : ℝ ↦ evalMA c (fun i ↦ (t : ℂ)⁻¹ * z₀ i + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hev.mono fun _ ht ↦ ht.symm)
  exact h1 (tendsto_nhds_unique hlim hlim0)

/-- Equivalence of `Finset`s induced by an equivalence `e : α ≃ β`. -/
def finsetMapEquiv {α β : Type*} (e : α ≃ β) : Finset α ≃ Finset β where
  toFun S := S.map e.toEmbedding
  invFun T := T.map e.symm.toEmbedding
  left_inv S := by ext a; simp
  right_inv T := by ext b; simp

/-- Reindex variables along an equivalence `e : α ≃ β`. -/
def reindexMA {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (c : Finset α → ℂ) : Finset β → ℂ :=
  fun S ↦ c (S.map e.symm.toEmbedding)

lemma evalMA_reindexMA {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (c : Finset α → ℂ) (z : β → ℂ) :
    evalMA (reindexMA e c) z = evalMA c (z ∘ e) := by
  unfold evalMA reindexMA
  refine Fintype.sum_equiv (finsetMapEquiv e.symm) _ _ fun S ↦ ?_
  congr 1
  simp only [finsetMapEquiv, Equiv.coe_fn_mk, Finset.prod_map, Function.comp_apply,
    Equiv.toEmbedding_apply, Equiv.apply_symm_apply]

lemma homogMA_reindexMA {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {d : ℕ} {c : Finset α → ℂ} (hc : HomogMA d c) :
    HomogMA d (reindexMA e c) := by
  intro S hS
  have := hc (S.map e.symm.toEmbedding) hS
  simpa using this

lemma hstable_reindexMA {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {c : Finset α → ℂ} (hc : HStable c) :
    HStable (reindexMA e c) := by
  intro z hz
  rw [evalMA_reindexMA]
  exact hc (z ∘ e) fun i ↦ hz (e i)

/-- Tensor product of two multiaffine polynomials on `α` and `β`. -/
noncomputable def tensorMA {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (c₁ : Finset α → ℂ) (c₂ : Finset β → ℂ) : Finset (α ⊕ β) → ℂ :=
  fun S ↦ c₁ (S.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective)) *
    c₂ (S.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective))

/-- Equivalence splitting `Finset (α ⊕ β)` into `Finset α × Finset β`. -/
noncomputable def finsetSumEquiv {α β : Type*} [DecidableEq α] [DecidableEq β] :
    Finset (α ⊕ β) ≃ Finset α × Finset β where
  toFun S :=
    (S.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective),
     S.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective))
  invFun p := p.1.disjSum p.2
  left_inv S := by
    ext x
    cases x <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]
  right_inv p := by
    ext x <;> simp

lemma evalMA_tensorMA {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (c₁ : Finset α → ℂ) (c₂ : Finset β → ℂ) (z : α ⊕ β → ℂ) :
    evalMA (tensorMA c₁ c₂) z = evalMA c₁ (z ∘ Sum.inl) * evalMA c₂ (z ∘ Sum.inr) := by
  unfold evalMA tensorMA
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finsetSumEquiv _ _ fun S ↦ ?_
  set S₁ := S.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective)
  set S₂ := S.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective)
  have hS : S = S₁.disjSum S₂ := (finsetSumEquiv.left_inv S).symm
  have hprod : ∏ x ∈ S, z x = (∏ a ∈ S₁, z (Sum.inl a)) * (∏ b ∈ S₂, z (Sum.inr b)) := by
    conv_lhs => rw [hS]
    rw [Finset.prod_disjSum]
  simp only [finsetSumEquiv, Equiv.coe_fn_mk, Function.comp_apply, hprod]
  ring

lemma homogMA_tensorMA {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {d₁ d₂ : ℕ} {c₁ : Finset α → ℂ} {c₂ : Finset β → ℂ}
    (hc₁ : HomogMA d₁ c₁) (hc₂ : HomogMA d₂ c₂) :
    HomogMA (d₁ + d₂) (tensorMA c₁ c₂) := by
  intro S hS
  unfold tensorMA at hS
  have h1 : c₁ (S.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective)) ≠ 0 :=
    left_ne_zero_of_mul hS
  have h2 : c₂ (S.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective)) ≠ 0 :=
    right_ne_zero_of_mul hS
  have hS_eq : S = (S.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective)).disjSum
      (S.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective)) :=
    (finsetSumEquiv.left_inv S).symm
  rw [hS_eq, Finset.card_disjSum, hc₁ _ h1, hc₂ _ h2]

lemma hstable_tensorMA {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {c₁ : Finset α → ℂ} {c₂ : Finset β → ℂ} (hc₁ : HStable c₁) (hc₂ : HStable c₂) :
    HStable (tensorMA c₁ c₂) := by
  intro z hz
  rw [evalMA_tensorMA]
  exact mul_ne_zero (hc₁ _ fun a ↦ hz (Sum.inl a)) (hc₂ _ fun b ↦ hz (Sum.inr b))

/-! ### 3. Specialization (`coeffZero`, `coeffOne`) and wire contraction (`contractPair`) -/

/-- Coefficient of `w ^ 0` in the distinguished variable `none : Option α`. -/
def coeffZero {α : Type*} [DecidableEq α] (c : Finset (Option α) → ℂ) : Finset α → ℂ :=
  fun S ↦ c (S.map ⟨some, Option.some_injective α⟩)

/-- Coefficient of `w ^ 1` in the distinguished variable `none : Option α`. -/
def coeffOne {α : Type*} [DecidableEq α] (c : Finset (Option α) → ℂ) : Finset α → ℂ :=
  fun S ↦ c (insert none (S.map ⟨some, Option.some_injective α⟩))

/-- Equivalence splitting `Finset (Option α)` into `Bool × Finset α` according to `none ∈ S`. -/
noncomputable def finsetOptionEquiv {α : Type*} [DecidableEq α] :
    Finset (Option α) ≃ Bool × Finset α where
  toFun S := (decide (none ∈ S), S.preimage some (Set.injOn_of_injective (Option.some_injective α)))
  invFun p :=
    if p.1 then insert none (p.2.map ⟨some, Option.some_injective α⟩)
    else p.2.map ⟨some, Option.some_injective α⟩
  left_inv S := by
    ext x
    cases x with
    | none => by_cases h : none ∈ S <;> simp [h]
    | some a => by_cases h : none ∈ S <;> simp [h]
  right_inv p := by
    rcases p with ⟨b, T⟩
    cases b <;> ext x <;> simp

lemma evalMA_option {α : Type*} [Fintype α] [DecidableEq α]
    (c : Finset (Option α) → ℂ) (w : ℂ) (z : α → ℂ) :
    evalMA c (Option.elim' w z) = evalMA (coeffZero c) z + w * evalMA (coeffOne c) z := by
  unfold evalMA
  rw [Fintype.sum_equiv finsetOptionEquiv _ (fun p ↦
    c (finsetOptionEquiv.symm p) * ∏ x ∈ finsetOptionEquiv.symm p, Option.elim' w z x)
    (fun S ↦ by simp)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp [finsetOptionEquiv, coeffZero, Finset.prod_map]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hnot : (none : Option α) ∉ S.map ⟨some, Option.some_injective α⟩ := by simp
    simp only [finsetOptionEquiv, Equiv.coe_fn_symm_mk, ↓reduceIte, coeffOne,
      Finset.prod_insert hnot, Option.elim'_none, Finset.prod_map, Function.Embedding.coeFn_mk,
      Option.elim'_some]
    ring

lemma homogMA_coeffZero {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ}
    {c : Finset (Option α) → ℂ} (hc : HomogMA d c) :
    HomogMA d (coeffZero c) := by
  intro S hS
  have := hc (S.map ⟨some, Option.some_injective α⟩) hS
  simpa using this

lemma homogMA_coeffOne {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ}
    {c : Finset (Option α) → ℂ} (hc : HomogMA d c) :
    HomogMA (d - 1) (coeffOne c) := by
  intro S hS
  have hnot : (none : Option α) ∉ S.map ⟨some, Option.some_injective α⟩ := by simp
  have := hc (insert none (S.map ⟨some, Option.some_injective α⟩)) hS
  rw [Finset.card_insert_of_notMem hnot, Finset.card_map] at this
  omega

/-- Elementary neighborhood radius around `z₀ ∈ ℍ^α` staying in `ℍ^α`. -/
lemma exists_delta_uhp {α : Type*} [Finite α] {z₀ : α → ℂ} (hz₀ : ∀ i, 0 < (z₀ i).im) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℂ, ‖s‖ < δ → ∀ i, 0 < (z₀ i + s).im := by
  have : Fintype α := Fintype.ofFinite α
  by_cases hα : IsEmpty α
  · exact ⟨1, zero_lt_one, fun _ _ i ↦ hα.elim i⟩
  · have : Nonempty α := not_isEmpty_iff.mp hα
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i ↦ (z₀ i).im)
      Finset.univ_nonempty
    refine ⟨(z₀ i₀).im, hz₀ i₀, fun s hs i ↦ ?_⟩
    have him_le : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
    have hmin : (z₀ i₀).im ≤ (z₀ i).im := hi₀ i (Finset.mem_univ i)
    have h1 : -s.im ≤ |s.im| := neg_le_abs s.im
    rw [Complex.add_im]
    linarith

/-- Setting one variable to `0` preserves `HStable` when `coeffZero` does not vanish at `1`. -/
theorem hstable_coeffZero {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ}
    {c : Finset (Option α) → ℂ} (hc_hom : HomogMA d c) (hc_st : HStable c)
    (h1 : evalMA (coeffZero c) (fun _ ↦ 1) ≠ 0) :
    HStable (coeffZero c) := by
  intro z₀ hz₀ hG0
  by_cases hH0 : evalMA (coeffOne c) z₀ = 0
  · apply hc_st (Option.elim' Complex.I z₀)
    · intro x; cases x with | none => simp | some i => exact hz₀ i
    · rw [evalMA_option, hG0, hH0, mul_zero, add_zero]
  · obtain ⟨δ₁, hδ₁, hδ₁_uhp⟩ := exists_delta_uhp hz₀
    let p : Polynomial ℂ := slicePoly (coeffOne c) z₀
    let q : Polynomial ℂ := slicePoly (coeffZero c) z₀
    have hp0 : p.eval 0 ≠ 0 := by simpa [p, slicePoly_eval] using hH0
    have hq0 : q.eval 0 = 0 := by simpa [q, slicePoly_eval] using hG0
    have hq_ne : q ≠ 0 := slicePoly_ne_zero (homogMA_coeffZero hc_hom) h1 z₀
    have hp_cont : ContinuousAt (fun s : ℂ ↦ p.eval s) 0 := p.continuous.continuousAt
    have hmem : {s : ℂ | p.eval s ≠ 0} ∈ 𝓝 (0 : ℂ) :=
      hp_cont.eventually (isOpen_ne.mem_nhds hp0)
    rw [Metric.mem_nhds_iff] at hmem
    obtain ⟨δ₂, hδ₂, hδ₂_ne⟩ := hmem
    set δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    obtain ⟨s, hs_norm, hs_neg⟩ := exists_norm_lt_im_div_neg hp0 hq_ne hq0 hδ
    have hs_uhp : ∀ i, 0 < (z₀ i + s).im := hδ₁_uhp s (lt_of_lt_of_le hs_norm (min_le_left _ _))
    have hps_ne : p.eval s ≠ 0 := hδ₂_ne (by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le hs_norm (min_le_right _ _))
    set w : ℂ := -(q.eval s / p.eval s)
    have hw_im : 0 < w.im := by simp [w, hs_neg]
    apply hc_st (Option.elim' w (fun i ↦ z₀ i + s))
    · intro x; cases x with | none => exact hw_im | some i => exact hs_uhp i
    · rw [evalMA_option, ← slicePoly_eval, ← slicePoly_eval]
      change q.eval s + -(q.eval s / p.eval s) * p.eval s = 0
      field_simp [hps_ne]
      ring

/-- Taking the coefficient of one variable preserves `HStable` when `coeffOne` does not vanish
at `1`. -/
theorem hstable_coeffOne {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ}
    {c : Finset (Option α) → ℂ} (hc_hom : HomogMA d c) (hc_st : HStable c)
    (h1 : evalMA (coeffOne c) (fun _ ↦ 1) ≠ 0) :
    HStable (coeffOne c) := by
  intro z₀ hz₀ hH0
  by_cases hG0 : evalMA (coeffZero c) z₀ = 0
  · apply hc_st (Option.elim' Complex.I z₀)
    · intro x; cases x with | none => simp | some i => exact hz₀ i
    · rw [evalMA_option, hG0, hH0, mul_zero, add_zero]
  · obtain ⟨δ₁, hδ₁, hδ₁_uhp⟩ := exists_delta_uhp hz₀
    let p : Polynomial ℂ := slicePoly (coeffZero c) z₀
    let q : Polynomial ℂ := slicePoly (coeffOne c) z₀
    have hp0 : p.eval 0 ≠ 0 := by simpa [p, slicePoly_eval] using hG0
    have hq0 : q.eval 0 = 0 := by simpa [q, slicePoly_eval] using hH0
    have hq_ne : q ≠ 0 := slicePoly_ne_zero (homogMA_coeffOne hc_hom) h1 z₀
    have hp_cont : ContinuousAt (fun s : ℂ ↦ p.eval s) 0 := p.continuous.continuousAt
    have hmem : {s : ℂ | p.eval s ≠ 0} ∈ 𝓝 (0 : ℂ) :=
      hp_cont.eventually (isOpen_ne.mem_nhds hp0)
    rw [Metric.mem_nhds_iff] at hmem
    obtain ⟨δ₂, hδ₂, hδ₂_ne⟩ := hmem
    set δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    obtain ⟨s, hs_norm, hs_pos⟩ := exists_norm_lt_im_div_pos hp0 hq_ne hq0 hδ
    have hs_uhp : ∀ i, 0 < (z₀ i + s).im := hδ₁_uhp s (lt_of_lt_of_le hs_norm (min_le_left _ _))
    have hps_ne : p.eval s ≠ 0 := hδ₂_ne (by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le hs_norm (min_le_right _ _))
    have hqs_ne : q.eval s ≠ 0 := by
      intro h; rw [h, zero_div] at hs_pos; simp at hs_pos
    set u : ℂ := q.eval s / p.eval s
    set w : ℂ := -u⁻¹
    have hw_im : 0 < w.im := im_neg_inv_pos hs_pos
    apply hc_st (Option.elim' w (fun i ↦ z₀ i + s))
    · intro x; cases x with | none => exact hw_im | some i => exact hs_uhp i
    · rw [evalMA_option, ← slicePoly_eval, ← slicePoly_eval]
      change p.eval s + -(q.eval s / p.eval s)⁻¹ * q.eval s = 0
      field_simp [hps_ne, hqs_ne]
      ring

/-- Pair contraction `F(z, y, v) = A + B y + C v + D y v ↦ B + C`. -/
def contractPair {α : Type*} [DecidableEq α] (c : Finset (Option (Option α)) → ℂ) :
    Finset α → ℂ :=
  fun S ↦ coeffZero (coeffOne c) S + coeffOne (coeffZero c) S

lemma evalMA_pair {α : Type*} [Fintype α] [DecidableEq α]
    (c : Finset (Option (Option α)) → ℂ) (y v : ℂ) (z : α → ℂ) :
    evalMA c (Option.elim' y (Option.elim' v z)) =
      evalMA (coeffZero (coeffZero c)) z +
      y * evalMA (coeffZero (coeffOne c)) z +
      v * evalMA (coeffOne (coeffZero c)) z +
      y * v * evalMA (coeffOne (coeffOne c)) z := by
  rw [evalMA_option, evalMA_option, evalMA_option]
  ring

lemma evalMA_contractPair {α : Type*} [Fintype α] [DecidableEq α]
    (c : Finset (Option (Option α)) → ℂ) (z : α → ℂ) :
    evalMA (contractPair c) z =
      evalMA (coeffZero (coeffOne c)) z + evalMA (coeffOne (coeffZero c)) z := by
  simp [evalMA, contractPair, add_mul, Finset.sum_add_distrib]

lemma homogMA_contractPair {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ}
    {c : Finset (Option (Option α)) → ℂ} (hc : HomogMA d c) :
    HomogMA (d - 1) (contractPair c) := by
  intro S hS
  unfold contractPair at hS
  by_cases h1 : coeffZero (coeffOne c) S ≠ 0
  · exact homogMA_coeffZero (homogMA_coeffOne hc) S h1
  · push Not at h1
    have h2 : coeffOne (coeffZero c) S ≠ 0 := by intro h; apply hS; simp [h1, h]
    exact homogMA_coeffOne (homogMA_coeffZero hc) S h2

/-- Elementary proof that wire contraction `F(z, y, v) ↦ B(z) + C(z)` preserves `HStable`. -/
theorem hstable_contractPair {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ}
    {c : Finset (Option (Option α)) → ℂ} (hc_hom : HomogMA d c) (hc_st : HStable c)
    (h1 : evalMA (contractPair c) (fun _ ↦ 1) ≠ 0) :
    HStable (contractPair c) := by
  intro z₀ hz₀ hBC0
  set A := coeffZero (coeffZero c)
  set B := coeffZero (coeffOne c)
  set C := coeffOne (coeffZero c)
  set D := coeffOne (coeffOne c)
  set a : ℂ := evalMA A z₀
  set b : ℂ := evalMA B z₀
  set c₀ : ℂ := evalMA C z₀
  set d₀ : ℂ := evalMA D z₀
  have hbc : b + c₀ = 0 := by
    simpa [evalMA_contractPair, B, C, b, c₀] using hBC0
  have hc₀_eq : c₀ = -b := eq_neg_of_add_eq_zero_right hbc
  -- Helper: evaluate `c` at `(y, v, z₀)`
  have hev₀ : ∀ y v : ℂ, 0 < y.im → 0 < v.im →
      a + y * b + v * c₀ + y * v * d₀ ≠ 0 := by
    intro y v hy hv
    have hne := hc_st (Option.elim' y (Option.elim' v z₀)) fun x ↦ by
      cases x with
      | none => exact hy
      | some x' => cases x' with | none => exact hv | some i => exact hz₀ i
    simpa [evalMA_pair, A, B, C, D, a, b, c₀, d₀] using hne
  -- Case 1: `a ≠ 0 ∧ d₀ ≠ 0`
  by_cases had : a ≠ 0 ∧ d₀ ≠ 0
  · obtain ⟨ha, hd₀⟩ := had
    set w : ℂ := -(a / d₀)
    by_cases hw_pos : w.im = 0 ∧ 0 ≤ w.re
    · have hw_ne : w ≠ 0 := neg_ne_zero.mpr (div_ne_zero ha hd₀)
      have hw_re_pos : 0 < w.re := by
        rcases lt_or_eq_of_le hw_pos.2 with h | h
        · exact h
        · exfalso; apply hw_ne; exact Complex.ext (by simpa using h.symm) hw_pos.1
      have hw_eq : w = (w.re : ℂ) := Complex.ext rfl hw_pos.1
      -- Rotate `z₀` by small `exp (I * θ)` keeping `Im > 0`
      have hrot_cont : ContinuousAt (fun θ : ℝ ↦ fun i : α ↦
          Complex.exp ((θ : ℂ) * Complex.I) * z₀ i) 0 := by
        refine continuousAt_pi.mpr fun i ↦ ?_
        exact (Complex.continuous_exp.continuousAt.comp
          (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).mul continuousAt_const
      have hopen : IsOpen {z : α → ℂ | ∀ i, 0 < (z i).im} := by
        have : {z : α → ℂ | ∀ i, 0 < (z i).im} = ⋂ i : α, {z : α → ℂ | 0 < (z i).im} := by
          ext z; simp
        rw [this]
        exact isOpen_iInter_of_finite fun i ↦
          isOpen_Ioi.preimage (Complex.continuous_im.comp (continuous_apply i))
      have hz₀_mem : (fun i ↦ Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * z₀ i) ∈
          {z : α → ℂ | ∀ i, 0 < (z i).im} := by simpa using hz₀
      have hmem : {θ : ℝ | ∀ i, 0 < (Complex.exp ((θ : ℂ) * Complex.I) * z₀ i).im} ∈ 𝓝 (0 : ℝ) :=
        hrot_cont.eventually (hopen.mem_nhds hz₀_mem)
      rw [Metric.mem_nhds_iff] at hmem
      obtain ⟨η, hη_pos, hη_sub⟩ := hmem
      set θ : ℝ := min (Real.pi / 4) (η / 2)
      have hθ_pos : 0 < θ := lt_min (by positivity) (half_pos hη_pos)
      have hθ_lt_pi : θ < Real.pi := by
        have : θ ≤ Real.pi / 4 := min_le_left _ _
        linarith [Real.pi_pos]
      have hθ_in : θ ∈ Metric.ball (0 : ℝ) η := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη_pos)
      have hrot_uhp : ∀ i, 0 < (Complex.exp ((θ : ℂ) * Complex.I) * z₀ i).im := hη_sub hθ_in
      set lam : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
      set r : ℝ := Real.sqrt w.re
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hw_re_pos
      have hy_im : 0 < (lam * (r : ℂ)).im := by
        simp only [lam, Complex.mul_im, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, zero_add]
        exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi) hr_pos
      apply hc_st (fun x ↦ lam * Option.elim' (r : ℂ) (Option.elim' (r : ℂ) z₀) x)
      · intro x
        cases x with
        | none => simpa using hy_im
        | some x' =>
          cases x' with
          | none => simpa using hy_im
          | some i => exact hrot_uhp i
      · rw [evalMA_smul hc_hom, evalMA_pair]
        have hzero : a + (r : ℂ) * b + (r : ℂ) * c₀ + (r : ℂ) * (r : ℂ) * d₀ = 0 := by
          have hr2 : (r : ℂ) * (r : ℂ) = w := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hw_re_pos.le, ← hw_eq]
          rw [hc₀_eq, hr2]
          simp only [w]
          field_simp [hd₀]
          ring
        change lam ^ d * (a + (r : ℂ) * b + (r : ℂ) * c₀ + (r : ℂ) * (r : ℂ) * d₀) = 0
        rw [hzero, mul_zero]
    · obtain ⟨y, hy_im, hy_sq⟩ := exists_sq_eq_im_pos hw_pos
      apply hev₀ y y hy_im hy_im
      rw [hc₀_eq]
      have : a + y * b + y * -b + y * y * d₀ = a + y ^ 2 * d₀ := by ring
      rw [this, hy_sq]
      simp only [w]
      field_simp [hd₀]
      ring
  -- Case 2: `b ≠ 0 ∧ d₀ = 0`
  by_cases hbd : b ≠ 0 ∧ d₀ = 0
  · obtain ⟨hb, hd₀⟩ := hbd
    obtain ⟨y, v, hy, hv, hsub⟩ := exists_uhp_sub_eq (-(a / b))
    apply hev₀ y v hy hv
    rw [hc₀_eq, hd₀]
    have : a + y * b + v * -b + y * v * 0 = a + (y - v) * b := by ring
    rw [this, hsub]
    field_simp [hb]
    ring
  -- Case 3: `b ≠ 0 ∧ a = 0 ∧ d₀ ≠ 0`
  by_cases hba : b ≠ 0 ∧ a = 0 ∧ d₀ ≠ 0
  · obtain ⟨hb, ha, _⟩ := hba
    obtain ⟨y, v, hy, hv, hinv⟩ := exists_uhp_inv_sub_inv_eq (-(d₀ / b))
    have hy_ne : y ≠ 0 := by intro h; rw [h] at hy; simp at hy
    have hv_ne : v ≠ 0 := by intro h; rw [h] at hv; simp at hv
    apply hev₀ y v hy hv
    rw [hc₀_eq, ha]
    have : 0 + y * b + v * -b + y * v * d₀ = y * v * ((v⁻¹ - y⁻¹) * b + d₀) := by
      field_simp [hy_ne, hv_ne]; ring
    rw [this, hinv]
    field_simp [hb]
    ring
  -- Remaining cases must have `b = 0` (hence `c₀ = 0`) and `a = 0 ∨ d₀ = 0`
  have hb0 : b = 0 := by
    by_contra hb
    by_cases hd0 : d₀ = 0
    · exact hbd ⟨hb, hd0⟩
    · by_cases ha0 : a = 0
      · exact hba ⟨hb, ha0, hd0⟩
      · exact had ⟨ha0, hd0⟩
  have hc0 : c₀ = 0 := by rw [hc₀_eq, hb0, neg_zero]
  -- Case 4a: `a = 0 ∧ d₀ = 0`
  by_cases ha0 : a = 0
  · by_cases hd0 : d₀ = 0
    · exact hev₀ Complex.I Complex.I (by simp) (by simp) (by simp [ha0, hb0, hc0, hd0])
    · -- Case 4c: `a = 0, b = c₀ = 0, d₀ ≠ 0`: sum of quadratic roots `y₁ + y₂ = -q / r`
      obtain ⟨δ₁, hδ₁, hδ₁_uhp⟩ := exists_delta_uhp hz₀
      let pP : Polynomial ℂ := slicePoly A z₀
      let qP : Polynomial ℂ := slicePoly (contractPair c) z₀
      let rP : Polynomial ℂ := slicePoly D z₀
      have hr0 : rP.eval 0 ≠ 0 := by simpa [rP, slicePoly_eval, D, d₀] using hd0
      have hq0 : qP.eval 0 = 0 := by simpa [qP, slicePoly_eval] using hBC0
      have hq_ne : qP ≠ 0 := slicePoly_ne_zero (homogMA_contractPair hc_hom) h1 z₀
      have hr_cont : ContinuousAt (fun s : ℂ ↦ rP.eval s) 0 := rP.continuous.continuousAt
      have hmem : {s : ℂ | rP.eval s ≠ 0} ∈ 𝓝 (0 : ℂ) :=
        hr_cont.eventually (isOpen_ne.mem_nhds hr0)
      rw [Metric.mem_nhds_iff] at hmem
      obtain ⟨δ₂, hδ₂, hδ₂_ne⟩ := hmem
      set δ : ℝ := min δ₁ δ₂
      have hδ : 0 < δ := lt_min hδ₁ hδ₂
      obtain ⟨s, hs_norm, hs_neg⟩ := exists_norm_lt_im_div_neg hr0 hq_ne hq0 hδ
      have hs_uhp : ∀ i, 0 < (z₀ i + s).im := hδ₁_uhp s (lt_of_lt_of_le hs_norm (min_le_left _ _))
      have hrs_ne : rP.eval s ≠ 0 := hδ₂_ne (by
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_lt_of_le hs_norm (min_le_right _ _))
      obtain ⟨Δ, hΔ⟩ := exists_sq_eq (qP.eval s ^ 2 - 4 * pP.eval s * rP.eval s)
      set y₁ : ℂ := (-qP.eval s + Δ) / (2 * rP.eval s)
      set y₂ : ℂ := (-qP.eval s - Δ) / (2 * rP.eval s)
      have hroot : ∀ y : ℂ, rP.eval s * y ^ 2 + qP.eval s * y + pP.eval s = 0 → y.im ≤ 0 := by
        intro y hy
        by_contra hy_pos
        push Not at hy_pos
        apply hc_st (Option.elim' y (Option.elim' y (fun i ↦ z₀ i + s)))
        · intro x
          cases x with
          | none => exact hy_pos
          | some x' => cases x' with | none => exact hy_pos | some i => exact hs_uhp i
        · rw [evalMA_pair]
          have hq_eq : qP.eval s =
              evalMA B (fun i ↦ z₀ i + s) + evalMA C (fun i ↦ z₀ i + s) := by
            rw [show qP.eval s = evalMA (contractPair c) (fun i ↦ z₀ i + s) from
              slicePoly_eval _ _ _, evalMA_contractPair]
          have hp_eq : pP.eval s = evalMA A (fun i ↦ z₀ i + s) := slicePoly_eval _ _ _
          have hr_eq : rP.eval s = evalMA D (fun i ↦ z₀ i + s) := slicePoly_eval _ _ _
          linear_combination hy - hr_eq * y ^ 2 - hq_eq * y - hp_eq
      have hy₁_le : y₁.im ≤ 0 := hroot y₁ (by
        have hcalc : rP.eval s * y₁ ^ 2 + qP.eval s * y₁ + pP.eval s =
            (Δ ^ 2 - (qP.eval s ^ 2 - 4 * pP.eval s * rP.eval s)) / (4 * rP.eval s) := by
          simp only [y₁]; field_simp [hrs_ne]; ring
        rw [hcalc, hΔ, sub_self, zero_div])
      have hy₂_le : y₂.im ≤ 0 := hroot y₂ (by
        have hcalc : rP.eval s * y₂ ^ 2 + qP.eval s * y₂ + pP.eval s =
            (Δ ^ 2 - (qP.eval s ^ 2 - 4 * pP.eval s * rP.eval s)) / (4 * rP.eval s) := by
          simp only [y₂]; field_simp [hrs_ne]; ring
        rw [hcalc, hΔ, sub_self, zero_div])
      have hsum : y₁ + y₂ = -(qP.eval s / rP.eval s) := by
        simp only [y₁, y₂]; field_simp [hrs_ne]; ring
      have him_sum : (-(qP.eval s / rP.eval s)).im ≤ 0 := by
        rw [← hsum, Complex.add_im]; linarith
      rw [Complex.neg_im] at him_sum
      linarith
  · -- Case 4b: `a ≠ 0, b = c₀ = 0, d₀ = 0`: sum of inverse roots `u₁ + u₂ = -q / p`
    obtain ⟨δ₁, hδ₁, hδ₁_uhp⟩ := exists_delta_uhp hz₀
    let pP : Polynomial ℂ := slicePoly A z₀
    let qP : Polynomial ℂ := slicePoly (contractPair c) z₀
    let rP : Polynomial ℂ := slicePoly D z₀
    have hp0 : pP.eval 0 ≠ 0 := by simpa [pP, slicePoly_eval, A, a] using ha0
    have hq0 : qP.eval 0 = 0 := by simpa [qP, slicePoly_eval] using hBC0
    have hq_ne : qP ≠ 0 := slicePoly_ne_zero (homogMA_contractPair hc_hom) h1 z₀
    have hp_cont : ContinuousAt (fun s : ℂ ↦ pP.eval s) 0 := pP.continuous.continuousAt
    have hmem : {s : ℂ | pP.eval s ≠ 0} ∈ 𝓝 (0 : ℂ) :=
      hp_cont.eventually (isOpen_ne.mem_nhds hp0)
    rw [Metric.mem_nhds_iff] at hmem
    obtain ⟨δ₂, hδ₂, hδ₂_ne⟩ := hmem
    set δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    obtain ⟨s, hs_norm, hs_pos⟩ := exists_norm_lt_im_div_pos hp0 hq_ne hq0 hδ
    have hs_uhp : ∀ i, 0 < (z₀ i + s).im := hδ₁_uhp s (lt_of_lt_of_le hs_norm (min_le_left _ _))
    have hps_ne : pP.eval s ≠ 0 := hδ₂_ne (by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le hs_norm (min_le_right _ _))
    obtain ⟨Δ, hΔ⟩ := exists_sq_eq (qP.eval s ^ 2 - 4 * pP.eval s * rP.eval s)
    set u₁ : ℂ := (-qP.eval s + Δ) / (2 * pP.eval s)
    set u₂ : ℂ := (-qP.eval s - Δ) / (2 * pP.eval s)
    have hroot : ∀ u : ℂ, pP.eval s * u ^ 2 + qP.eval s * u + rP.eval s = 0 → 0 ≤ u.im := by
      intro u hu
      by_contra hu_neg
      push Not at hu_neg
      have hu_ne : u ≠ 0 := by intro h; rw [h] at hu_neg; simp at hu_neg
      set y : ℂ := u⁻¹
      have hy_pos : 0 < y.im := im_inv_pos_of_im_neg hu_neg
      apply hc_st (Option.elim' y (Option.elim' y (fun i ↦ z₀ i + s)))
      · intro x
        cases x with
        | none => exact hy_pos
        | some x' => cases x' with | none => exact hy_pos | some i => exact hs_uhp i
      · rw [evalMA_pair]
        have hq_eq : qP.eval s =
            evalMA B (fun i ↦ z₀ i + s) + evalMA C (fun i ↦ z₀ i + s) := by
          rw [show qP.eval s = evalMA (contractPair c) (fun i ↦ z₀ i + s) from
            slicePoly_eval _ _ _, evalMA_contractPair]
        have hp_eq : pP.eval s = evalMA A (fun i ↦ z₀ i + s) := slicePoly_eval _ _ _
        have hr_eq : rP.eval s = evalMA D (fun i ↦ z₀ i + s) := slicePoly_eval _ _ _
        have hkey : evalMA A (fun i ↦ z₀ i + s) +
            y * evalMA B (fun i ↦ z₀ i + s) + y * evalMA C (fun i ↦ z₀ i + s) +
            y * y * evalMA D (fun i ↦ z₀ i + s) =
            y ^ 2 * (pP.eval s * u ^ 2 + qP.eval s * u + rP.eval s) := by
          rw [hp_eq, hq_eq, hr_eq]
          simp only [y]
          field_simp [hu_ne]
          ring
        rw [hkey, hu, mul_zero]
    have hu₁_ge : 0 ≤ u₁.im := hroot u₁ (by
      have hcalc : pP.eval s * u₁ ^ 2 + qP.eval s * u₁ + rP.eval s =
          (Δ ^ 2 - (qP.eval s ^ 2 - 4 * pP.eval s * rP.eval s)) / (4 * pP.eval s) := by
        simp only [u₁]; field_simp [hps_ne]; ring
      rw [hcalc, hΔ, sub_self, zero_div])
    have hu₂_ge : 0 ≤ u₂.im := hroot u₂ (by
      have hcalc : pP.eval s * u₂ ^ 2 + qP.eval s * u₂ + rP.eval s =
          (Δ ^ 2 - (qP.eval s ^ 2 - 4 * pP.eval s * rP.eval s)) / (4 * pP.eval s) := by
        simp only [u₂]; field_simp [hps_ne]; ring
      rw [hcalc, hΔ, sub_self, zero_div])
    have hsum : u₁ + u₂ = -(qP.eval s / pP.eval s) := by
      simp only [u₁, u₂]; field_simp [hps_ne]; ring
    have him_sum : 0 ≤ (-(qP.eval s / pP.eval s)).im := by
      rw [← hsum, Complex.add_im]; linarith
    rw [Complex.neg_im] at him_sum
    linarith

/-! ### 4. Pinning arbitrary disjoint sets of variables to `0` and `1` -/

/-- Pin all variables in `S₀` to `0` and all variables in `S₁` to `1`, leaving variables outside
`S₀ ∪ S₁`. -/
def pinMA {α : Type*} [DecidableEq α] (S₀ S₁ : Finset α) (c : Finset α → ℂ) :
    Finset {i : α // i ∉ S₀ ∪ S₁} → ℂ :=
  fun T ↦ c (S₁ ∪ T.map ⟨Subtype.val, Subtype.val_injective⟩)

/-- Helper: nonnegative real multiaffine sum evaluated at `1` is nonzero whenever some surviving
term is strictly positive. -/
lemma evalMA_ones_ne_zero_of_pos {α : Type*} [Fintype α] [DecidableEq α]
    {c : Finset α → ℂ} (hnn : NonnegRealMA c) {S₀ : Finset α} (hpos : 0 < (c S₀).re) :
    evalMA c (fun _ ↦ 1) ≠ 0 := by
  intro hzero
  have hre : (evalMA c (fun _ ↦ 1)).re = 0 := by rw [hzero]; simp
  have hsum : (evalMA c (fun _ ↦ 1)).re = ∑ S : Finset α, (c S).re := by
    simp [evalMA, Complex.re_sum]
  rw [hsum] at hre
  have hall : ∀ S : Finset α, 0 ≤ (c S).re := fun S ↦ by
    obtain ⟨r, hr, hcr⟩ := hnn S
    rw [hcr]; simpa using hr
  have hle : (c S₀).re ≤ ∑ S : Finset α, (c S).re :=
    Finset.single_le_sum (fun S _ ↦ hall S) (Finset.mem_univ S₀)
  linarith

/-- Induction lemma: pinning a set `S₀` of variables to `0` preserves `HStable` when `c` has
nonnegative real coefficients and some subset disjoint from `S₀` has strictly positive weight. -/
lemma hstable_pinZero_aux : ∀ (n : ℕ) {α : Type*} [Fintype α] [DecidableEq α] (S₀ : Finset α),
    S₀.card = n →
    ∀ {d : ℕ} {c : Finset α → ℂ}, HomogMA d c → HStable c → NonnegRealMA c →
      (∃ U : Finset α, Disjoint U S₀ ∧ 0 < (c U).re) →
      HStable (pinMA S₀ ∅ c)
  | 0, α, _, _, S₀, hcard, d, c, _, hc_st, _, _ => by
    have hS0 : S₀ = ∅ := Finset.card_eq_zero.mp hcard
    subst hS0
    let e : α ≃ {i : α // i ∉ (∅ : Finset α) ∪ ∅} :=
      { toFun := fun i ↦ ⟨i, by simp⟩
        invFun := fun x ↦ x.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hre : pinMA ∅ ∅ c = reindexMA e c := by
      ext T
      simp only [pinMA, reindexMA, Finset.empty_union, e]
      rfl
    rw [hre]
    exact hstable_reindexMA e hc_st
  | n + 1, α, _, _, S₀, hcard, d, c, hc_hom, hc_st, hnn, ⟨U, hU_disj, hU_pos⟩ => by
    obtain ⟨a, haS₀⟩ := Finset.card_pos.mp (by omega : 0 < S₀.card)
    let s : Finset α := S₀.erase a
    have ha : a ∉ s := Finset.notMem_erase a S₀
    have hS₀_eq : S₀ = insert a s := (Finset.insert_erase haS₀).symm
    have hscard : s.card = n := by
      change (S₀.erase a).card = n
      have := Finset.card_erase_add_one haS₀
      omega
    rw [hS₀_eq] at hU_disj ⊢
    have haU : a ∉ U := Finset.disjoint_right.mp hU_disj (Finset.mem_insert_self a s)
    have hU_disj_s : Disjoint U s :=
      Finset.disjoint_of_subset_right (Finset.subset_insert a s) hU_disj
    -- First pin `a` to `0` using `coeffZero` via `Option {i // i ≠ a} ≃ α`
    let e₁ : α ≃ Option {i : α // i ≠ a} :=
      { toFun := fun i ↦ if h : i = a then none else some ⟨i, h⟩
        invFun := Option.elim' a Subtype.val
        left_inv := fun i ↦ by by_cases h : i = a <;> simp [h]
        right_inv := fun x ↦ by
          cases x with
          | none => simp
          | some y => simp [y.2] }
    let c' : Finset {i : α // i ≠ a} → ℂ := coeffZero (reindexMA e₁ c)
    have hc'_hom : HomogMA d c' := homogMA_coeffZero (homogMA_reindexMA e₁ hc_hom)
    have hc'_nn : NonnegRealMA c' := fun _ ↦ hnn _
    have hc'_eval : ∀ T : Finset {i : α // i ≠ a},
        c' T = c (T.map ⟨Subtype.val, Subtype.val_injective⟩) := by
      intro T
      simp only [c', coeffZero, reindexMA]
      congr 1
      ext x
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Equiv.toEmbedding_apply,
        Option.elim'_some, e₁, Equiv.coe_fn_symm_mk, exists_exists_and_eq_and]
    let U' : Finset {i : α // i ≠ a} := U.subtype (· ≠ a)
    have hU'_map : U'.map ⟨Subtype.val, Subtype.val_injective⟩ = U := by
      ext x
      simp only [U', Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, fun h ↦ haU (h ▸ hx)⟩, hx, rfl⟩⟩
    have hU'_pos : 0 < (c' U').re := by rw [hc'_eval, hU'_map]; exact hU_pos
    have hc'_1 : evalMA c' (fun _ ↦ 1) ≠ 0 := evalMA_ones_ne_zero_of_pos hc'_nn hU'_pos
    have hc'_st : HStable c' := hstable_coeffZero (homogMA_reindexMA e₁ hc_hom)
      (hstable_reindexMA e₁ hc_st) hc'_1
    -- Now apply IH on `s'` inside `{i : α // i ≠ a}`
    let s' : Finset {i : α // i ≠ a} := s.subtype (· ≠ a)
    have hs'_card : s'.card = n := by
      have hmap : s'.map ⟨Subtype.val, Subtype.val_injective⟩ = s := by
        ext x
        simp only [s', Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, fun h ↦ ha (h ▸ hx)⟩, hx, rfl⟩⟩
      rw [← hscard, ← hmap, Finset.card_map]
    have hU'_disj : Disjoint U' s' := by
      rw [Finset.disjoint_left]
      intro x hxU hxs
      exact Finset.disjoint_left.mp hU_disj_s (Finset.mem_subtype.mp hxU)
        (Finset.mem_subtype.mp hxs)
    have hstep := hstable_pinZero_aux n s' hs'_card hc'_hom hc'_st hc'_nn ⟨U', hU'_disj, hU'_pos⟩
    -- Reindex `{x : {i // i ≠ a} // x ∉ s' ∪ ∅}` to `{i : α // i ∉ insert a s ∪ ∅}`
    let e₂ : {x : {i : α // i ≠ a} // x ∉ s' ∪ ∅} ≃ {i : α // i ∉ insert a s ∪ ∅} :=
      { toFun := fun x ↦ ⟨x.1.1, by
          simp only [Finset.union_empty, Finset.mem_insert, not_or]
          refine ⟨x.1.2, fun hs ↦ x.2 ?_⟩
          simp [s', hs]⟩
        invFun := fun y ↦ ⟨⟨y.1, fun h ↦ y.2 (by simp [h])⟩, by
          simp only [Finset.union_empty, s', Finset.mem_subtype]
          exact fun hs ↦ y.2 (by simp [hs])⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have heq : pinMA (insert a s) ∅ c = reindexMA e₂ (pinMA s' ∅ c') := by
      ext T
      simp only [pinMA, reindexMA, Finset.empty_union, hc'_eval]
      congr 1
      ext x
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Equiv.toEmbedding_apply, e₂,
        Equiv.coe_fn_symm_mk, exists_exists_and_eq_and]
    rw [heq]
    exact hstable_reindexMA e₂ hstep

lemma hstable_pinZero {α : Type*} [Fintype α] [DecidableEq α] (S₀ : Finset α)
    {d : ℕ} {c : Finset α → ℂ} (hc_hom : HomogMA d c) (hc_st : HStable c) (hnn : NonnegRealMA c)
    (hpos : ∃ U : Finset α, Disjoint U S₀ ∧ 0 < (c U).re) :
    HStable (pinMA S₀ ∅ c) :=
  hstable_pinZero_aux S₀.card S₀ rfl hc_hom hc_st hnn hpos

/-- Induction lemma: pinning a set `S₁` of variables to `1` preserves `HStable` when `c` has
nonnegative real coefficients and some superset of `S₁` has strictly positive weight. -/
lemma hstable_pinOne_aux : ∀ (n : ℕ) {α : Type*} [Fintype α] [DecidableEq α] (S₁ : Finset α),
    S₁.card = n →
    ∀ {d : ℕ} {c : Finset α → ℂ}, HomogMA d c → HStable c → NonnegRealMA c →
      (∃ U : Finset α, S₁ ⊆ U ∧ 0 < (c U).re) →
      HStable (pinMA ∅ S₁ c)
  | 0, α, _, _, S₁, hcard, d, c, _, hc_st, _, _ => by
    have hS1 : S₁ = ∅ := Finset.card_eq_zero.mp hcard
    subst hS1
    let e : α ≃ {i : α // i ∉ (∅ : Finset α) ∪ ∅} :=
      { toFun := fun i ↦ ⟨i, by simp⟩
        invFun := fun x ↦ x.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hre : pinMA ∅ ∅ c = reindexMA e c := by
      ext T; simp only [pinMA, reindexMA, Finset.empty_union, e]; rfl
    rw [hre]
    exact hstable_reindexMA e hc_st
  | n + 1, α, _, _, S₁, hcard, d, c, hc_hom, hc_st, hnn, ⟨U, hU_sub, hU_pos⟩ => by
    obtain ⟨a, haS₁⟩ := Finset.card_pos.mp (by omega : 0 < S₁.card)
    let s : Finset α := S₁.erase a
    have ha : a ∉ s := Finset.notMem_erase a S₁
    have hS₁_eq : S₁ = insert a s := (Finset.insert_erase haS₁).symm
    have hscard : s.card = n := by
      change (S₁.erase a).card = n
      have := Finset.card_erase_add_one haS₁
      omega
    rw [hS₁_eq] at hU_sub ⊢
    have haU : a ∈ U := hU_sub (Finset.mem_insert_self a s)
    let e₁ : α ≃ Option {i : α // i ≠ a} :=
      { toFun := fun i ↦ if h : i = a then none else some ⟨i, h⟩
        invFun := Option.elim' a Subtype.val
        left_inv := fun i ↦ by by_cases h : i = a <;> simp [h]
        right_inv := fun x ↦ by
          cases x with
          | none => simp
          | some y => simp [y.2] }
    let c' : Finset {i : α // i ≠ a} → ℂ := coeffOne (reindexMA e₁ c)
    have hc'_hom : HomogMA (d - 1) c' := homogMA_coeffOne (homogMA_reindexMA e₁ hc_hom)
    have hc'_nn : NonnegRealMA c' := fun _ ↦ hnn _
    have hc'_eval : ∀ T : Finset {i : α // i ≠ a},
        c' T = c (insert a (T.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
      intro T
      simp only [c', coeffOne, reindexMA]
      congr 1
      ext x
      simp only [Finset.mem_map, Finset.mem_insert, Function.Embedding.coeFn_mk,
        Equiv.toEmbedding_apply, e₁, Equiv.coe_fn_symm_mk]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases hy with rfl | ⟨z, hz, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨z, hz, rfl⟩
      · rintro (rfl | ⟨z, hz, rfl⟩)
        · exact ⟨none, Or.inl rfl, rfl⟩
        · exact ⟨some z, Or.inr ⟨z, hz, rfl⟩, rfl⟩
    let U' : Finset {i : α // i ≠ a} := (U.erase a).subtype (· ≠ a)
    have hU'_map : insert a (U'.map ⟨Subtype.val, Subtype.val_injective⟩) = U := by
      ext x
      simp only [U', Finset.mem_insert, Finset.mem_map, Finset.mem_subtype, Finset.mem_erase,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact haU
        · exact hy.2
      · intro hx
        by_cases hxa : x = a
        · exact Or.inl hxa
        · exact Or.inr ⟨⟨x, hxa⟩, ⟨hxa, hx⟩, rfl⟩
    have hU'_pos : 0 < (c' U').re := by rw [hc'_eval, hU'_map]; exact hU_pos
    have hc'_1 : evalMA c' (fun _ ↦ 1) ≠ 0 := evalMA_ones_ne_zero_of_pos hc'_nn hU'_pos
    have hc'_st : HStable c' := hstable_coeffOne (homogMA_reindexMA e₁ hc_hom)
      (hstable_reindexMA e₁ hc_st) hc'_1
    let s' : Finset {i : α // i ≠ a} := s.subtype (· ≠ a)
    have hs'_card : s'.card = n := by
      have hmap : s'.map ⟨Subtype.val, Subtype.val_injective⟩ = s := by
        ext x
        simp only [s', Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, fun h ↦ ha (h ▸ hx)⟩, hx, rfl⟩⟩
      rw [← hscard, ← hmap, Finset.card_map]
    have hs'_sub : s' ⊆ U' := by
      intro x hx
      have hxs : x.1 ∈ s := Finset.mem_subtype.mp hx
      have hxU : x.1 ∈ U := hU_sub (Finset.mem_insert_of_mem hxs)
      exact Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨x.2, hxU⟩)
    have hstep := hstable_pinOne_aux n s' hs'_card hc'_hom hc'_st hc'_nn ⟨U', hs'_sub, hU'_pos⟩
    let e₂ : {x : {i : α // i ≠ a} // x ∉ ∅ ∪ s'} ≃ {i : α // i ∉ ∅ ∪ insert a s} :=
      { toFun := fun x ↦ ⟨x.1.1, by
          simp only [Finset.empty_union, Finset.mem_insert, not_or]
          refine ⟨x.1.2, fun hs ↦ x.2 ?_⟩
          simp [s', hs]⟩
        invFun := fun y ↦ ⟨⟨y.1, fun h ↦ y.2 (by simp [h])⟩, by
          simp only [Finset.empty_union, s', Finset.mem_subtype]
          exact fun hs ↦ y.2 (by simp [hs])⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have heq : pinMA ∅ (insert a s) c = reindexMA e₂ (pinMA ∅ s' c') := by
      ext T
      simp only [pinMA, reindexMA, hc'_eval]
      congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
        Equiv.toEmbedding_apply, e₂, Equiv.coe_fn_symm_mk, s', Finset.mem_subtype,
        exists_exists_and_eq_and]
      constructor
      · rintro ((rfl | hxs) | ⟨y, hy, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨x, fun h ↦ ha (h ▸ hxs)⟩, Or.inl hxs, rfl⟩
        · exact Or.inr ⟨⟨y.1, fun h ↦ y.2 (by simp [h])⟩, Or.inr ⟨y, hy, rfl⟩, rfl⟩
      · rintro (rfl | ⟨z, (hzs | ⟨y, hy, hyz⟩), rfl⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr hzs)
        · exact Or.inr ⟨y, hy, congrArg Subtype.val hyz⟩
    rw [heq]
    exact hstable_reindexMA e₂ hstep

lemma hstable_pinOne {α : Type*} [Fintype α] [DecidableEq α] (S₁ : Finset α)
    {d : ℕ} {c : Finset α → ℂ} (hc_hom : HomogMA d c) (hc_st : HStable c) (hnn : NonnegRealMA c)
    (hpos : ∃ U : Finset α, S₁ ⊆ U ∧ 0 < (c U).re) :
    HStable (pinMA ∅ S₁ c) :=
  hstable_pinOne_aux S₁.card S₁ rfl hc_hom hc_st hnn hpos

/-- Pinning both `S₀` (to `0`) and `S₁` (to `1`) for disjoint `S₀, S₁` preserves `HStable`. -/
theorem hstable_pinMA {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ} {c : Finset α → ℂ}
    {S₀ S₁ : Finset α} (hdisj : Disjoint S₀ S₁)
    (hc_hom : HomogMA d c) (hc_st : HStable c) (hnn : NonnegRealMA c)
    (hpos : ∃ U : Finset α, Disjoint U S₀ ∧ S₁ ⊆ U ∧ 0 < (c U).re) :
    HStable (pinMA S₀ S₁ c) := by
  obtain ⟨U, hU0, hU1, hUpos⟩ := hpos
  -- First pin `S₀` to `0`
  have hst0 : HStable (pinMA S₀ ∅ c) := hstable_pinZero S₀ hc_hom hc_st hnn ⟨U, hU0, hUpos⟩
  have hhom0 : HomogMA d (pinMA S₀ ∅ c) := by
    intro T hT
    have := hc_hom (∅ ∪ T.map ⟨Subtype.val, Subtype.val_injective⟩) hT
    simpa using this
  have hnn0 : NonnegRealMA (pinMA S₀ ∅ c) := fun T ↦ hnn _
  -- Next pin `S₁'` to `1` inside `{i : α // i ∉ S₀ ∪ ∅}`
  let S₁' : Finset {i : α // i ∉ S₀ ∪ ∅} := S₁.subtype (· ∉ S₀ ∪ ∅)
  let U' : Finset {i : α // i ∉ S₀ ∪ ∅} := U.subtype (· ∉ S₀ ∪ ∅)
  have hS₁'_sub : S₁' ⊆ U' := fun x hx ↦
    Finset.mem_subtype.mpr (hU1 (Finset.mem_subtype.mp hx))
  have hU'_pos : 0 < (pinMA S₀ ∅ c U').re := by
    have hmap : ∅ ∪ U'.map ⟨Subtype.val, Subtype.val_injective⟩ = U := by
      ext x
      simp only [U', Finset.empty_union, Finset.mem_map, Finset.mem_subtype,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦
        ⟨⟨x, by simpa using Finset.disjoint_left.mp hU0 hx⟩, hx, rfl⟩⟩
    simpa [pinMA, hmap] using hUpos
  have hst1 : HStable (pinMA ∅ S₁' (pinMA S₀ ∅ c)) :=
    hstable_pinOne S₁' hhom0 hst0 hnn0 ⟨U', hS₁'_sub, hU'_pos⟩
  let e : {x : {i : α // i ∉ S₀ ∪ ∅} // x ∉ ∅ ∪ S₁'} ≃ {i : α // i ∉ S₀ ∪ S₁} :=
    { toFun := fun x ↦ ⟨x.1.1, by
        simp only [Finset.mem_union, not_or]
        refine ⟨by simpa using x.1.2, fun h1 ↦ x.2 ?_⟩
        simp [S₁', h1]⟩
      invFun := fun y ↦ ⟨⟨y.1, by
        simp only [Finset.union_empty]
        exact fun h0 ↦ y.2 (Finset.mem_union_left S₁ h0)⟩, by
        simp only [Finset.empty_union, S₁', Finset.mem_subtype]
        exact fun h1 ↦ y.2 (Finset.mem_union_right S₀ h1)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have heq : pinMA S₀ S₁ c = reindexMA e (pinMA ∅ S₁' (pinMA S₀ ∅ c)) := by
    ext T
    simp only [pinMA, reindexMA, Finset.empty_union]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
      Equiv.toEmbedding_apply, e, Equiv.coe_fn_symm_mk, S₁', Finset.mem_subtype]
    constructor
    · rintro (hx1 | ⟨y, hy, rfl⟩)
      · exact ⟨⟨x, by simpa using Finset.disjoint_right.mp hdisj hx1⟩, Or.inl hx1, rfl⟩
      · exact ⟨⟨y.1, by simpa using fun h0 ↦ y.2 (Finset.mem_union_left S₁ h0)⟩,
          Or.inr ⟨⟨⟨y.1, by simpa using fun h0 ↦ y.2 (Finset.mem_union_left S₁ h0)⟩, by
            simp only [Finset.empty_union, Finset.mem_subtype]
            exact fun h1 ↦ y.2 (Finset.mem_union_right S₀ h1)⟩, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨z, (hz1 | ⟨_, ⟨y, hy, rfl⟩, rfl⟩), rfl⟩
      · exact Or.inl hz1
      · exact Or.inr ⟨y, hy, rfl⟩
  rw [heq]
  exact hstable_reindexMA e hst1

/-! ### 5. Matrix symbols and closure under matrix multiplication -/

/-- Hamming weight of a spin-1/2 strand configuration `σ : ι → Bool`. -/
def wt {ι : Type*} [Fintype ι] (σ : ι → Bool) : ℕ :=
  (Finset.univ.filter fun k ↦ σ k = true).card

/-- A matrix preserves Hamming weight if every nonzero entry connects equal-weight configs. -/
def PreservesWt {ι : Type*} [Fintype ι] (M : Matrix (ι → Bool) (ι → Bool) ℝ) : Prop :=
  ∀ σ τ, M σ τ ≠ 0 → wt σ = wt τ

/-- Entrywise nonnegativity of a real matrix. -/
def EntryNonneg {α : Type*} (M : Matrix α α ℝ) : Prop :=
  ∀ i j, 0 ≤ M i j

/-- Strict positivity of the diagonal of a real matrix. -/
def DiagPos {α : Type*} (M : Matrix α α ℝ) : Prop :=
  ∀ i, 0 < M i i

/-- Multiaffine symbol of a real matrix on spin-1/2 strand configurations `ι → Bool`.
For `S : Finset (ι ⊕ ι)`, `Sum.inl k ∈ S` encodes `σ k = true` (`x k`) and `Sum.inr k ∈ S` encodes
`τ k = false` (`u k`). -/
def matSymbol {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (ι → Bool) (ι → Bool) ℝ) : Finset (ι ⊕ ι) → ℂ :=
  fun S ↦ (M (fun k ↦ decide (Sum.inl k ∈ S)) (fun k ↦ decide (Sum.inr k ∉ S)) : ℂ)

lemma matSymbol_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix (ι → Bool) (ι → Bool) ℝ} (hnn : EntryNonneg M) :
    NonnegRealMA (matSymbol M) :=
  fun _ ↦ ⟨_, hnn _ _, rfl⟩

lemma matSymbol_homog {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix (ι → Bool) (ι → Bool) ℝ} (hwt : PreservesWt M) :
    HomogMA (Fintype.card ι) (matSymbol M) := by
  intro S hS
  have hne : M (fun k ↦ decide (Sum.inl k ∈ S)) (fun k ↦ decide (Sum.inr k ∉ S)) ≠ 0 := by
    intro h; exact hS (by rw [matSymbol, h]; simp)
  have heq := hwt _ _ hne
  set S₁ := S.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective)
  set S₂ := S.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective)
  have hS_eq : S = S₁.disjSum S₂ := (finsetSumEquiv.left_inv S).symm
  have h1 : wt (fun k ↦ decide (Sum.inl k ∈ S)) = S₁.card := by
    unfold wt
    congr 1; ext k; simp [S₁]
  have h2 : wt (fun k ↦ decide (Sum.inr k ∉ S)) = Fintype.card ι - S₂.card := by
    unfold wt
    have hcomp : (Finset.univ.filter fun k ↦ decide (Sum.inr k ∉ S) = true) = S₂ᶜ := by
      ext k; simp [S₂]
    rw [hcomp, Finset.card_compl]
  rw [hS_eq, Finset.card_disjSum, ← h1, heq, h2]
  have hle : S₂.card ≤ Fintype.card ι := Finset.card_le_univ S₂
  omega

/-- Bijection between `(ι → Bool) × (ι → Bool)` and `Finset (ι ⊕ ι)`. -/
def cfgPairEquivFinset {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (ι → Bool) × (ι → Bool) ≃ Finset (ι ⊕ ι) where
  toFun p :=
    (Finset.univ.filter fun k ↦ p.1 k = true).disjSum
      (Finset.univ.filter fun k ↦ p.2 k = false)
  invFun S := (fun k ↦ decide (Sum.inl k ∈ S), fun k ↦ decide (Sum.inr k ∉ S))
  left_inv p := by
    ext k <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]
  right_inv S := by
    ext x
    cases x with
    | inl k => simp [Finset.inl_mem_disjSum]
    | inr k => simp [Finset.inr_mem_disjSum]

lemma evalMA_matSymbol {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (ι → Bool) (ι → Bool) ℝ) (x u : ι → ℂ) :
    evalMA (matSymbol M) (Sum.elim x u) =
      ∑ σ : ι → Bool, ∑ τ : ι → Bool, (M σ τ : ℂ) *
        (∏ k : ι, if σ k then x k else 1) * (∏ k : ι, if τ k then 1 else u k) := by
  unfold evalMA matSymbol
  rw [← Fintype.sum_prod_type' (f := fun σ τ ↦ (M σ τ : ℂ) *
    (∏ k : ι, if σ k then x k else 1) * (∏ k : ι, if τ k then 1 else u k))]
  refine Fintype.sum_equiv cfgPairEquivFinset.symm _ _ fun S ↦ ?_
  set σ : ι → Bool := fun k ↦ decide (Sum.inl k ∈ S)
  set τ : ι → Bool := fun k ↦ decide (Sum.inr k ∉ S)
  have hS : S = (Finset.univ.filter fun k ↦ σ k = true).disjSum
      (Finset.univ.filter fun k ↦ τ k = false) :=
    (cfgPairEquivFinset.right_inv S).symm
  have hprod : ∏ a ∈ S, Sum.elim x u a =
      (∏ k : ι, if σ k then x k else 1) * (∏ k : ι, if τ k then 1 else u k) := by
    conv_lhs => rw [hS]
    rw [Finset.prod_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr]
    congr 1
    · rw [Finset.prod_filter]
    · rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      cases τ k <;> simp
  simp only [cfgPairEquivFinset, Equiv.coe_fn_symm_mk]
  rw [hprod, ← mul_assoc]
  rfl

/-- Partial contraction of `M₁` and `M₂` along a subset `K : Finset ι` of already-contracted wires.
The remaining variables are `Sum.inl (Sum.inl k)` (`x_k`), `Sum.inl (Sum.inr k)` (`u_k`),
`Sum.inr (Sum.inl k)` (`v_k` for `k ∉ K`), and `Sum.inr (Sum.inr k)` (`y_k` for `k ∉ K`). -/
def partialMulSym {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M₁ M₂ : Matrix (ι → Bool) (ι → Bool) ℝ) (K : Finset ι) :
    Finset ((ι ⊕ ι) ⊕ ({k : ι // k ∉ K} ⊕ {k : ι // k ∉ K})) → ℂ :=
  fun S ↦
    let σ : ι → Bool := fun k ↦ decide (Sum.inl (Sum.inl k) ∈ S)
    let τ : ι → Bool := fun k ↦ decide (Sum.inl (Sum.inr k) ∉ S)
    ∑ ρK : K → Bool,
      let ρ₁ : ι → Bool := fun k ↦
        if hk : k ∈ K then ρK ⟨k, hk⟩ else decide (Sum.inr (Sum.inl ⟨k, hk⟩) ∉ S)
      let ρ₂ : ι → Bool := fun k ↦
        if hk : k ∈ K then ρK ⟨k, hk⟩ else decide (Sum.inr (Sum.inr ⟨k, hk⟩) ∈ S)
      (M₁ σ ρ₁ * M₂ ρ₂ τ : ℂ)

lemma partialMulSym_homog {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₁ M₂ : Matrix (ι → Bool) (ι → Bool) ℝ} (hwt₁ : PreservesWt M₁) (hwt₂ : PreservesWt M₂)
    (K : Finset ι) :
    HomogMA (2 * Fintype.card ι - K.card) (partialMulSym M₁ M₂ K) := by
  intro S hS
  unfold partialMulSym at hS
  obtain ⟨ρK, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
  set σ : ι → Bool := fun k ↦ decide (Sum.inl (Sum.inl k) ∈ S)
  set τ : ι → Bool := fun k ↦ decide (Sum.inl (Sum.inr k) ∉ S)
  set ρ₁ : ι → Bool := fun k ↦
    if hk : k ∈ K then ρK ⟨k, hk⟩ else decide (Sum.inr (Sum.inl ⟨k, hk⟩) ∉ S)
  set ρ₂ : ι → Bool := fun k ↦
    if hk : k ∈ K then ρK ⟨k, hk⟩ else decide (Sum.inr (Sum.inr ⟨k, hk⟩) ∈ S)
  have h1 : M₁ σ ρ₁ ≠ 0 := by
    intro h; apply hterm; simp [h]
  have h2 : M₂ ρ₂ τ ≠ 0 := by
    intro h; apply hterm; simp [h]
  have hw1 : wt σ = wt ρ₁ := hwt₁ σ ρ₁ h1
  have hw2 : wt ρ₂ = wt τ := hwt₂ ρ₂ τ h2
  -- Split `S` into its 4 disjoint components
  let A₁ := Finset.univ.filter fun k : ι ↦ Sum.inl (Sum.inl k) ∈ S
  let A₂ := Finset.univ.filter fun k : ι ↦ Sum.inl (Sum.inr k) ∈ S
  let B₁ := Finset.univ.filter fun k : {k : ι // k ∉ K} ↦ Sum.inr (Sum.inl k) ∈ S
  let B₂ := Finset.univ.filter fun k : {k : ι // k ∉ K} ↦ Sum.inr (Sum.inr k) ∈ S
  have hcardS : S.card = A₁.card + A₂.card + B₁.card + B₂.card := by
    have hsplit : S = (A₁.disjSum A₂).disjSum (B₁.disjSum B₂) := by
      ext x
      rcases x with (k | k) | (k | k) <;>
        simp [A₁, A₂, B₁, B₂, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]
    rw [hsplit, Finset.card_disjSum, Finset.card_disjSum, Finset.card_disjSum]
    ring
  have hA₁ : A₁.card = wt σ := by
    unfold wt; congr 1
  have hA₂ : A₂.card + wt τ = Fintype.card ι := by
    have : A₂ = (Finset.univ.filter fun k : ι ↦ τ k = true)ᶜ := by
      ext k; simp [A₂, τ]
    rw [this, wt, Finset.card_compl]
    have hle := Finset.card_le_univ (Finset.univ.filter fun k : ι ↦ τ k = true)
    omega
  -- Split `wt ρ₁` and `wt ρ₂` into `K` and `Kᶜ`
  let wK := (Finset.univ.filter fun k : K ↦ ρK k = true).card
  have hρ₁ : wt ρ₁ + B₁.card = wK + (Fintype.card ι - K.card) := by
    have hsplit : wt ρ₁ = wK + (Finset.univ.filter fun k : {k : ι // k ∉ K} ↦
        Sum.inr (Sum.inl k) ∉ S).card := by
      unfold wt wK
      rw [← Finset.card_filter_add_card_filter_not (p := fun k : ι ↦ k ∈ K)]
      congr 1
      · refine Finset.card_bij (fun k hk ↦ ⟨k, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_
        · intro k hk
          have hk1 := Finset.mem_filter.mp hk
          have hk2 := (Finset.mem_filter.mp hk1.1).2
          simp only [ρ₁, hk1.2, ↓reduceDIte, decide_eq_true_eq] at hk2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk2⟩
        · intro k₁ _ k₂ _ heq; exact congrArg Subtype.val heq
        · intro ⟨k, hk⟩ hmem
          have h := (Finset.mem_filter.mp hmem).2
          refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hk⟩, rfl⟩
          simp [ρ₁, hk, h]
      · refine Finset.card_bij (fun k hk ↦ ⟨k, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_
        · intro k hk
          have hk1 := Finset.mem_filter.mp hk
          have hk2 := (Finset.mem_filter.mp hk1.1).2
          simp only [ρ₁, hk1.2, ↓reduceDIte, decide_eq_true_eq] at hk2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk2⟩
        · intro k₁ _ k₂ _ heq; exact congrArg Subtype.val heq
        · intro ⟨k, hk⟩ hmem
          have h := (Finset.mem_filter.mp hmem).2
          refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hk⟩, rfl⟩
          simp [ρ₁, hk, h]
    have hB₁_comp : (Finset.univ.filter fun k : {k : ι // k ∉ K} ↦ Sum.inr (Sum.inl k) ∉ S).card +
        B₁.card = Fintype.card {k : ι // k ∉ K} := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset {k : ι // k ∉ K}))
        (p := fun k ↦ Sum.inr (Sum.inl k) ∈ S)
      simp only [Finset.card_univ] at h
      unfold B₁
      omega
    have hcardKc : Fintype.card {k : ι // k ∉ K} = Fintype.card ι - K.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    omega
  have hρ₂ : wt ρ₂ = wK + B₂.card := by
    unfold wt wK B₂
    rw [← Finset.card_filter_add_card_filter_not (p := fun k : ι ↦ k ∈ K)]
    congr 1
    · refine Finset.card_bij (fun k hk ↦ ⟨k, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_
      · intro k hk
        have hk1 := Finset.mem_filter.mp hk
        have hk2 := (Finset.mem_filter.mp hk1.1).2
        simp only [ρ₂, hk1.2, ↓reduceDIte, decide_eq_true_eq] at hk2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk2⟩
      · intro k₁ _ k₂ _ heq; exact congrArg Subtype.val heq
      · intro ⟨k, hk⟩ hmem
        have h := (Finset.mem_filter.mp hmem).2
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hk⟩, rfl⟩
        simp [ρ₂, hk, h]
    · refine Finset.card_bij (fun k hk ↦ ⟨k, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_
      · intro k hk
        have hk1 := Finset.mem_filter.mp hk
        have hk2 := (Finset.mem_filter.mp hk1.1).2
        simp only [ρ₂, hk1.2, ↓reduceDIte, decide_eq_true_eq] at hk2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk2⟩
      · intro k₁ _ k₂ _ heq; exact congrArg Subtype.val heq
      · intro ⟨k, hk⟩ hmem
        have h := (Finset.mem_filter.mp hmem).2
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hk⟩, rfl⟩
        simp [ρ₂, hk, h]
  have hKle : K.card ≤ Fintype.card ι := Finset.card_le_univ K
  omega

lemma partialMulSym_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₁ M₂ : Matrix (ι → Bool) (ι → Bool) ℝ} (hnn₁ : EntryNonneg M₁) (hnn₂ : EntryNonneg M₂)
    (K : Finset ι) :
    NonnegRealMA (partialMulSym M₁ M₂ K) := by
  intro S
  refine ⟨∑ ρK : K → Bool,
    M₁ (fun k ↦ decide (Sum.inl (Sum.inl k) ∈ S))
       (fun k ↦ if hk : k ∈ K then ρK ⟨k, hk⟩ else decide (Sum.inr (Sum.inl ⟨k, hk⟩) ∉ S)) *
    M₂ (fun k ↦ if hk : k ∈ K then ρK ⟨k, hk⟩ else decide (Sum.inr (Sum.inr ⟨k, hk⟩) ∈ S))
       (fun k ↦ decide (Sum.inl (Sum.inr k) ∉ S)),
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hnn₁ _ _) (hnn₂ _ _), ?_⟩
  simp [partialMulSym]

lemma partialMulSym_ones_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₁ M₂ : Matrix (ι → Bool) (ι → Bool) ℝ}
    (hnn₁ : EntryNonneg M₁) (hnn₂ : EntryNonneg M₂)
    (hd₁ : DiagPos M₁) (hd₂ : DiagPos M₂) (K : Finset ι) :
    evalMA (partialMulSym M₁ M₂ K) (fun _ ↦ 1) ≠ 0 := by
  classical
  -- Choose `S₀` with `σ = τ = ρ₁ = ρ₂ = fun _ ↦ false`
  let S₀ : Finset ((ι ⊕ ι) ⊕ ({k : ι // k ∉ K} ⊕ {k : ι // k ∉ K})) :=
    Finset.univ.filter fun x ↦
      match x with
      | Sum.inl (Sum.inr _) => True
      | Sum.inr (Sum.inl _) => True
      | _ => False
  refine evalMA_ones_ne_zero_of_pos (partialMulSym_nonneg hnn₁ hnn₂ K) (S₀ := S₀) ?_
  have hre : (partialMulSym M₁ M₂ K S₀).re =
      ∑ ρK : K → Bool,
        M₁ (fun _ ↦ false) (fun k ↦ if hk : k ∈ K then ρK ⟨k, hk⟩ else false) *
        M₂ (fun k ↦ if hk : k ∈ K then ρK ⟨k, hk⟩ else false) (fun _ ↦ false) := by
    simp only [partialMulSym, Complex.re_sum]
    refine Finset.sum_congr rfl fun ρK _ ↦ ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    congr 1
    · congr 1
      · ext k; simp [S₀]
      · ext k; by_cases hk : k ∈ K <;> simp [S₀, hk]
    · congr 1
      · ext k; by_cases hk : k ∈ K <;> simp [S₀, hk]
      · ext k; simp [S₀]
  rw [hre]
  have hterm : 0 < M₁ (fun _ ↦ false) (fun _ ↦ false) * M₂ (fun _ ↦ false) (fun _ ↦ false) :=
    mul_pos (hd₁ _) (hd₂ _)
  have hle : M₁ (fun _ ↦ false) (fun _ ↦ false) * M₂ (fun _ ↦ false) (fun _ ↦ false) ≤
      ∑ ρK : K → Bool,
        M₁ (fun _ ↦ false) (fun k ↦ if hk : k ∈ K then ρK ⟨k, hk⟩ else false) *
        M₂ (fun k ↦ if hk : k ∈ K then ρK ⟨k, hk⟩ else false) (fun _ ↦ false) := by
    have h := Finset.single_le_sum (f := fun ρK : K → Bool ↦
      M₁ (fun _ ↦ false) (fun k ↦ if hk : k ∈ K then ρK ⟨k, hk⟩ else false) *
      M₂ (fun k ↦ if hk : k ∈ K then ρK ⟨k, hk⟩ else false) (fun _ ↦ false))
      (fun _ _ ↦ mul_nonneg (hnn₁ _ _) (hnn₂ _ _)) (Finset.mem_univ (fun _ : K ↦ false))
    simpa using h
  linarith

/-- Induction over `K : Finset ι`: every partial wire contraction of two `HStable` matrices is
`HStable`. -/
lemma hstable_partialMulSym {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₁ M₂ : Matrix (ι → Bool) (ι → Bool) ℝ}
    (hwt₁ : PreservesWt M₁) (hwt₂ : PreservesWt M₂)
    (hnn₁ : EntryNonneg M₁) (hnn₂ : EntryNonneg M₂)
    (hd₁ : DiagPos M₁) (hd₂ : DiagPos M₂)
    (hst₁ : HStable (matSymbol M₁)) (hst₂ : HStable (matSymbol M₂))
    (K : Finset ι) :
    HStable (partialMulSym M₁ M₂ K) := by
  induction K using Finset.induction with
  | empty =>
    -- Identify `partialMulSym M₁ M₂ ∅` with `reindexMA e (tensorMA (matSymbol M₁) (matSymbol M₂))`
    let e : (ι ⊕ ι) ⊕ (ι ⊕ ι) ≃
        (ι ⊕ ι) ⊕ ({k : ι // k ∉ (∅ : Finset ι)} ⊕ {k : ι // k ∉ (∅ : Finset ι)}) :=
      { toFun := fun x ↦ match x with
          | Sum.inl (Sum.inl k) => Sum.inl (Sum.inl k)
          | Sum.inl (Sum.inr k) => Sum.inr (Sum.inl ⟨k, by simp⟩)
          | Sum.inr (Sum.inl k) => Sum.inr (Sum.inr ⟨k, by simp⟩)
          | Sum.inr (Sum.inr k) => Sum.inl (Sum.inr k)
        invFun := fun x ↦ match x with
          | Sum.inl (Sum.inl k) => Sum.inl (Sum.inl k)
          | Sum.inl (Sum.inr k) => Sum.inr (Sum.inr k)
          | Sum.inr (Sum.inl k) => Sum.inl (Sum.inr k.1)
          | Sum.inr (Sum.inr k) => Sum.inr (Sum.inl k.1)
        left_inv := fun x ↦ by rcases x with (k | k) | (k | k) <;> rfl
        right_inv := fun x ↦ by rcases x with (k | k) | (⟨k, _⟩ | ⟨k, _⟩) <;> rfl }
    have heq : partialMulSym M₁ M₂ ∅ = reindexMA e (tensorMA (matSymbol M₁) (matSymbol M₂)) := by
      ext S
      simp only [partialMulSym, reindexMA, tensorMA, matSymbol]
      rw [Fintype.sum_unique]
      congr 1
      · congr 1; congr 1
        · ext k; simp [e]
        · ext k; simp [e]
      · congr 1; congr 1
        · ext k; simp [e]
        · ext k; simp [e]
    rw [heq]
    exact hstable_reindexMA e (hstable_tensorMA hst₁ hst₂)
  | @insert a K ha ih =>
    -- Identify `y_a = Sum.inr (Sum.inr ⟨a, ha⟩)` and `v_a = Sum.inr (Sum.inl ⟨a, ha⟩)`
    -- with `none` and `some none` in `Option (Option α)`!
    let α := (ι ⊕ ι) ⊕ ({k : ι // k ∉ insert a K} ⊕ {k : ι // k ∉ insert a K})
    let β := (ι ⊕ ι) ⊕ ({k : ι // k ∉ K} ⊕ {k : ι // k ∉ K})
    let e : β ≃ Option (Option α) :=
      { toFun := fun x ↦ match x with
          | Sum.inl p => some (some (Sum.inl p))
          | Sum.inr (Sum.inl ⟨k, hk⟩) =>
            if hka : k = a then some none
            else some (some (Sum.inr (Sum.inl ⟨k, by simp [hka, hk]⟩)))
          | Sum.inr (Sum.inr ⟨k, hk⟩) =>
            if hka : k = a then none
            else some (some (Sum.inr (Sum.inr ⟨k, by simp [hka, hk]⟩)))
        invFun := fun x ↦ match x with
          | none => Sum.inr (Sum.inr ⟨a, ha⟩)
          | some none => Sum.inr (Sum.inl ⟨a, ha⟩)
          | some (some (Sum.inl p)) => Sum.inl p
          | some (some (Sum.inr (Sum.inl ⟨k, hk⟩))) =>
            Sum.inr (Sum.inl ⟨k, fun h ↦ hk (Finset.mem_insert_of_mem h)⟩)
          | some (some (Sum.inr (Sum.inr ⟨k, hk⟩))) =>
            Sum.inr (Sum.inr ⟨k, fun h ↦ hk (Finset.mem_insert_of_mem h)⟩)
        left_inv := fun x ↦ by
          rcases x with p | (⟨k, hk⟩ | ⟨k, hk⟩)
          · rfl
          · by_cases hka : k = a
            · subst hka; simp
            · simp [hka]
          · by_cases hka : k = a
            · subst hka; simp
            · simp [hka]
        right_inv := fun x ↦ by
          rcases x with _ | (_ | (p | (⟨k, hk⟩ | ⟨k, hk⟩)))
          · simp
          · simp
          · rfl
          · have hka : k ≠ a := fun h ↦ hk (by simp [h])
            simp [hka]
          · have hka : k ≠ a := fun h ↦ hk (by simp [h])
            simp [hka] }
    have hcp : partialMulSym M₁ M₂ (insert a K) =
        contractPair (reindexMA e (partialMulSym M₁ M₂ K)) := by
      ext S
      -- Split the sum over `(insert a K) → Bool` by the value at `a`: `true` vs `false`
      let eρ : ({x : ι // x ∈ insert a K} → Bool) ≃ Bool × ({x : ι // x ∈ K} → Bool) :=
        { toFun := fun f ↦ (f ⟨a, Finset.mem_insert_self a K⟩,
            fun k ↦ f ⟨k.1, Finset.mem_insert_of_mem k.2⟩)
          invFun := fun p k ↦
            if hk : k.1 = a then p.1
            else p.2 ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left hk⟩
          left_inv := fun f ↦ by
            ext ⟨k, hk⟩
            by_cases hka : k = a
            · subst hka; simp
            · simp [hka]
          right_inv := fun ⟨b, g⟩ ↦ by
            ext
            · simp
            · rename_i k
              have hka : k.1 ≠ a := fun h ↦ ha (h ▸ k.2)
              simp [hka] }
      unfold partialMulSym contractPair coeffZero coeffOne reindexMA
      dsimp only
      rw [Fintype.sum_equiv eρ _ (fun p ↦
        (M₁ (fun k ↦ decide (Sum.inl (Sum.inl k) ∈ S))
            (fun k ↦ if hk : k ∈ insert a K then eρ.symm p ⟨k, hk⟩
              else decide (Sum.inr (Sum.inl ⟨k, hk⟩) ∉ S)) *
         M₂ (fun k ↦ if hk : k ∈ insert a K then eρ.symm p ⟨k, hk⟩
              else decide (Sum.inr (Sum.inr ⟨k, hk⟩) ∈ S))
            (fun k ↦ decide (Sum.inl (Sum.inr k) ∉ S)) : ℂ)) (fun _ ↦ by simp),
        Fintype.sum_prod_type, Fintype.sum_bool]
      congr 1
      · -- `b = true`: `none ∈ S'`, `some none ∉ S'`
        refine Finset.sum_congr rfl fun ρK _ ↦ ?_
        congr 1
        · congr 1; congr 1
          · ext k; simp [e]
          · ext k
            by_cases hk : k ∈ insert a K
            · by_cases hka : k = a
              · subst hka; simp [e, eρ, ha]
              · have hkK : k ∈ K := (Finset.mem_insert.mp hk).resolve_left hka
                simp [hk, hka, hkK, eρ]
            · have hkK : k ∉ K := fun h ↦ hk (Finset.mem_insert_of_mem h)
              have hka : k ≠ a := fun h ↦ hk (by simp [h])
              simp [hk, hkK, hka, e]
        · congr 1; congr 1
          · ext k
            by_cases hk : k ∈ insert a K
            · by_cases hka : k = a
              · subst hka; simp [e, eρ, ha]
              · have hkK : k ∈ K := (Finset.mem_insert.mp hk).resolve_left hka
                simp [hk, hka, hkK, eρ]
            · have hkK : k ∉ K := fun h ↦ hk (Finset.mem_insert_of_mem h)
              have hka : k ≠ a := fun h ↦ hk (by simp [h])
              simp [hk, hkK, hka, e]
          · ext k; simp [e]
      · -- `b = false`: `none ∉ S'`, `some none ∈ S'`
        refine Finset.sum_congr rfl fun ρK _ ↦ ?_
        congr 1
        · congr 1; congr 1
          · ext k; simp [e]
          · ext k
            by_cases hk : k ∈ insert a K
            · by_cases hka : k = a
              · subst hka; simp [e, eρ, ha]
              · have hkK : k ∈ K := (Finset.mem_insert.mp hk).resolve_left hka
                simp [hk, hka, hkK, eρ]
            · have hkK : k ∉ K := fun h ↦ hk (Finset.mem_insert_of_mem h)
              have hka : k ≠ a := fun h ↦ hk (by simp [h])
              simp [hk, hkK, hka, e]
        · congr 1; congr 1
          · ext k
            by_cases hk : k ∈ insert a K
            · by_cases hka : k = a
              · subst hka; simp [e, eρ, ha]
              · have hkK : k ∈ K := (Finset.mem_insert.mp hk).resolve_left hka
                simp [hk, hka, hkK, eρ]
            · have hkK : k ∉ K := fun h ↦ hk (Finset.mem_insert_of_mem h)
              have hka : k ≠ a := fun h ↦ hk (by simp [h])
              simp [hk, hkK, hka, e]
          · ext k; simp [e]
    rw [hcp]
    refine hstable_contractPair (homogMA_reindexMA e (partialMulSym_homog hwt₁ hwt₂ K))
      (hstable_reindexMA e ih) ?_
    rw [← hcp]
    exact partialMulSym_ones_ne_zero hnn₁ hnn₂ hd₁ hd₂ (insert a K)

/-- **Matrix multiplication preserves `HStable`** for Hamming-weight-preserving, entrywise
nonnegative matrices with strictly positive diagonal. -/
theorem hstable_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₁ M₂ : Matrix (ι → Bool) (ι → Bool) ℝ}
    (hwt₁ : PreservesWt M₁) (hwt₂ : PreservesWt M₂)
    (hnn₁ : EntryNonneg M₁) (hnn₂ : EntryNonneg M₂)
    (hd₁ : DiagPos M₁) (hd₂ : DiagPos M₂)
    (hst₁ : HStable (matSymbol M₁)) (hst₂ : HStable (matSymbol M₂)) :
    HStable (matSymbol (M₁ * M₂)) := by
  have hfull := hstable_partialMulSym hwt₁ hwt₂ hnn₁ hnn₂ hd₁ hd₂ hst₁ hst₂ Finset.univ
  let e : ((ι ⊕ ι) ⊕ ({k : ι // k ∉ (Finset.univ : Finset ι)} ⊕
      {k : ι // k ∉ (Finset.univ : Finset ι)})) ≃ (ι ⊕ ι) :=
    { toFun := fun x ↦ match x with
        | Sum.inl p => p
        | Sum.inr (Sum.inl ⟨k, hk⟩) => absurd (Finset.mem_univ k) hk
        | Sum.inr (Sum.inr ⟨k, hk⟩) => absurd (Finset.mem_univ k) hk
      invFun := Sum.inl
      left_inv := fun x ↦ by
        rcases x with p | (⟨k, hk⟩ | ⟨k, hk⟩)
        · rfl
        · exact absurd (Finset.mem_univ k) hk
        · exact absurd (Finset.mem_univ k) hk
      right_inv := fun _ ↦ rfl }
  have heq : matSymbol (M₁ * M₂) = reindexMA e (partialMulSym M₁ M₂ Finset.univ) := by
    ext S
    simp only [matSymbol, reindexMA, partialMulSym, Matrix.mul_apply, Complex.ofReal_sum,
      Complex.ofReal_mul]
    let eρ : (ι → Bool) ≃ ({x : ι // x ∈ (Finset.univ : Finset ι)} → Bool) :=
      { toFun := fun f k ↦ f k.1
        invFun := fun g k ↦ g ⟨k, Finset.mem_univ k⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    refine Fintype.sum_equiv eρ _ _ fun ρ ↦ ?_
    congr 1
    · congr 1; congr 1
      · ext k; simp [e]
      · ext k; simp [eρ]
    · congr 1; congr 1
      · ext k; simp [eρ]
      · ext k; simp [e]
  rw [heq]
  exact hstable_reindexMA e hfull

/-- Closure of `PreservesWt`, `EntryNonneg`, `DiagPos` under matrix multiplication. -/
lemma preservesWt_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₁ M₂ : Matrix (ι → Bool) (ι → Bool) ℝ}
    (h1 : PreservesWt M₁) (h2 : PreservesWt M₂) : PreservesWt (M₁ * M₂) := by
  intro σ τ hne
  rw [Matrix.mul_apply] at hne
  obtain ⟨ρ, _, hρ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact (h1 σ ρ (left_ne_zero_of_mul hρ)).trans (h2 ρ τ (right_ne_zero_of_mul hρ))

lemma entryNonneg_mul {α : Type*} [Fintype α] {M₁ M₂ : Matrix α α ℝ}
    (h1 : EntryNonneg M₁) (h2 : EntryNonneg M₂) : EntryNonneg (M₁ * M₂) :=
  fun i j ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (h1 i k) (h2 k j)

lemma diagPos_mul {α : Type*} [Fintype α] {M₁ M₂ : Matrix α α ℝ}
    (hnn₁ : EntryNonneg M₁) (hnn₂ : EntryNonneg M₂) (hd₁ : DiagPos M₁) (hd₂ : DiagPos M₂) :
    DiagPos (M₁ * M₂) := by
  intro i
  rw [Matrix.mul_apply]
  have hterm : 0 < M₁ i i * M₂ i i := mul_pos (hd₁ i) (hd₂ i)
  have hle := Finset.single_le_sum (f := fun k ↦ M₁ i k * M₂ k i)
    (fun k _ ↦ mul_nonneg (hnn₁ i k) (hnn₂ k i)) (Finset.mem_univ i)
  linarith

/-! ### 6. Elementary 2-strand gates (`edgeGate`, `swapAvg`) and lifting to `ι` -/

/-- Three-square Lorentzian stability lemma: if `α > 0`, `β, γ ≥ 0`, and
`α Im(z₀)² > β Im(z₁)² + γ Im(z₂)²`, then `α z₀² - β z₁² - γ z₂² ≠ 0`. -/
lemma hstable_of_lorentz_decomp {α β γ : ℝ} (_hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {z₀ z₁ z₂ : ℂ} (hpos : 0 < α * z₀.im ^ 2 - β * z₁.im ^ 2 - γ * z₂.im ^ 2) :
    (α : ℂ) * z₀ ^ 2 - (β : ℂ) * z₁ ^ 2 - (γ : ℂ) * z₂ ^ 2 ≠ 0 := by
  intro hzero
  set a₀ := z₀.re; set b₀ := z₀.im
  set a₁ := z₁.re; set b₁ := z₁.im
  set a₂ := z₂.re; set b₂ := z₂.im
  have hre : α * (a₀ ^ 2 - b₀ ^ 2) - β * (a₁ ^ 2 - b₁ ^ 2) - γ * (a₂ ^ 2 - b₂ ^ 2) = 0 := by
    have := congrArg Complex.re hzero
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, sq, Complex.zero_re] at this
    linarith
  have him : α * (a₀ * b₀) = β * (a₁ * b₁) + γ * (a₂ * b₂) := by
    have := congrArg Complex.im hzero
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, sq, Complex.zero_im] at this
    linarith
  have hcs : (β * (a₁ * b₁) + γ * (a₂ * b₂)) ^ 2 ≤
      (β * a₁ ^ 2 + γ * a₂ ^ 2) * (β * b₁ ^ 2 + γ * b₂ ^ 2) := by
    have hsq : 0 ≤ β * γ * (a₁ * b₂ - a₂ * b₁) ^ 2 := by positivity
    nlinarith
  set X := β * a₁ ^ 2 + γ * a₂ ^ 2
  set Y := β * b₁ ^ 2 + γ * b₂ ^ 2
  set D := α * b₀ ^ 2 - Y
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have hD : 0 < D := by simp only [D, Y]; linarith
  have ha0 : α * a₀ ^ 2 = X + D := by simp only [X, Y, D]; linarith
  have hb0 : α * b₀ ^ 2 = Y + D := by simp only [Y, D]; ring
  have hprod : (X + D) * (Y + D) = (α * (a₀ * b₀)) ^ 2 := by
    rw [← ha0, ← hb0]; ring
  have hXY : (α * (a₀ * b₀)) ^ 2 ≤ X * Y := by rw [him]; exact hcs
  have hDpos : 0 < D * (X + Y + D) := mul_pos hD (by linarith)
  nlinarith

/-- Two-strand edge heat gate `I + c |ψ⟩⟨ψ|` (`ψ = |10⟩ + |01⟩`). -/
def edgeGate (c : ℝ) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℝ :=
  fun σ τ ↦
    (if σ = τ then 1 else 0) +
    if σ 0 ≠ σ 1 ∧ τ 0 ≠ τ 1 then c else 0

/-- Two-strand symmetrizing pair average `(I + Swap) / 2`. -/
noncomputable def swapAvg : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℝ :=
  fun σ τ ↦
    ((if σ = τ then (1 : ℝ) else 0) +
     (if σ 0 = τ 1 ∧ σ 1 = τ 0 then (1 : ℝ) else 0)) / 2

lemma edgeGate_preservesWt (c : ℝ) : PreservesWt (edgeGate c) := by
  intro σ τ hne
  unfold edgeGate at hne
  by_cases h : σ = τ
  · rw [h]
  · simp only [h, ↓reduceIte, zero_add] at hne
    have hcond : σ 0 ≠ σ 1 ∧ τ 0 ≠ τ 1 := by
      by_contra hc; simp [hc] at hne
    have hwt : ∀ f : Fin 2 → Bool, f 0 ≠ f 1 → wt f = 1 := by decide
    rw [hwt σ hcond.1, hwt τ hcond.2]

lemma edgeGate_entryNonneg {c : ℝ} (hc : 0 ≤ c) : EntryNonneg (edgeGate c) := by
  intro σ τ; unfold edgeGate; split_ifs <;> linarith

lemma edgeGate_diagPos {c : ℝ} (hc : 0 ≤ c) : DiagPos (edgeGate c) := by
  intro σ; simp only [edgeGate, ↓reduceIte]; split_ifs <;> linarith

lemma swapAvg_preservesWt : PreservesWt swapAvg := by
  intro σ τ hne
  unfold swapAvg at hne
  by_cases h : σ = τ
  · rw [h]
  · simp only [h, ↓reduceIte, zero_add] at hne
    have hsw : σ 0 = τ 1 ∧ σ 1 = τ 0 := by
      by_contra hc; simp [hc] at hne
    unfold wt
    refine Finset.card_bij (fun k _ ↦ if k = 0 then 1 else 0) ?_ ?_ ?_
    · intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      fin_cases k <;> simp_all
    · intro k₁ _ k₂ _ heq
      fin_cases k₁ <;> fin_cases k₂ <;> simp_all
    · intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      fin_cases k
      · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsw.2]; exact hk'⟩, rfl⟩
      · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsw.1]; exact hk'⟩, rfl⟩

lemma swapAvg_entryNonneg : EntryNonneg swapAvg := by
  intro σ τ; unfold swapAvg; split_ifs <;> linarith

lemma swapAvg_diagPos : DiagPos swapAvg := by
  intro σ; simp only [swapAvg, ↓reduceIte]; split_ifs <;> linarith

/-- Explicit formula for the 2-strand `edgeGate` symbol. -/
lemma evalMA_edgeGate (c : ℝ) (x u : Fin 2 → ℂ) :
    evalMA (matSymbol (edgeGate c)) (Sum.elim x u) =
      (x 0 + u 0) * (x 1 + u 1) + (c : ℂ) * (x 0 + x 1) * (u 0 + u 1) := by
  rw [evalMA_matSymbol]
  -- Expand the finite sums over `Fin 2 → Bool` explicitly via `Bool × Bool`
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun f ↦ (f 0, f 1)
      invFun := fun p i ↦ if i = 0 then p.1 else p.2
      left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hsum : ∀ F : (Fin 2 → Bool) → ℂ, ∑ σ : Fin 2 → Bool, F σ =
      F ![false, false] + F ![false, true] + F ![true, false] + F ![true, true] := by
    intro F
    rw [Fintype.sum_equiv e _ (fun p ↦ F (e.symm p)) (fun σ ↦ by simp),
      Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    have h00 : e.symm (false, false) = ![false, false] := by ext i; fin_cases i <;> rfl
    have h01 : e.symm (false, true) = ![false, true] := by ext i; fin_cases i <;> rfl
    have h10 : e.symm (true, false) = ![true, false] := by ext i; fin_cases i <;> rfl
    have h11 : e.symm (true, true) = ![true, true] := by ext i; fin_cases i <;> rfl
    rw [h00, h01, h10, h11]
    ring
  simp_rw [hsum, Fin.prod_univ_two, edgeGate]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Explicit formula for the 2-strand `swapAvg` symbol. -/
lemma evalMA_swapAvg (x u : Fin 2 → ℂ) :
    evalMA (matSymbol swapAvg) (Sum.elim x u) =
      ((x 0 + u 0) * (x 1 + u 1) + (x 0 + u 1) * (x 1 + u 0)) / 2 := by
  rw [evalMA_matSymbol]
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun f ↦ (f 0, f 1)
      invFun := fun p i ↦ if i = 0 then p.1 else p.2
      left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hsum : ∀ F : (Fin 2 → Bool) → ℂ, ∑ σ : Fin 2 → Bool, F σ =
      F ![false, false] + F ![false, true] + F ![true, false] + F ![true, true] := by
    intro F
    rw [Fintype.sum_equiv e _ (fun p ↦ F (e.symm p)) (fun σ ↦ by simp),
      Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    have h00 : e.symm (false, false) = ![false, false] := by ext i; fin_cases i <;> rfl
    have h01 : e.symm (false, true) = ![false, true] := by ext i; fin_cases i <;> rfl
    have h10 : e.symm (true, false) = ![true, false] := by ext i; fin_cases i <;> rfl
    have h11 : e.symm (true, true) = ![true, true] := by ext i; fin_cases i <;> rfl
    rw [h00, h01, h10, h11]
    ring
  simp_rw [hsum, Fin.prod_univ_two, swapAvg]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `edgeGate c` (`c ≥ 0`) has an `HStable` symbol. -/
theorem hstable_edgeGate {c : ℝ} (hc : 0 ≤ c) : HStable (matSymbol (edgeGate c)) := by
  intro z hz
  set x : Fin 2 → ℂ := z ∘ Sum.inl
  set u : Fin 2 → ℂ := z ∘ Sum.inr
  have hzeq : z = Sum.elim x u := by ext a; cases a <;> rfl
  rw [hzeq, evalMA_edgeGate]
  intro hzero
  set z₀ := x 0 + x 1 + u 0 + u 1
  set z₁ := x 0 + u 0 - x 1 - u 1
  set z₂ := x 0 + x 1 - u 0 - u 1
  have hident : ((1 + c : ℝ) : ℂ) * z₀ ^ 2 - ((1 : ℝ) : ℂ) * z₁ ^ 2 - (c : ℂ) * z₂ ^ 2 =
      4 * ((x 0 + u 0) * (x 1 + u 1) + (c : ℂ) * (x 0 + x 1) * (u 0 + u 1)) := by
    simp only [z₀, z₁, z₂]; push_cast; ring
  have hpos_im : 0 < (1 + c) * z₀.im ^ 2 - 1 * z₁.im ^ 2 - c * z₂.im ^ 2 := by
    have hx0 : 0 < (x 0).im := hz (Sum.inl 0)
    have hx1 : 0 < (x 1).im := hz (Sum.inl 1)
    have hu0 : 0 < (u 0).im := hz (Sum.inr 0)
    have hu1 : 0 < (u 1).im := hz (Sum.inr 1)
    have him_eq : (1 + c) * z₀.im ^ 2 - 1 * z₁.im ^ 2 - c * z₂.im ^ 2 =
        4 * (((x 0).im + (u 0).im) * ((x 1).im + (u 1).im) +
          c * ((x 0).im + (x 1).im) * ((u 0).im + (u 1).im)) := by
      simp only [z₀, z₁, z₂, Complex.add_im, Complex.sub_im]; ring
    rw [him_eq]
    have h1 : 0 < ((x 0).im + (u 0).im) * ((x 1).im + (u 1).im) := by positivity
    have h2 : 0 ≤ c * ((x 0).im + (x 1).im) * ((u 0).im + (u 1).im) := by positivity
    linarith
  have hne := hstable_of_lorentz_decomp (by linarith) zero_le_one hc hpos_im
  apply hne
  rw [hident, hzero, mul_zero]

/-- `swapAvg` has an `HStable` symbol. -/
theorem hstable_swapAvg : HStable (matSymbol swapAvg) := by
  intro z hz
  set x : Fin 2 → ℂ := z ∘ Sum.inl
  set u : Fin 2 → ℂ := z ∘ Sum.inr
  have hzeq : z = Sum.elim x u := by ext a; cases a <;> rfl
  rw [hzeq, evalMA_swapAvg]
  intro hzero
  set z₀ := x 0 + x 1 + u 0 + u 1
  set z₁ := x 0 + u 0 - x 1 - u 1
  set z₂ := x 0 + u 1 - x 1 - u 0
  have hident : ((2 : ℝ) : ℂ) * z₀ ^ 2 - ((1 : ℝ) : ℂ) * z₁ ^ 2 - ((1 : ℝ) : ℂ) * z₂ ^ 2 =
      8 * (((x 0 + u 0) * (x 1 + u 1) + (x 0 + u 1) * (x 1 + u 0)) / 2) := by
    simp only [z₀, z₁, z₂]; push_cast; ring
  have hpos_im : 0 < 2 * z₀.im ^ 2 - 1 * z₁.im ^ 2 - 1 * z₂.im ^ 2 := by
    have hx0 : 0 < (x 0).im := hz (Sum.inl 0)
    have hx1 : 0 < (x 1).im := hz (Sum.inl 1)
    have hu0 : 0 < (u 0).im := hz (Sum.inr 0)
    have hu1 : 0 < (u 1).im := hz (Sum.inr 1)
    have him_eq : 2 * z₀.im ^ 2 - 1 * z₁.im ^ 2 - 1 * z₂.im ^ 2 =
        4 * (((x 0).im + (u 0).im) * ((x 1).im + (u 1).im) +
          ((x 0).im + (u 1).im) * ((x 1).im + (u 0).im)) := by
      simp only [z₀, z₁, z₂, Complex.add_im, Complex.sub_im]; ring
    rw [him_eq]
    positivity
  have hne := hstable_of_lorentz_decomp (by norm_num) zero_le_one zero_le_one hpos_im
  apply hne
  rw [hident, hzero, mul_zero]

/-- Identity matrix on `ι → Bool` is `HStable`, weight-preserving, nonnegative, positive diag. -/
lemma hstable_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    HStable (matSymbol (1 : Matrix (ι → Bool) (ι → Bool) ℝ)) := by
  intro z hz
  set x : ι → ℂ := z ∘ Sum.inl
  set u : ι → ℂ := z ∘ Sum.inr
  have hzeq : z = Sum.elim x u := by ext a; cases a <;> rfl
  rw [hzeq, evalMA_matSymbol]
  have hprod : (∑ σ : ι → Bool, ∑ τ : ι → Bool,
      (((1 : Matrix (ι → Bool) (ι → Bool) ℝ) σ τ : ℝ) : ℂ) *
        (∏ k : ι, if σ k then x k else 1) * (∏ k : ι, if τ k then 1 else u k)) =
      ∏ k : ι, (x k + u k) := by
    have hdiag : ∀ σ : ι → Bool,
        (∑ τ : ι → Bool, (((1 : Matrix (ι → Bool) (ι → Bool) ℝ) σ τ : ℝ) : ℂ) *
          (∏ k : ι, if σ k then x k else 1) * (∏ k : ι, if τ k then 1 else u k)) =
        ∏ k : ι, if σ k then x k else u k := by
      intro σ
      rw [Finset.sum_eq_single σ]
      · simp only [Matrix.one_apply_eq, Complex.ofReal_one, one_mul, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        cases σ k <;> simp
      · intro τ _ hne; simp [Matrix.one_apply_ne (Ne.symm hne)]
      · intro h; exact absurd (Finset.mem_univ σ) h
    simp_rw [hdiag]
    rw [← Fintype.prod_sum (f := fun (k : ι) (b : Bool) ↦ if b then x k else u k)]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp
  rw [hprod]
  refine Finset.prod_ne_zero_iff.mpr fun k _ h0 ↦ ?_
  have him : 0 < (x k + u k).im := by
    rw [Complex.add_im]
    exact add_pos (hz (Sum.inl k)) (hz (Sum.inr k))
  rw [h0] at him; simp at him

/-- Lift a 2-strand gate `G` to act on distinct strands `a, b : ι` and as identity elsewhere. -/
def liftGate {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι)
    (G : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℝ) : Matrix (ι → Bool) (ι → Bool) ℝ :=
  fun σ τ ↦
    if ∀ k : ι, k ≠ a → k ≠ b → σ k = τ k then G ![σ a, σ b] ![τ a, τ b] else 0

lemma liftGate_preservesWt {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι} (hab : a ≠ b)
    {G : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℝ} (hG : PreservesWt G) :
    PreservesWt (liftGate a b G) := by
  intro σ τ hne
  unfold liftGate at hne
  split_ifs at hne with hrest
  swap
  · exact absurd rfl hne
  have hGwt := hG ![σ a, σ b] ![τ a, τ b] hne
  -- Split `wt σ` and `wt τ` into `{a, b}` and its complement
  have hsplit : ∀ f : ι → Bool,
      wt f = wt ![f a, f b] + (Finset.univ.filter fun k ↦ k ≠ a ∧ k ≠ b ∧ f k = true).card := by
    intro f
    unfold wt
    rw [← Finset.card_filter_add_card_filter_not (p := fun k : ι ↦ k = a ∨ k = b)]
    congr 1
    · have hsub : (Finset.univ.filter fun k : ι ↦ f k = true).filter (fun k ↦ k = a ∨ k = b) =
          ({a, b} : Finset ι).filter (fun k ↦ f k = true) := by
        ext k; simp [and_comm]
      have h2 : ∀ x y : Bool,
          (Finset.univ.filter fun k : Fin 2 ↦ (![x, y] : Fin 2 → Bool) k = true).card =
            (if x = true then 1 else 0) + (if y = true then 1 else 0) := by decide
      rw [hsub, h2, Finset.filter_insert, Finset.filter_singleton]
      cases ha : f a <;> cases hb : f b <;> simp [hab]
    · congr 1; ext k; simp [not_or, and_comm, and_left_comm]
  rw [hsplit σ, hsplit τ, hGwt]
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, hrest k h1 h2 ▸ h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, (hrest k h1 h2).symm ▸ h3⟩⟩

lemma liftGate_entryNonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι)
    {G : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℝ} (hG : EntryNonneg G) :
    EntryNonneg (liftGate a b G) := by
  intro σ τ; unfold liftGate; split_ifs
  · exact hG _ _
  · exact le_rfl

lemma liftGate_diagPos {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι)
    {G : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℝ} (hG : DiagPos G) :
    DiagPos (liftGate a b G) := by
  intro σ
  unfold liftGate
  split_ifs with h
  · exact hG _
  · exact absurd (fun _ _ _ ↦ rfl) h

/-- Lifting an `HStable` 2-strand gate to distinct strands `a, b : ι` preserves `HStable`. -/
theorem hstable_liftGate {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι} (hab : a ≠ b)
    {G : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℝ} (hG : HStable (matSymbol G)) :
    HStable (matSymbol (liftGate a b G)) := by
  intro z hz
  set x : ι → ℂ := z ∘ Sum.inl
  set u : ι → ℂ := z ∘ Sum.inr
  have hzeq : z = Sum.elim x u := by ext k; cases k <;> rfl
  rw [hzeq, evalMA_matSymbol]
  -- Split `ι → Bool` into `(Fin 2 → Bool) × ({k : ι // k ≠ a ∧ k ≠ b} → Bool)`
  let R := {k : ι // k ≠ a ∧ k ≠ b}
  let e : (ι → Bool) ≃ (Fin 2 → Bool) × (R → Bool) :=
    { toFun := fun σ ↦ (![σ a, σ b], fun r ↦ σ r.1)
      invFun := fun p k ↦
        if hk : k = a then p.1 0
        else if hk' : k = b then p.1 1
        else p.2 ⟨k, hk, hk'⟩
      left_inv := fun σ ↦ by
        ext k
        by_cases hka : k = a
        · subst hka; simp
        · by_cases hkb : k = b
          · subst hkb; simp [hka]
          · simp [hka, hkb]
      right_inv := fun ⟨p, q⟩ ↦ by
        ext
        · rename_i i; fin_cases i <;> simp [hab.symm]
        · rename_i r; simp [r.2.1, r.2.2] }
  have hprod_split : ∀ (σ : ι → Bool) (f : ι → ℂ),
      (∏ k : ι, f k) = f a * f b * ∏ r : R, f r.1 := by
    intro σ f
    have h1 : (Finset.univ : Finset ι) = insert a (insert b (Finset.univ.filter fun k ↦
        k ≠ a ∧ k ≠ b)) := by
      ext k; by_cases hka : k = a <;> by_cases hkb : k = b <;> simp [hka, hkb]
    rw [h1, Finset.prod_insert (by simp [hab]), Finset.prod_insert (by simp), mul_assoc]
    congr 2
    refine Finset.prod_bij (fun k hk ↦ ⟨k, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro r _; exact ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩
    · intro _ _; rfl
  -- Factor the sum as `(evalMA (matSymbol G) ...) * ∏ r : R, (x r + u r)`
  have hfac : (∑ σ : ι → Bool, ∑ τ : ι → Bool,
      ((liftGate a b G σ τ : ℝ) : ℂ) *
        (∏ k : ι, if σ k then x k else 1) * (∏ k : ι, if τ k then 1 else u k)) =
      evalMA (matSymbol G) (Sum.elim ![x a, x b] ![u a, u b]) *
        ∏ r : R, (x r.1 + u r.1) := by
    rw [evalMA_matSymbol]
    have hprodR : (∏ r : R, (x r.1 + u r.1)) =
        ∑ p₂ : R → Bool, ∏ r : R, if p₂ r then x r.1 else u r.1 := by
      rw [← Fintype.prod_sum (f := fun (r : R) (b : Bool) ↦ if b then x r.1 else u r.1)]
      refine Finset.prod_congr rfl fun r _ ↦ by simp
    rw [hprodR]
    rw [Fintype.sum_equiv e _ (fun p ↦ ∑ q : (Fin 2 → Bool) × (R → Bool),
      ((liftGate a b G (e.symm p) (e.symm q) : ℝ) : ℂ) *
        (∏ k : ι, if e.symm p k then x k else 1) * (∏ k : ι, if e.symm q k then 1 else u k))
      (fun σ ↦ by
        refine Fintype.sum_equiv e _ _ fun τ ↦ ?_
        simp)]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ (p₁ : Fin 2 → Bool) (p₂ : R → Bool),
        (∑ q₁ : Fin 2 → Bool, ∑ q₂ : R → Bool,
          ((liftGate a b G (e.symm (p₁, p₂)) (e.symm (q₁, q₂)) : ℝ) : ℂ) *
            (∏ k : ι, if e.symm (p₁, p₂) k then x k else 1) *
            (∏ k : ι, if e.symm (q₁, q₂) k then 1 else u k)) =
        (∑ q₁ : Fin 2 → Bool, (G p₁ q₁ : ℂ) *
            (∏ i : Fin 2, if p₁ i then (![x a, x b] : Fin 2 → ℂ) i else 1) *
            (∏ i : Fin 2, if q₁ i then 1 else (![u a, u b] : Fin 2 → ℂ) i)) *
          (∏ r : R, if p₂ r then x r.1 else u r.1) := by
      intro p₁ p₂
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
      rw [Finset.sum_eq_single p₂]
      · have hgate : liftGate a b G (e.symm (p₁, p₂)) (e.symm (q₁, p₂)) = G p₁ q₁ := by
          unfold liftGate
          have hcond : ∀ k, k ≠ a → k ≠ b → e.symm (p₁, p₂) k = e.symm (q₁, p₂) k := by
            intro k hka hkb; simp [e, hka, hkb]
          split_ifs
          congr 1 <;> (ext i; fin_cases i <;> simp [e, hab.symm])
        rw [hgate, hprod_split (e.symm (p₁, p₂)), hprod_split (e.symm (q₁, p₂))]
        have hpa : e.symm (p₁, p₂) a = p₁ 0 := by simp [e]
        have hpb : e.symm (p₁, p₂) b = p₁ 1 := by simp [e, hab.symm]
        have hqa : e.symm (q₁, p₂) a = q₁ 0 := by simp [e]
        have hqb : e.symm (q₁, p₂) b = q₁ 1 := by simp [e, hab.symm]
        have hpr : ∀ r : R, e.symm (p₁, p₂) r.1 = p₂ r := fun r ↦ by simp [e, r.2.1, r.2.2]
        have hqr : ∀ r : R, e.symm (q₁, p₂) r.1 = p₂ r := fun r ↦ by simp [e, r.2.1, r.2.2]
        simp only [hpa, hpb, hqa, hqb, hpr, hqr, Fin.prod_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        have hrest_prod :
            (∏ r : R, if p₂ r then x r.1 else 1) * (∏ r : R, if p₂ r then 1 else u r.1) =
            ∏ r : R, if p₂ r then x r.1 else u r.1 := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          cases p₂ r <;> simp
        calc (G p₁ q₁ : ℂ) *
              ((if p₁ 0 then x a else 1) * (if p₁ 1 then x b else 1) *
                ∏ r : R, if p₂ r then x r.1 else 1) *
              ((if q₁ 0 then 1 else u a) * (if q₁ 1 then 1 else u b) *
                ∏ r : R, if p₂ r then 1 else u r.1)
            = (G p₁ q₁ : ℂ) * ((if p₁ 0 then x a else 1) * (if p₁ 1 then x b else 1)) *
                ((if q₁ 0 then 1 else u a) * (if q₁ 1 then 1 else u b)) *
                ((∏ r : R, if p₂ r then x r.1 else 1) *
                  (∏ r : R, if p₂ r then 1 else u r.1)) := by ring
          _ = _ := by rw [hrest_prod]
      · intro q₂ _ hne
        have h0 : liftGate a b G (e.symm (p₁, p₂)) (e.symm (q₁, q₂)) = 0 := by
          unfold liftGate
          have hnot : ¬ ∀ k, k ≠ a → k ≠ b → e.symm (p₁, p₂) k = e.symm (q₁, q₂) k := by
            intro hall; apply hne; ext r
            have := hall r.1 r.2.1 r.2.2
            simpa [e, r.2.1, r.2.2] using this.symm
          simp [hnot]
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ p₂) h
    simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hfac]
  refine mul_ne_zero ?_ ?_
  · refine hG (Sum.elim ![x a, x b] ![u a, u b]) fun w ↦ ?_
    rcases w with i | i <;> fin_cases i
    · exact hz (Sum.inl a)
    · exact hz (Sum.inl b)
    · exact hz (Sum.inr a)
    · exact hz (Sum.inr b)
  · refine Finset.prod_ne_zero_iff.mpr fun r _ h0 ↦ ?_
    have him : 0 < (x r.1 + u r.1).im := by
      rw [Complex.add_im]
      exact add_pos (hz (Sum.inl r.1)) (hz (Sum.inr r.1))
    rw [h0] at him; simp at him

/-! ### 7. Four-variable quadratic extraction and the minor inequality -/

/-- **Four-line algebraic minor bound for a 4-variable `HStable` quadratic.**
If `p, q, a, b, c₁, c₂ ≥ 0` and `p xy + q uv + a xv + b yu + c₁ xu + c₂ yv ≠ 0` on `ℍ⁴`,
then `√(a b) ≤ √(p q) + (c₁ + c₂) / 2`. -/
theorem minor_bound_of_hstable_quad {p q a b c₁ c₂ : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hQ : ∀ x y u v : ℂ, 0 < x.im → 0 < y.im → 0 < u.im → 0 < v.im →
      (p : ℂ) * x * y + (q : ℂ) * u * v + (a : ℂ) * x * v + (b : ℂ) * y * u +
      (c₁ : ℂ) * x * u + (c₂ : ℂ) * y * v ≠ 0) :
    Real.sqrt (a * b) ≤ Real.sqrt (p * q) + (c₁ + c₂) / 2 := by
  by_cases hab0 : a = 0 ∨ b = 0
  · rcases hab0 with rfl | rfl <;> (simp only [zero_mul, mul_zero, Real.sqrt_zero]; positivity)
  push Not at hab0
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm hab0.1)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hab0.2)
  by_contra hgt
  push Not at hgt
  set Δ : ℝ := Real.sqrt (a * b) - (c₁ + c₂) / 2
  have hΔ_pos : 0 < Δ := by
    have : 0 ≤ Real.sqrt (p * q) := Real.sqrt_nonneg _
    simp only [Δ]; linarith
  -- Choose `lam > 0` with `p * lam ^ 2 + q * lam⁻¹ ^ 2 < 2 * Δ`
  have hex_lam : ∃ lam : ℝ, 0 < lam ∧ p * lam ^ 2 + q * lam⁻¹ ^ 2 < 2 * Δ := by
    by_cases hp0 : p = 0
    · refine ⟨Real.sqrt ((q + 1) / Δ), Real.sqrt_pos.mpr (div_pos (by linarith) hΔ_pos), ?_⟩
      rw [hp0, zero_mul, zero_add, inv_pow, Real.sq_sqrt (div_nonneg (by linarith) hΔ_pos.le)]
      have hdiv : q * ((q + 1) / Δ)⁻¹ = q / (q + 1) * Δ := by
        field_simp [hΔ_pos.ne', (show q + 1 ≠ 0 by linarith)]
      rw [hdiv]
      have hlt1 : q / (q + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      nlinarith
    · by_cases hq0 : q = 0
      · refine ⟨Real.sqrt (Δ / (p + 1)), Real.sqrt_pos.mpr (div_pos hΔ_pos (by linarith)), ?_⟩
        rw [hq0, zero_mul, add_zero, Real.sq_sqrt (div_nonneg hΔ_pos.le (by linarith))]
        have hlt1 : p / (p + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have hmul : p * (Δ / (p + 1)) = p / (p + 1) * Δ := by ring
        rw [hmul]
        nlinarith
      · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
        have hq_pos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
        refine ⟨Real.sqrt (Real.sqrt (q / p)),
          Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos hq_pos hp_pos)), ?_⟩
        rw [inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
        have hterm : p * Real.sqrt (q / p) + q * (Real.sqrt (q / p))⁻¹ = 2 * Real.sqrt (p * q) := by
          have hsq : Real.sqrt (q / p) = Real.sqrt q / Real.sqrt p := Real.sqrt_div hq p
          have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
          have hsq' : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
          rw [hsq, inv_div, Real.sqrt_mul hp]
          field_simp [hsp, hsq']
          rw [Real.sq_sqrt hp, Real.sq_sqrt hq]
          ring
        rw [hterm]
        simp only [Δ]; linarith
  obtain ⟨lam, hlam_pos, hlam_lt⟩ := hex_lam
  set sa := Real.sqrt a
  set sb := Real.sqrt b
  have hsa : 0 < sa := Real.sqrt_pos.mpr ha_pos
  have hsb : 0 < sb := Real.sqrt_pos.mpr hb_pos
  have hsab : sa * sb = Real.sqrt (a * b) := (Real.sqrt_mul ha b).symm
  have hsa2 : sa ^ 2 = a := Real.sq_sqrt ha
  have hsb2 : sb ^ 2 = b := Real.sq_sqrt hb
  set Qr : ℝ := sa * sb * (2 * Δ - (p * lam ^ 2 + q * lam⁻¹ ^ 2))
  set Qs : ℝ := sa * sb * (p * lam ^ 2 + q * lam⁻¹ ^ 2 + 2 * (sa * sb) + c₁ + c₂)
  have hQr_pos : 0 < Qr := mul_pos (mul_pos hsa hsb) (by linarith)
  have hQs_pos : 0 < Qs := mul_pos (mul_pos hsa hsb) (by positivity)
  set t : ℝ := Real.sqrt (Qs / Qr)
  have ht2 : t ^ 2 * Qr = Qs := by
    rw [Real.sq_sqrt (div_nonneg hQs_pos.le hQr_pos.le), div_mul_cancel₀ _ hQr_pos.ne']
  -- Build `(x, y, u, v) = t * r + I * s ∈ ℍ⁴`
  let x : ℂ := ((t * (lam * sb) : ℝ) : ℂ) + ((lam * sb : ℝ) : ℂ) * Complex.I
  let y : ℂ := ((t * (-(lam * sa)) : ℝ) : ℂ) + ((lam * sa : ℝ) : ℂ) * Complex.I
  let u : ℂ := ((t * (-(lam⁻¹ * sa)) : ℝ) : ℂ) + ((lam⁻¹ * sa : ℝ) : ℂ) * Complex.I
  let v : ℂ := ((t * (lam⁻¹ * sb) : ℝ) : ℂ) + ((lam⁻¹ * sb : ℝ) : ℂ) * Complex.I
  have hx_im : 0 < x.im := by
    simp only [x, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, mul_one, zero_add]
    positivity
  have hy_im : 0 < y.im := by
    simp only [y, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, mul_one, zero_add]
    positivity
  have hu_im : 0 < u.im := by
    simp only [u, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, mul_one, zero_add]
    positivity
  have hv_im : 0 < v.im := by
    simp only [v, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, mul_one, zero_add]
    positivity
  apply hQ x y u v hx_im hy_im hu_im hv_im
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  have ha' : a = sa ^ 2 := hsa2.symm
  have hb' : b = sb ^ 2 := hsb2.symm
  apply Complex.ext
  · simp only [x, y, u, v, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add, Complex.zero_re]
    have hre_exact :
        p * (t * (lam * sb) * (t * -(lam * sa)) - lam * sb * (lam * sa)) +
        q * (t * -(lam⁻¹ * sa) * (t * (lam⁻¹ * sb)) - lam⁻¹ * sa * (lam⁻¹ * sb)) +
        a * (t * (lam * sb) * (t * (lam⁻¹ * sb)) - lam * sb * (lam⁻¹ * sb)) +
        b * (t * -(lam * sa) * (t * -(lam⁻¹ * sa)) - lam * sa * (lam⁻¹ * sa)) +
        c₁ * (t * (lam * sb) * (t * -(lam⁻¹ * sa)) - lam * sb * (lam⁻¹ * sa)) +
        c₂ * (t * -(lam * sa) * (t * (lam⁻¹ * sb)) - lam * sa * (lam⁻¹ * sb)) =
        t ^ 2 * Qr - Qs := by
      simp only [Qr, Qs, Δ, ← hsab]
      rw [ha', hb']
      field_simp [hlam_ne]
      ring
    linarith [hre_exact, ht2]
  · simp only [x, y, u, v, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add, Complex.zero_im]
    rw [ha', hb']
    field_simp [hlam_ne]
    ring

/-- **Main minor bound for any Hamming-weight-preserving, nonnegative `HStable` matrix `M`.**
For any `I : Finset ι` and distinct `i, j ∉ I`, with `A = I ∪ {i}`, `A' = I ∪ {j}`,
`B = I ∪ {i, j}`:
`√(M(A,A) * M(A',A')) ≤ √(M(B,B) * M(I,I)) + (M(A,A') + M(A',A)) / 2`. -/
theorem minor_bound_of_hstable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix (ι → Bool) (ι → Bool) ℝ}
    (hwt : PreservesWt M) (hnn : EntryNonneg M) (hst : HStable (matSymbol M))
    (I : Finset ι) {i j : ι} (hi : i ∉ I) (hj : j ∉ I) (hij : i ≠ j) :
    let σI : ι → Bool := fun k ↦ decide (k ∈ I)
    let σA : ι → Bool := fun k ↦ decide (k ∈ insert i I)
    let σA' : ι → Bool := fun k ↦ decide (k ∈ insert j I)
    let σB : ι → Bool := fun k ↦ decide (k ∈ insert i (insert j I))
    Real.sqrt (M σA σA * M σA' σA') ≤
      Real.sqrt (M σB σB * M σI σI) + (M σA σA' + M σA' σA) / 2 := by
  intro σI σA σA' σB
  by_cases hA0 : M σA σA = 0
  · rw [hA0, zero_mul, Real.sqrt_zero]
    have h1 := hnn σA σA'
    have h2 := hnn σA' σA
    have h3 := Real.sqrt_nonneg (M σB σB * M σI σI)
    linarith
  have hA_pos : 0 < M σA σA := lt_of_le_of_ne (hnn σA σA) (Ne.symm hA0)
  -- Pin `k ∈ I` to `(x_k = 1, u_k = 0)` and `k ∉ B` to `(x_k = 0, u_k = 1)`
  let B := insert i (insert j I)
  let S₀ : Finset (ι ⊕ ι) :=
    (Finset.univ.filter (· ∉ B)).disjSum I
  let S₁ : Finset (ι ⊕ ι) :=
    I.disjSum (Finset.univ.filter (· ∉ B))
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro x h0 h1
    rcases x with k | k
    · simp only [S₀, S₁, Finset.inl_mem_disjSum, Finset.mem_filter,
        Finset.mem_univ, true_and] at h0 h1
      exact h0 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h1))
    · simp only [S₀, S₁, Finset.inr_mem_disjSum, Finset.mem_filter,
        Finset.mem_univ, true_and] at h0 h1
      exact h1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h0))
  -- Witness `U_A` corresponding to `(σA, σA)`
  let UA : Finset (ι ⊕ ι) := (insert i I).disjSum (Finset.univ.filter (· ∉ insert i I))
  have hUA_disj : Disjoint UA S₀ := by
    rw [Finset.disjoint_left]
    intro x hA h0
    rcases x with k | k
    · simp only [UA, S₀, Finset.inl_mem_disjSum, Finset.mem_filter,
        Finset.mem_univ, true_and] at hA h0
      exact h0 (by
        rcases Finset.mem_insert.mp hA with rfl | hkI
        · exact Finset.mem_insert_self k _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hkI))
    · simp only [UA, S₀, Finset.inr_mem_disjSum, Finset.mem_filter,
        Finset.mem_univ, true_and] at hA h0
      exact hA (Finset.mem_insert_of_mem h0)
  have hS₁_sub : S₁ ⊆ UA := by
    intro x hx
    rcases x with k | k
    · simp only [S₁, UA, Finset.inl_mem_disjSum] at hx ⊢
      exact Finset.mem_insert_of_mem hx
    · simp only [S₁, UA, Finset.inr_mem_disjSum, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx ⊢
      intro hmem
      exact hx (by
        rcases Finset.mem_insert.mp hmem with rfl | hkI
        · exact Finset.mem_insert_self k _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hkI))
  have hUA_val : matSymbol M UA = (M σA σA : ℂ) := by
    simp only [matSymbol]
    congr 2
    · ext k; simp [UA, σA, Finset.inl_mem_disjSum]
    · ext k; simp [UA, σA, Finset.inr_mem_disjSum]
  have hpin_st : HStable (pinMA S₀ S₁ (matSymbol M)) :=
    hstable_pinMA hdisj (matSymbol_homog hwt) hst (matSymbol_nonneg hnn)
      ⟨UA, hUA_disj, hS₁_sub, by rw [hUA_val]; simpa using hA_pos⟩
  -- Apply `minor_bound_of_hstable_quad` by identifying the 4 unpinned variables with `x, y, u, v`
  refine minor_bound_of_hstable_quad (hnn σB σB) (hnn σI σI) (hnn σA σA) (hnn σA' σA')
    (hnn σA σA') (hnn σA' σA) fun x y u v hx hy hu hv ↦ ?_
  -- Build the 4 unpinned elements `xi, xj, ui, uj` of `{a : ι ⊕ ι // a ∉ S₀ ∪ S₁}`
  have hmem_unpin : ∀ a : ι ⊕ ι, a ∉ S₀ ∪ S₁ ↔
      a = Sum.inl i ∨ a = Sum.inl j ∨ a = Sum.inr i ∨ a = Sum.inr j := by
    intro a
    rcases a with k | k
    · simp only [S₀, S₁, B, Finset.mem_union, Finset.inl_mem_disjSum, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_insert, Sum.inl.injEq, reduceCtorEq, or_false]
      by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hkI : k ∈ I <;>
        simp [hki, hkj, hkI, hi, hj, hij, hij.symm]
    · simp only [S₀, S₁, B, Finset.mem_union, Finset.inr_mem_disjSum, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_insert, Sum.inr.injEq, reduceCtorEq, false_or]
      by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hkI : k ∈ I <;>
        simp [hki, hkj, hkI, hi, hj, hij, hij.symm]
  let V := {a : ι ⊕ ι // a ∉ S₀ ∪ S₁}
  let e4 : V ≃ Fin 4 :=
    { toFun := fun a ↦
        if a.1 = Sum.inl i then 0
        else if a.1 = Sum.inl j then 1
        else if a.1 = Sum.inr i then 2
        else 3
      invFun := fun n ↦
        match n with
        | ⟨0, _⟩ => ⟨Sum.inl i, (hmem_unpin _).mpr (Or.inl rfl)⟩
        | ⟨1, _⟩ => ⟨Sum.inl j, (hmem_unpin _).mpr (Or.inr (Or.inl rfl))⟩
        | ⟨2, _⟩ => ⟨Sum.inr i, (hmem_unpin _).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
        | ⟨3, _⟩ => ⟨Sum.inr j, (hmem_unpin _).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
      left_inv := fun ⟨a, ha⟩ ↦ by
        rcases (hmem_unpin a).mp ha with rfl | rfl | rfl | rfl <;>
          simp [hij.symm]
      right_inv := fun n ↦ by
        fin_cases n <;> simp [hij.symm] }
  let z : V → ℂ := fun a ↦ (![x, y, u, v] : Fin 4 → ℂ) (e4 a)
  have hz : ∀ a : V, 0 < (z a).im := fun a ↦ by
    simp only [z]
    generalize e4 a = n
    fin_cases n
    · exact hx
    · exact hy
    · exact hu
    · exact hv
  have hne := hpin_st z hz
  -- Show `evalMA (pinMA S₀ S₁ (matSymbol M)) z` equals the 6-term quadratic!
  have hquad_eq : evalMA (pinMA S₀ S₁ (matSymbol M)) z =
      (M σB σB : ℂ) * x * y + (M σI σI : ℂ) * u * v +
      (M σA σA : ℂ) * x * v + (M σA' σA' : ℂ) * y * u +
      (M σA σA' : ℂ) * x * u + (M σA' σA : ℂ) * y * v := by
    unfold evalMA
    rw [Fintype.sum_equiv (finsetMapEquiv e4) _
      (fun T : Finset (Fin 4) ↦
        pinMA S₀ S₁ (matSymbol M) (T.map e4.symm.toEmbedding) *
          ∏ n ∈ T, (![x, y, u, v] : Fin 4 → ℂ) n)
      (fun T ↦ by
        simp only [finsetMapEquiv, Equiv.coe_fn_mk]
        have h1 : (T.map e4.toEmbedding).map e4.symm.toEmbedding = T := by
          ext a; simp
        rw [h1]
        congr 1
        rw [Finset.prod_map]
        rfl)]
    -- Only subsets `T : Finset (Fin 4)` of cardinality 2 can have nonzero coefficient (by `hwt`),
    -- since `S₁` has cardinality `Fintype.card ι - 2`!
    have hcardS₁ : S₁.card + 2 = Fintype.card ι := by
      have hB : B.card = I.card + 2 := by
        simp only [B]
        rw [Finset.card_insert_of_notMem (by simp [hij, hi]), Finset.card_insert_of_notMem hj]
      have hcomp : (Finset.univ.filter (· ∉ B)).card = Fintype.card ι - B.card := by
        have : Finset.univ.filter (· ∉ B) = Bᶜ := by ext k; simp
        rw [this, Finset.card_compl]
      have hBle : B.card ≤ Fintype.card ι := Finset.card_le_univ B
      simp only [S₁, Finset.card_disjSum, hcomp, hB]
      omega
    have hzero_card : ∀ T : Finset (Fin 4), T.card ≠ 2 →
        pinMA S₀ S₁ (matSymbol M) (T.map e4.symm.toEmbedding) = 0 := by
      intro T hT
      by_contra hne0
      have hdeg := matSymbol_homog hwt _ hne0
      have hdisjT :
          Disjoint S₁ ((T.map e4.symm.toEmbedding).map ⟨Subtype.val, Subtype.val_injective⟩) := by
        rw [Finset.disjoint_right]
        intro a ha
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at ha
        obtain ⟨b, _, rfl⟩ := ha
        exact fun h1 ↦ b.2 (Finset.mem_union_right S₀ h1)
      rw [Finset.card_union_of_disjoint hdisjT, Finset.card_map, Finset.card_map] at hdeg
      omega
    -- Sum over `Finset (Fin 4)` by keeping only the 6 two-element subsets!
    let S6 : Finset (Finset (Fin 4)) :=
      {{0, 1}, {2, 3}, {0, 3}, {1, 2}, {0, 2}, {1, 3}}
    have hsum6 : (∑ T : Finset (Fin 4),
        pinMA S₀ S₁ (matSymbol M) (T.map e4.symm.toEmbedding) *
          ∏ n ∈ T, (![x, y, u, v] : Fin 4 → ℂ) n) =
        ∑ T ∈ S6, pinMA S₀ S₁ (matSymbol M) (T.map e4.symm.toEmbedding) *
          ∏ n ∈ T, (![x, y, u, v] : Fin 4 → ℂ) n := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S6) fun T _ hT ↦ ?_
      have hne2 : T.card ≠ 2 := by
        intro hc2
        apply hT
        revert T hc2
        decide
      rw [hzero_card T hne2, zero_mul]
    rw [hsum6]
    have hS6_sum : ∀ F : Finset (Fin 4) → ℂ,
        ∑ T ∈ S6, F T =
          F {0, 1} + F {2, 3} + F {0, 3} + F {1, 2} + F {0, 2} + F {1, 3} := by
      intro F
      simp only [S6]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    rw [hS6_sum]
    -- Helper identifying `pinMA` on each 2-element subset `{a, b}` of `Fin 4`
    have hcoeff : ∀ (T : Finset (Fin 4)) (σ τ : ι → Bool),
        (∀ k, (Sum.inl k ∈ S₁ ∪ ((T.map e4.symm.toEmbedding).map
          ⟨Subtype.val, Subtype.val_injective⟩)) ↔ σ k = true) →
        (∀ k, (Sum.inr k ∉ S₁ ∪ ((T.map e4.symm.toEmbedding).map
          ⟨Subtype.val, Subtype.val_injective⟩)) ↔ τ k = true) →
        pinMA S₀ S₁ (matSymbol M) (T.map e4.symm.toEmbedding) = (M σ τ : ℂ) := by
      intro T σ τ hσ hτ
      simp only [pinMA, matSymbol]
      congr 1; congr 1
      · ext k; exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff]; exact hσ k)
      · ext k; exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff]; exact hτ k)
    have he0 : (e4.symm 0).1 = Sum.inl i := rfl
    have he1 : (e4.symm 1).1 = Sum.inl j := rfl
    have he2 : (e4.symm 2).1 = Sum.inr i := rfl
    have he3 : (e4.symm 3).1 = Sum.inr j := rfl
    have hmem_pair : ∀ (a b : Fin 4) (x : ι ⊕ ι),
        x ∈ (({a, b} : Finset (Fin 4)).map e4.symm.toEmbedding).map
          ⟨Subtype.val, Subtype.val_injective⟩ ↔
        x = (e4.symm a).1 ∨ x = (e4.symm b).1 := by
      intro a b x
      simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
        Function.Embedding.coeFn_mk, Equiv.toEmbedding_apply, exists_exists_and_eq_and]
      constructor
      · rintro ⟨n, (rfl | rfl), rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨a, Or.inl rfl, rfl⟩
        · exact ⟨b, Or.inr rfl, rfl⟩
    have hc01 : pinMA S₀ S₁ (matSymbol M) (({0, 1} : Finset (Fin 4)).map e4.symm.toEmbedding) =
        (M σB σB : ℂ) := hcoeff _ _ _ (fun k ↦ by
      rw [Finset.mem_union, hmem_pair, he0, he1]
      simp only [S₁, Finset.inl_mem_disjSum, Sum.inl.injEq, σB, decide_eq_true_eq,
        Finset.mem_insert]
      exact ⟨fun h ↦ by rcases h with hkI | (rfl | rfl) <;> simp [*],
        fun h ↦ by rcases h with rfl | (rfl | hkI) <;> simp [*]⟩) (fun k ↦ by
      rw [Finset.mem_union, hmem_pair, he0, he1]
      simp only [S₁, B, Finset.inr_mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and,
        reduceCtorEq, or_self, or_false, not_not, σB, decide_eq_true_eq])
    have hc23 : pinMA S₀ S₁ (matSymbol M) (({2, 3} : Finset (Fin 4)).map e4.symm.toEmbedding) =
        (M σI σI : ℂ) := hcoeff _ _ _ (fun k ↦ by
      rw [Finset.mem_union, hmem_pair, he2, he3]
      simp only [S₁, Finset.inl_mem_disjSum, reduceCtorEq, or_self, or_false, σI,
        decide_eq_true_eq]) (fun k ↦ by
      rw [Finset.mem_union, hmem_pair, he2, he3]
      simp only [S₁, B, Finset.inr_mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and,
        Sum.inr.injEq, σI, decide_eq_true_eq, Finset.mem_insert]
      by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hkI : k ∈ I <;>
        simp [hki, hkj, hkI, hi, hj])
    have hc03 : pinMA S₀ S₁ (matSymbol M) (({0, 3} : Finset (Fin 4)).map e4.symm.toEmbedding) =
        (M σA σA : ℂ) := hcoeff _ _ _ (fun k ↦ by
      rw [Finset.mem_union, hmem_pair, he0, he3]
      simp only [S₁, Finset.inl_mem_disjSum, Sum.inl.injEq, reduceCtorEq, or_false, σA,
        decide_eq_true_eq, Finset.mem_insert]
      exact or_comm) (fun k ↦ by
      rw [Finset.mem_union, hmem_pair, he0, he3]
      simp only [S₁, B, Finset.inr_mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and,
        Sum.inr.injEq, reduceCtorEq, false_or, σA, decide_eq_true_eq, Finset.mem_insert]
      by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hkI : k ∈ I <;>
        simp [hki, hkj, hkI, hi, hj, hij, hij.symm])
    have hc12 : pinMA S₀ S₁ (matSymbol M) (({1, 2} : Finset (Fin 4)).map e4.symm.toEmbedding) =
        (M σA' σA' : ℂ) := hcoeff _ _ _ (fun k ↦ by
      rw [Finset.mem_union, hmem_pair, he1, he2]
      simp only [S₁, Finset.inl_mem_disjSum, Sum.inl.injEq, reduceCtorEq, or_false, σA',
        decide_eq_true_eq, Finset.mem_insert]
      exact or_comm) (fun k ↦ by
      rw [Finset.mem_union, hmem_pair, he1, he2]
      simp only [S₁, B, Finset.inr_mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and,
        Sum.inr.injEq, reduceCtorEq, false_or, σA', decide_eq_true_eq, Finset.mem_insert]
      by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hkI : k ∈ I <;>
        simp [hki, hkj, hkI, hi, hj, hij, hij.symm])
    have hc02 : pinMA S₀ S₁ (matSymbol M) (({0, 2} : Finset (Fin 4)).map e4.symm.toEmbedding) =
        (M σA σA' : ℂ) := hcoeff _ _ _ (fun k ↦ by
      rw [Finset.mem_union, hmem_pair, he0, he2]
      simp only [S₁, Finset.inl_mem_disjSum, Sum.inl.injEq, reduceCtorEq, or_false, σA,
        decide_eq_true_eq, Finset.mem_insert]
      exact or_comm) (fun k ↦ by
      rw [Finset.mem_union, hmem_pair, he0, he2]
      simp only [S₁, B, Finset.inr_mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and,
        Sum.inr.injEq, reduceCtorEq, false_or, σA', decide_eq_true_eq, Finset.mem_insert]
      by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hkI : k ∈ I <;>
        simp [hki, hkj, hkI, hi, hj, hij, hij.symm])
    have hc13 : pinMA S₀ S₁ (matSymbol M) (({1, 3} : Finset (Fin 4)).map e4.symm.toEmbedding) =
        (M σA' σA : ℂ) := hcoeff _ _ _ (fun k ↦ by
      rw [Finset.mem_union, hmem_pair, he1, he3]
      simp only [S₁, Finset.inl_mem_disjSum, Sum.inl.injEq, reduceCtorEq, or_false, σA',
        decide_eq_true_eq, Finset.mem_insert]
      exact or_comm) (fun k ↦ by
      rw [Finset.mem_union, hmem_pair, he1, he3]
      simp only [S₁, B, Finset.inr_mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and,
        Sum.inr.injEq, reduceCtorEq, false_or, σA, decide_eq_true_eq, Finset.mem_insert]
      by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hkI : k ∈ I <;>
        simp [hki, hkj, hkI, hi, hj, hij, hij.symm])
    rw [hc01, hc23, hc03, hc12, hc02, hc13]
    have hnd : ∀ (a b : Fin 4), a ≠ b →
        ∏ n ∈ ({a, b} : Finset (Fin 4)), (![x, y, u, v] : Fin 4 → ℂ) n =
          (![x, y, u, v] : Fin 4 → ℂ) a * (![x, y, u, v] : Fin 4 → ℂ) b := fun a b hab ↦ by
      rw [Finset.prod_pair hab]
    rw [hnd 0 1 (by decide), hnd 2 3 (by decide), hnd 0 3 (by decide),
        hnd 1 2 (by decide), hnd 0 2 (by decide), hnd 1 3 (by decide)]
    change (M σB σB : ℂ) * (x * y) + (M σI σI : ℂ) * (u * v) +
        (M σA σA : ℂ) * (x * v) + (M σA' σA' : ℂ) * (y * u) +
        (M σA σA' : ℂ) * (x * u) + (M σA' σA : ℂ) * (y * v) = _
    ring
  rwa [← hquad_eq]

/-- Corollary: `√(a b) ≤ √(p q) + c` and `c² ≤ a b` imply `a b - c² ≤ 2 √(p q a b)`. -/
theorem minor_det_bound_of_sqrt_bound {p q a b c : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsqrt : Real.sqrt (a * b) ≤ Real.sqrt (p * q) + c) (hpsd : c ^ 2 ≤ a * b) :
    a * b - c ^ 2 ≤ 2 * Real.sqrt (p * q * a * b) := by
  have hcle : c ≤ Real.sqrt (a * b) := by
    rw [← Real.sqrt_sq hc]
    exact Real.sqrt_le_sqrt hpsd
  have hfac : a * b - c ^ 2 = (Real.sqrt (a * b) - c) * (Real.sqrt (a * b) + c) := by
    nlinarith [Real.sq_sqrt (mul_nonneg ha hb)]
  rw [hfac]
  calc (Real.sqrt (a * b) - c) * (Real.sqrt (a * b) + c)
      ≤ Real.sqrt (p * q) * (Real.sqrt (a * b) + Real.sqrt (a * b)) := by
        refine mul_le_mul (by linarith) (by linarith) (by positivity) (Real.sqrt_nonneg _)
    _ = 2 * (Real.sqrt (p * q) * Real.sqrt (a * b)) := by ring
    _ = 2 * Real.sqrt (p * q * a * b) := by
        rw [← Real.sqrt_mul (mul_nonneg hp hq), ← mul_assoc]

end Multiaffine

end Leaderboard.TripletFirst
