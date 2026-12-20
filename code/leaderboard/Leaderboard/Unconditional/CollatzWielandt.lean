/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import CertifiedGaps.Spectral.TraceBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Collatz–Wielandt stoquastic trace bounds

For a real symmetric matrix `M` with nonpositive off-diagonal entries (`M s t ≤ 0` for `s ≠ t`),
any excluded set `B` of basis states, and any positive weight vector `w` on `Bᶜ`, the elementary
sum-of-squares inequality yields the Loewner bound

  `qform (M.map Complex.ofReal) x ≥ ∑ s ∈ Bᶜ, μ s * ‖x s‖ ^ 2`

for every vector `x` vanishing on `B`, where `μ s = (∑ t ∈ Bᶜ, M s t * w t) / w s`
(`stoquastic_qform_ge`). Combined with `Spectral.eigCount_le_card_of_vanishing` and
`Spectral.sum_le_sum_of_countBelow_le`, a single ground-state residual witness and a single
positive vector `w` on `univ.erase s₀` yield a two-sided enclosure of the Gibbs partition
function `∑ i, exp (-(β * λᵢ))` (`trace_le_of_ground_and_stoquastic`).
-/

open Matrix CertifiedGaps CertifiedGaps.Spectral Real

namespace Leaderboard.Unconditional

section Stoquastic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weighted AM–GM for complex scalars: for `a, b > 0`,
`2 * Re (conj z * w) ≤ (b / a) * ‖z‖² + (a / b) * ‖w‖²`. -/
theorem two_re_conj_mul_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z w : ℂ) :
    2 * (star z * w).re ≤ (b / a) * ‖z‖ ^ 2 + (a / b) * ‖w‖ ^ 2 := by
  have hsq : 0 ≤ ‖(b : ℂ) * z - (a : ℂ) * w‖ ^ 2 := sq_nonneg _
  have hexp : ‖(b : ℂ) * z - (a : ℂ) * w‖ ^ 2 =
      b ^ 2 * ‖z‖ ^ 2 + a ^ 2 * ‖w‖ ^ 2 - 2 * a * b * (star z * w).re := by
    have h1 : ‖(b : ℂ) * z - (a : ℂ) * w‖ ^ 2 =
        Complex.normSq ((b : ℂ) * z - (a : ℂ) * w) := Complex.sq_norm _
    rw [h1, Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_mul,
      Complex.normSq_ofReal, Complex.normSq_ofReal, Complex.sq_norm, Complex.sq_norm]
    have h2 : (((b : ℂ) * z) * (starRingEnd ℂ) ((a : ℂ) * w)).re = a * b * (star z * w).re := by
      simp only [map_mul, Complex.conj_ofReal, Complex.star_def]
      have hconj : ((z * (starRingEnd ℂ) w)).re = ((starRingEnd ℂ) z * w).re := by
        rw [← Complex.conj_re (z * (starRingEnd ℂ) w), map_mul, RingHomCompTriple.comp_apply,
          RingHom.id_apply]
      rw [show (b : ℂ) * z * ((a : ℂ) * (starRingEnd ℂ) w) =
          ((a * b : ℝ) : ℂ) * (z * (starRingEnd ℂ) w) by push_cast; ring,
        Complex.re_ofReal_mul, hconj]
    rw [h2]; ring
  have hab : 0 < a * b := mul_pos ha hb
  have hmain : 2 * a * b * (star z * w).re ≤ b ^ 2 * ‖z‖ ^ 2 + a ^ 2 * ‖w‖ ^ 2 := by linarith
  have hdiv : (2 * a * b * (star z * w).re) / (a * b) ≤
      (b ^ 2 * ‖z‖ ^ 2 + a ^ 2 * ‖w‖ ^ 2) / (a * b) :=
    div_le_div_of_nonneg_right hmain hab.le
  have hl : (2 * a * b * (star z * w).re) / (a * b) = 2 * (star z * w).re := by
    field_simp [ha.ne', hb.ne']
  have hr : (b ^ 2 * ‖z‖ ^ 2 + a ^ 2 * ‖w‖ ^ 2) / (a * b) =
      (b / a) * ‖z‖ ^ 2 + (a / b) * ‖w‖ ^ 2 := by
    field_simp [ha.ne', hb.ne']
  linarith

/-- The Collatz–Wielandt lower bound `(∑ t ∈ S, M s t * w t) / w s` on a subset `S`. -/
noncomputable def cwBound (M : Matrix ι ι ℝ) (S : Finset ι) (w : ι → ℝ) (s : ι) : ℝ :=
  (∑ t ∈ S, M s t * w t) / w s

/-- **Collatz–Wielandt stoquastic Loewner bound.** For a real symmetric matrix `M` with nonpositive
off-diagonal entries, any excluded set `B`, and any positive vector `w` on `S = univ \ B`, the
quadratic form on vectors vanishing on `B` is bounded below by the diagonal form `cwBound M S w`. -/
theorem stoquastic_qform_ge (M : Matrix ι ι ℝ) (hsymm : ∀ s t, M s t = M t s)
    (hstoq : ∀ s t, s ≠ t → M s t ≤ 0) (B : Finset ι) (w : ι → ℝ)
    (hw : ∀ s ∈ Finset.univ \ B, 0 < w s) (x : ι → ℂ) (hx : ∀ s ∈ B, x s = 0) :
    ∑ s ∈ Finset.univ \ B, cwBound M (Finset.univ \ B) w s * ‖x s‖ ^ 2 ≤
      qform (M.map Complex.ofReal) x := by
  set S := Finset.univ \ B
  have hvan : ∀ s, s ∉ S → x s = 0 := fun s hs ↦ hx s (by simpa [S] using hs)
  -- Expand `qform` restricted to `S × S`.
  have hq : qform (M.map Complex.ofReal) x =
      ∑ s ∈ S, ∑ t ∈ S, M s t * (star (x s) * x t).re := by
    simp only [qform, dotProduct, mulVec, Pi.star_apply, Matrix.map_apply, RCLike.re_to_complex,
      Complex.re_sum, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun s _ hs ↦ by simp [hvan s hs])]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun t _ ht ↦ by simp [hvan t ht])]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [show star (x s) * ((M s t : ℂ) * x t) = (M s t : ℂ) * (star (x s) * x t) by ring,
      Complex.re_ofReal_mul]
  rw [hq]
  -- Pointwise lower bound on each `(s, t) ∈ S × S`.
  have hterm : ∀ s ∈ S, ∀ t ∈ S,
      (1 / 2 : ℝ) * M s t * ((w t / w s) * ‖x s‖ ^ 2 + (w s / w t) * ‖x t‖ ^ 2) ≤
        M s t * (star (x s) * x t).re := by
    intro s hs t ht
    by_cases hst : s = t
    · subst hst
      have hws : w s ≠ 0 := (hw s hs).ne'
      have hre : (star (x s) * x s).re = ‖x s‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp
      rw [hre, div_self hws]; ring_nf; rfl
    · have hle := two_re_conj_mul_le (hw s hs) (hw t ht) (x s) (x t)
      have hM := hstoq s t hst
      nlinarith
  have hsum := Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun t ht ↦ hterm s hs t ht
  refine le_trans ?_ hsum
  -- Symmetrize the double sum using `M s t = M t s`.
  have hsplit :
      ∑ s ∈ S, ∑ t ∈ S,
          (1 / 2 : ℝ) * M s t * ((w t / w s) * ‖x s‖ ^ 2 + (w s / w t) * ‖x t‖ ^ 2) =
      (1 / 2 : ℝ) * (∑ s ∈ S, ∑ t ∈ S, M s t * (w t / w s) * ‖x s‖ ^ 2) +
      (1 / 2 : ℝ) * (∑ s ∈ S, ∑ t ∈ S, M s t * (w s / w t) * ‖x t‖ ^ 2) := by
    have h1 : ∑ s ∈ S, ∑ t ∈ S, (1 / 2 : ℝ) * M s t * (w t / w s * ‖x s‖ ^ 2) =
        (1 / 2 : ℝ) * ∑ s ∈ S, ∑ t ∈ S, M s t * (w t / w s) * ‖x s‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
    have h2 : ∑ s ∈ S, ∑ t ∈ S, (1 / 2 : ℝ) * M s t * (w s / w t * ‖x t‖ ^ 2) =
        (1 / 2 : ℝ) * ∑ s ∈ S, ∑ t ∈ S, M s t * (w s / w t) * ‖x t‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
    simp only [mul_add, Finset.sum_add_distrib, h1, h2]
  have hswap :
      ∑ s ∈ S, ∑ t ∈ S, M s t * (w s / w t) * ‖x t‖ ^ 2 =
      ∑ s ∈ S, ∑ t ∈ S, M s t * (w t / w s) * ‖x s‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hsymm t s]
  rw [hsplit, hswap]
  have hcomb :
      (1 / 2 : ℝ) * (∑ s ∈ S, ∑ t ∈ S, M s t * (w t / w s) * ‖x s‖ ^ 2) +
      (1 / 2 : ℝ) * (∑ s ∈ S, ∑ t ∈ S, M s t * (w t / w s) * ‖x s‖ ^ 2) =
      ∑ s ∈ S, cwBound M S w s * ‖x s‖ ^ 2 := by
    rw [show ∀ a : ℝ, (1 / 2) * a + (1 / 2) * a = a by intro a; ring]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [cwBound, ← Finset.sum_mul, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hcomb]

/-- **Eigenvalue count bound** from a Collatz–Wielandt vector `w` on `S = univ \ B`. -/
theorem eigCount_le_of_stoquastic {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (M : Matrix ι ι ℝ) (hHM : H = M.map Complex.ofReal)
    (hsymm : ∀ s t, M s t = M t s) (hstoq : ∀ s t, s ≠ t → M s t ≤ 0)
    (B : Finset ι) (w : ι → ℝ) (hw : ∀ s ∈ Finset.univ \ B, 0 < w s) (t : ℝ) :
    eigCount hH t ≤ B.card + countBelow (Finset.univ \ B) (cwBound M (Finset.univ \ B) w) t := by
  set S := Finset.univ \ B
  set μ := cwBound M S w
  set B' := B ∪ S.filter fun s ↦ μ s < t
  have hdisj : Disjoint B (S.filter fun s ↦ μ s < t) := by
    rw [Finset.disjoint_left]
    intro s hsB hsF
    exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hsF).1).2 hsB
  have hcard : B'.card = B.card + countBelow S μ t := by
    rw [Finset.card_union_of_disjoint hdisj, countBelow]
  rw [← hcard]
  refine eigCount_le_card_of_vanishing hH B' fun x hx ↦ ?_
  have hxB : ∀ s ∈ B, x s = 0 := fun s hs ↦ hx s (Finset.mem_union_left _ hs)
  rw [hHM]
  refine le_trans ?_ (stoquastic_qform_ge M hsymm hstoq B w hw x hxB)
  rw [nsq_eq_sum, Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun s _ hs ↦ by
    have : s ∈ B := by simpa [S] using hs
    simp [hxB s this])]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  by_cases hlt : μ s < t
  · have : s ∈ B' := Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hs, hlt⟩)
    simp [hx s this]
  · exact mul_le_mul_of_nonneg_right (not_lt.1 hlt) (sq_nonneg _)

/-- **Gibbs trace upper bound** from one ground-state eigenvalue in `[a₀, b₀]` and a
Collatz–Wielandt vector `w` on `univ.erase s₀` whose bounds `μ s` all lie strictly above `b₀`. -/
theorem trace_le_of_ground_and_stoquastic {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (M : Matrix ι ι ℝ) (hHM : H = M.map Complex.ofReal)
    (hsymm : ∀ s t, M s t = M t s) (hstoq : ∀ s t, s ≠ t → M s t ≤ 0)
    (s₀ : ι) (w : ι → ℝ) (hw : ∀ s ∈ Finset.univ.erase s₀, 0 < w s)
    {a₀ b₀ ρ β : ℝ} (hβ : 0 ≤ β)
    (h0 : ∃ i₀, a₀ ≤ hH.eigenvalues i₀ ∧ hH.eigenvalues i₀ ≤ b₀)
    (hbρ : b₀ < ρ)
    (hμ : ∀ s ∈ Finset.univ.erase s₀, ρ ≤ cwBound M (Finset.univ.erase s₀) w s) :
    ∑ i, exp (-(β * hH.eigenvalues i)) ≤
      exp (-(β * a₀)) + ∑ s ∈ Finset.univ.erase s₀,
        exp (-(β * cwBound M (Finset.univ.erase s₀) w s)) := by
  have hS : Finset.univ \ ({s₀} : Finset ι) = Finset.univ.erase s₀ := by
    ext s; simp [and_comm]
  set S := Finset.univ.erase s₀
  set μ := cwBound M S w
  have hcount : ∀ t, countBelow Finset.univ hH.eigenvalues t ≤ 1 + countBelow S μ t := by
    intro t
    have h := eigCount_le_of_stoquastic hH M hHM hsymm hstoq {s₀} w (by simpa [hS] using hw) t
    simpa [eigCount, hS] using h
  -- Every eigenvalue is at least `a₀`: at most one eigenvalue lies below `ρ`, and `i₀` is one.
  obtain ⟨i₀, ha₀, hb₀⟩ := h0
  have hge_a0 : ∀ i, a₀ ≤ hH.eigenvalues i := by
    intro i
    by_cases hi : i = i₀
    · exact hi ▸ ha₀
    · have hcρ : countBelow Finset.univ hH.eigenvalues ρ ≤ 1 := by
        have h0c : countBelow S μ ρ = 0 := countBelow_eq_zero hμ
        linarith [hcount ρ]
      by_contra hlt
      push Not at hlt
      have hpair : ({i₀, i} : Finset ι) ⊆ Finset.univ.filter (fun j ↦ hH.eigenvalues j < ρ) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hj with rfl | rfl <;> linarith
      have h2 : ({i₀, i} : Finset ι).card = 2 := Finset.card_pair (Ne.symm hi)
      have := (Finset.card_le_card hpair).trans hcρ
      omega
  -- Compare `hH.eigenvalues` with `f s = if s = s₀ then a₀ else μ s`.
  let f : ι → ℝ := fun s ↦ if s = s₀ then a₀ else μ s
  have hf_sum : ∑ s, exp (-(β * f s)) = exp (-(β * a₀)) + ∑ s ∈ S, exp (-(β * μ s)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
    congr 1
    · simp [f]
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      simp [f, (Finset.mem_erase.1 hs).1]
  rw [← hf_sum]
  refine sum_le_sum_of_countBelow_le (f := fun x ↦ exp (-(β * x)))
    (fun x y hxy ↦ exp_le_exp.2 (by nlinarith))
    (fun _ ↦ (exp_pos _).le) Finset.univ hH.eigenvalues Finset.univ f fun t ↦ ?_
  by_cases ht : t ≤ a₀
  · rw [countBelow_eq_zero fun i _ ↦ ht.trans (hge_a0 i)]
    exact Nat.zero_le _
  · push Not at ht
    have hft : countBelow Finset.univ f t = 1 + countBelow S μ t := by
      have hmem : s₀ ∈ Finset.univ.filter fun s ↦ f s < t := by
        simp [f, ht]
      rw [countBelow, ← Finset.card_erase_add_one hmem, add_comm]
      congr 1
      rw [countBelow]
      congr 1
      ext s
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S]
      constructor
      · rintro ⟨hne, hlt⟩; exact ⟨⟨hne, trivial⟩, by simpa [f, hne] using hlt⟩
      · rintro ⟨⟨hne, _⟩, hlt⟩; exact ⟨hne, by simpa [f, hne] using hlt⟩
    rw [hft]
    exact hcount t

/-- **Gibbs trace lower bound** from a single eigenvalue at most `b₀`. -/
theorem trace_ge_of_ground {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {b₀ β : ℝ} (hβ : 0 ≤ β)
    (h0 : ∃ i₀, hH.eigenvalues i₀ ≤ b₀) :
    exp (-(β * b₀)) ≤ ∑ i, exp (-(β * hH.eigenvalues i)) := by
  obtain ⟨i₀, hb₀⟩ := h0
  calc exp (-(β * b₀)) ≤ exp (-(β * hH.eigenvalues i₀)) := exp_le_exp.2 (by nlinarith)
    _ ≤ ∑ i, exp (-(β * hH.eigenvalues i)) :=
      Finset.single_le_sum (f := fun i ↦ exp (-(β * hH.eigenvalues i)))
        (fun i _ ↦ (exp_pos _).le) (Finset.mem_univ i₀)

/-- Rational upper bound on `exp (-1 / 16)`: `(10^8 / 93941307)^16 < 2.7182818283 < exp 1`. -/
theorem exp_neg_one_sixteenth_le : exp (-(1 / 16 : ℝ)) ≤ 93941307 / 10 ^ 8 := by
  have h2 : (0 : ℝ) < (93941307 / 10 ^ 8 : ℝ) := by norm_num
  have hpow : exp (-(1 / 16 : ℝ)) ^ 16 ≤ (93941307 / 10 ^ 8 : ℝ) ^ 16 := by
    rw [← exp_nat_mul]
    have hmul : (16 : ℕ) * (-(1 / 16 : ℝ)) = -1 := by norm_num
    rw [hmul, exp_neg, ← one_div]
    have he : (2.7182818283 : ℝ) ≤ exp 1 := exp_one_gt_d9.le
    have hnum : (1 : ℝ) / 2.7182818283 ≤ (93941307 / 10 ^ 8 : ℝ) ^ 16 := by norm_num
    exact (one_div_le_one_div_of_le (by norm_num) he).trans hnum
  exact le_of_pow_le_pow_left₀ (by norm_num : 16 ≠ 0) h2.le hpow

/-- Bucket exponential bound: if `k / 16 ≤ x`, then `exp (-x) ≤ (93941307 / 10^8)^k`. -/
theorem exp_neg_le_of_bucket16 {x : ℝ} {k : ℕ} (hk : (k : ℝ) / 16 ≤ x) :
    exp (-x) ≤ (93941307 / 10 ^ 8 : ℝ) ^ k := by
  calc exp (-x) ≤ exp (-((k : ℝ) / 16)) := exp_le_exp.2 (by linarith)
    _ = exp ((k : ℕ) * (-(1 / 16 : ℝ))) := by congr 1; ring
    _ = exp (-(1 / 16 : ℝ)) ^ k := exp_nat_mul _ _
    _ ≤ (93941307 / 10 ^ 8 : ℝ) ^ k :=
      pow_le_pow_left₀ (exp_pos _).le exp_neg_one_sixteenth_le k

/-- Cubic Taylor lower bound on `exp (-x)` for `x ≥ 0`:
`1 - x + x^2 / 2 - x^3 / 6 ≤ exp (-x)`. -/
theorem exp_neg_ge_cubic {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ exp (-x) := by
  let g₁ : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - exp (-t)
  have hg₁_deriv : ∀ t : ℝ, HasDerivAt g₁ (exp (-t) - (1 - t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2) (-1 + t) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)
      convert h using 1
      · funext s; simp
      · norm_num
    have h2 : HasDerivAt (fun s : ℝ ↦ exp (-s)) (-exp (-t)) t := by
      have h := (hasDerivAt_id t).neg.exp
      convert h using 1
      · funext s; simp
      · simp
    convert h1.sub h2 using 1
    ring
  have hg₁_nonneg : ∀ t ≥ 0, 0 ≤ g₁ t := fun t ht ↦ by
    have hmono : MonotoneOn g₁ (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ ↦ (hg₁_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hg₁_deriv s).differentiableAt.differentiableWithinAt)
        (fun s _ ↦ by rw [(hg₁_deriv s).deriv]; linarith [add_one_le_exp (-s)])
    have h0 : g₁ 0 = 0 := by simp [g₁]
    linarith [hmono (Set.mem_Ici.2 (le_refl (0 : ℝ))) ht ht]
  let g₂ : ℝ → ℝ := fun t ↦ exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  have hg₂_deriv : ∀ t : ℝ, HasDerivAt g₂ (g₁ t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ exp (-s)) (-exp (-t)) t := by
      have h := (hasDerivAt_id t).neg.exp
      convert h using 1
      · funext s; simp
      · simp
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2 - s ^ 3 / 6)
        (-1 + t - t ^ 2 / 2) t := by
      have h := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)
      convert h using 1
      · funext s; simp
      · norm_num; ring
    convert h1.sub h2 using 1
    simp [g₁]; ring
  have hmono₂ : MonotoneOn g₂ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hg₂_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg₂_deriv s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hg₂_deriv s).deriv]; exact hg₁_nonneg s (interior_subset hs))
  have h0 : g₂ 0 = 0 := by simp [g₂]
  have := hmono₂ (Set.mem_Ici.2 (le_refl (0 : ℝ))) hx hx
  dsimp [g₂] at this h0
  linarith

/-- Purity ratio step with the cubic lower bound on `exp (-x)`: from `0 ≤ x`,
`Z₁ ≤ A (1 + T)` with `T ≤ t`, and `A² e^{-x} ≤ Z₂`, we obtain
`(1 - x + x^2 / 2 - x^3 / 6) / (1 + t)² ≤ Z₂ / Z₁²`. -/
theorem ratio_ge_of_bounds_cubic {Z₁ Z₂ A x T t : ℝ} (hA : 0 < A) (hZ₁ : 0 < Z₁) (hx0 : 0 ≤ x)
    (h₁ : Z₁ ≤ A * (1 + T)) (h₂ : A ^ 2 * exp (-x) ≤ Z₂) (hT : 0 ≤ T) (hTt : T ≤ t) :
    (1 - x + x ^ 2 / 2 - x ^ 3 / 6) / (1 + t) ^ 2 ≤ Z₂ / Z₁ ^ 2 := by
  set c := 1 - x + x ^ 2 / 2 - x ^ 3 / 6
  have hx : c ≤ exp (-x) := exp_neg_ge_cubic hx0
  have hZ : Z₁ ^ 2 ≤ A ^ 2 * (1 + t) ^ 2 := by
    rw [← mul_pow]; gcongr; linarith [mul_le_mul_of_nonneg_left hTt hA.le]
  have ht : 0 < 1 + t := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  by_cases hc : c ≤ 0
  · nlinarith [sq_nonneg Z₁, exp_pos (-x), sq_nonneg A, sq_nonneg (1 + t)]
  · calc c * Z₁ ^ 2 ≤ c * (A ^ 2 * (1 + t) ^ 2) := by gcongr; linarith
      _ ≤ exp (-x) * A ^ 2 * (1 + t) ^ 2 := by nlinarith [sq_nonneg A, sq_nonneg (1 + t)]
      _ ≤ Z₂ * (1 + t) ^ 2 := by nlinarith [sq_nonneg (1 + t)]

end Stoquastic

end Leaderboard.Unconditional
