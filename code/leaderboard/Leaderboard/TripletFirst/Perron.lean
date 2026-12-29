/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.Chain
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Symmetric Perron–Frobenius, Johnson Graph, and Cauchy–Binet Minor Asymptotics

This module proves the linear-algebraic and combinatorial ingredients of Theorem 1
(`Triplet first`):

1. **Symmetric Perron–Frobenius** (`perron_top_eigenvector_pos`, `perron_top_eigenvalue_simple`):
   every real symmetric matrix with strictly positive entries has a simple strictly positive top
   eigenvalue whose unit eigenvector has all entries strictly positive.
2. **Johnson graph connectivity & rank-2 Cauchy–Binet** (`exists_adjacent_det_ne_zero`,
   `cauchy_binet_minor`): for a strictly positive real symmetric PSD matrix `M` on the weight-`k`
   sector `{σ : ι → Bool // wt σ = k}`, there is an adjacent pair `A = I ∪ {i}`, `A' = I ∪ {j}`
   whose `2 × 2` minor of `M ^ r` is bounded below by `η * (μ₀ * μ₁) ^ r` with `η > 0`.
3. **Bucket-brigade irreducibility** (`strand_sector_reachable`, `exp_pos_of_reachable`):
   on any connected strand graph, single-edge `(true, false) ↔ (false, true)` hops connect all
   configurations of the same Hamming weight, so `exp (r • A)` has strictly positive entries on
   each fixed-weight sector.
-/

open scoped BigOperators Matrix
open Filter Topology

namespace Leaderboard.TripletFirst

/-! ### 1. Spectral expansion and Rayleigh quotient for real symmetric matrices -/

section Spectral

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Real spectral expansion of `M *ᵥ v` in the orthonormal eigenbasis of a Hermitian matrix `M`. -/
lemma mulVec_eq_sum_eigenbasis {M : Matrix α α ℝ} (hM : M.IsHermitian) (v : α → ℝ) :
    M *ᵥ v = fun i ↦
      ∑ k : α, hM.eigenvalues k *
        (∑ j : α, (hM.eigenvectorBasis k : EuclideanSpace ℝ α) j * v j) *
        (hM.eigenvectorBasis k : EuclideanSpace ℝ α) i := by
  let U : Matrix α α ℝ := (hM.eigenvectorUnitary : Matrix α α ℝ)
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
    have h := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  ext i
  conv_lhs => rw [hspec]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hUi : U i k = (hM.eigenvectorBasis k : EuclideanSpace ℝ α) i := rfl
  have hUj : U j k = (hM.eigenvectorBasis k : EuclideanSpace ℝ α) j := rfl
  rw [hUi, hUj]
  ring

/-- Spectral expansion of the quadratic form `dotProduct v (M *ᵥ v)`. -/
lemma dotProduct_mulVec_spectral {M : Matrix α α ℝ} (hM : M.IsHermitian) (v : α → ℝ) :
    dotProduct v (M *ᵥ v) =
      ∑ k : α, hM.eigenvalues k *
        (∑ j : α, (hM.eigenvectorBasis k : EuclideanSpace ℝ α) j * v j) ^ 2 := by
  rw [mulVec_eq_sum_eigenbasis hM v]
  simp only [dotProduct]
  have hstep : ∀ i : α, v i * (∑ k : α, hM.eigenvalues k *
      (∑ j : α, (hM.eigenvectorBasis k : EuclideanSpace ℝ α) j * v j) *
      (hM.eigenvectorBasis k : EuclideanSpace ℝ α) i) =
      ∑ k : α, v i * (hM.eigenvalues k *
        (∑ j : α, (hM.eigenvectorBasis k : EuclideanSpace ℝ α) j * v j) *
        (hM.eigenvectorBasis k : EuclideanSpace ℝ α) i) := fun i ↦ Finset.mul_sum _ _ _
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set c : ℝ := ∑ j : α, (hM.eigenvectorBasis k : EuclideanSpace ℝ α) j * v j
  calc ∑ i : α, v i * (hM.eigenvalues k * c * (hM.eigenvectorBasis k : EuclideanSpace ℝ α) i)
      = hM.eigenvalues k * c * ∑ i : α, (hM.eigenvectorBasis k : EuclideanSpace ℝ α) i * v i := by
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = hM.eigenvalues k * c ^ 2 := by rw [sq, mul_assoc]

/-- Parseval identity for the orthonormal eigenbasis. -/
lemma parseval_eigenbasis {M : Matrix α α ℝ} (hM : M.IsHermitian) (v : α → ℝ) :
    dotProduct v v =
      ∑ k : α, (∑ j : α, (hM.eigenvectorBasis k : EuclideanSpace ℝ α) j * v j) ^ 2 := by
  let U : Matrix α α ℝ := (hM.eigenvectorUnitary : Matrix α α ℝ)
  have hUUT : U * Uᵀ = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hdot : dotProduct v v = dotProduct (Uᵀ *ᵥ v) (Uᵀ *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hUUT,
      Matrix.one_mulVec]
  rw [hdot]
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, sq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hUk : ∀ j, U j k = (hM.eigenvectorBasis k : EuclideanSpace ℝ α) j := fun _ ↦ rfl
  simp_rw [hUk]

/-- Spectral expansion of matrix powers `(M ^ r) i j` for `r : ℕ`. -/
lemma pow_apply_spectral {M : Matrix α α ℝ} (hM : M.IsHermitian) (r : ℕ) (i j : α) :
    (M ^ r) i j =
      ∑ k : α, hM.eigenvalues k ^ r *
        (hM.eigenvectorBasis k : EuclideanSpace ℝ α) i *
        (hM.eigenvectorBasis k : EuclideanSpace ℝ α) j := by
  let U : Matrix α α ℝ := (hM.eigenvectorUnitary : Matrix α α ℝ)
  have hUUT : U * Uᵀ = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hUTU : Uᵀ * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
    have h := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hpow : ∀ n : ℕ, M ^ n = U * Matrix.diagonal (fun k ↦ hM.eigenvalues k ^ n) * Uᵀ := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero]
      have hd1 : Matrix.diagonal (fun _ : α ↦ (1 : ℝ)) = 1 := Matrix.diagonal_one
      rw [hd1, Matrix.mul_one, hUUT]
    | succ n ih =>
      rw [pow_succ, ih]
      conv_lhs => rhs; rw [hspec]
      calc U * Matrix.diagonal (fun k ↦ hM.eigenvalues k ^ n) * Uᵀ *
            (U * Matrix.diagonal hM.eigenvalues * Uᵀ)
          = U * Matrix.diagonal (fun k ↦ hM.eigenvalues k ^ n) * (Uᵀ * U) *
              Matrix.diagonal hM.eigenvalues * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun k ↦ hM.eigenvalues k ^ n) *
              Matrix.diagonal hM.eigenvalues) * Uᵀ := by
              rw [hUTU, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k ↦ hM.eigenvalues k ^ (n + 1)) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              rfl
  rw [hpow r]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hUi : U i k = (hM.eigenvectorBasis k : EuclideanSpace ℝ α) i := rfl
  have hUj : U j k = (hM.eigenvectorBasis k : EuclideanSpace ℝ α) j := rfl
  rw [hUi, hUj]
  ring

/-- Sum of squares of eigenbasis entries at a fixed coordinate `i` equals `1`. -/
lemma sum_sq_eigenvectorBasis_apply {M : Matrix α α ℝ} (hM : M.IsHermitian) (i : α) :
    ∑ k : α, (hM.eigenvectorBasis k : EuclideanSpace ℝ α) i ^ 2 = 1 := by
  have h := pow_apply_spectral hM 0 i i
  simp only [pow_zero, Matrix.one_apply_eq, one_mul] at h
  simpa [sq] using h.symm

/-- Rayleigh quotient bound: `dotProduct v (M *ᵥ v) ≤ λ_max * dotProduct v v`. -/
lemma rayleigh_le_max [Nonempty α] {M : Matrix α α ℝ} (hM : M.IsHermitian) (v : α → ℝ) :
    let lamMax := Finset.univ.sup' Finset.univ_nonempty hM.eigenvalues
    dotProduct v (M *ᵥ v) ≤ lamMax * dotProduct v v := by
  intro lamMax
  rw [dotProduct_mulVec_spectral hM v, parseval_eigenbasis hM v, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (Finset.le_sup' hM.eigenvalues (Finset.mem_univ k)) (sq_nonneg _)

/-- Equality in Rayleigh quotient forces `v` to be an eigenvector with eigenvalue `λ_max`. -/
lemma mulVec_eq_of_rayleigh_eq [Nonempty α] {M : Matrix α α ℝ} (hM : M.IsHermitian) {v : α → ℝ}
    (heq : dotProduct v (M *ᵥ v) =
      Finset.univ.sup' Finset.univ_nonempty hM.eigenvalues * dotProduct v v) :
    M *ᵥ v = Finset.univ.sup' Finset.univ_nonempty hM.eigenvalues • v := by
  set lamMax := Finset.univ.sup' Finset.univ_nonempty hM.eigenvalues
  rw [dotProduct_mulVec_spectral hM v, parseval_eigenbasis hM v, Finset.mul_sum] at heq
  have hdiff0 : ∑ k : α, (lamMax - hM.eigenvalues k) *
      (∑ j : α, (hM.eigenvectorBasis k : EuclideanSpace ℝ α) j * v j) ^ 2 = 0 := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    linarith
  have hterm0 : ∀ k : α, (lamMax - hM.eigenvalues k) *
      (∑ j : α, (hM.eigenvectorBasis k : EuclideanSpace ℝ α) j * v j) ^ 2 = 0 := by
    have hnn : ∀ k ∈ (Finset.univ : Finset α),
        0 ≤ (lamMax - hM.eigenvalues k) *
          (∑ j : α, (hM.eigenvectorBasis k : EuclideanSpace ℝ α) j * v j) ^ 2 := fun k _ ↦
      mul_nonneg (sub_nonneg.mpr (Finset.le_sup' hM.eigenvalues (Finset.mem_univ k))) (sq_nonneg _)
    intro k
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff0 k (Finset.mem_univ k)
  -- Expand both `M *ᵥ v` and `lamMax • v` in the eigenbasis
  have hI : v = fun i ↦
      ∑ k : α, (∑ j : α, (hM.eigenvectorBasis k : EuclideanSpace ℝ α) j * v j) *
        (hM.eigenvectorBasis k : EuclideanSpace ℝ α) i := by
    let U : Matrix α α ℝ := (hM.eigenvectorUnitary : Matrix α α ℝ)
    have hUUT : U * Uᵀ = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
    have hv : v = (U * Uᵀ) *ᵥ v := by rw [hUUT, Matrix.one_mulVec]
    conv_lhs => rw [hv]
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hUi : U i k = (hM.eigenvectorBasis k : EuclideanSpace ℝ α) i := rfl
    have hUj : U j k = (hM.eigenvectorBasis k : EuclideanSpace ℝ α) j := rfl
    rw [hUi, hUj]; ring
  ext i
  rw [mulVec_eq_sum_eigenbasis hM v, Pi.smul_apply, smul_eq_mul]
  conv_rhs => rw [hI]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases mul_eq_zero.mp (hterm0 k) with hlam | hc2
  · have hlk : hM.eigenvalues k = lamMax := by linarith
    rw [hlk]; ring
  · have hc0 : ∑ j : α, (hM.eigenvectorBasis k : EuclideanSpace ℝ α) j * v j = 0 :=
      sq_eq_zero_iff.mp hc2
    simp [hc0]

/-! ### 2. Symmetric Perron–Frobenius for strictly positive matrices -/

/-- **Symmetric Perron–Frobenius (positivity of top eigenvectors).**
For a real symmetric matrix `M` with strictly positive entries (`∀ i j, 0 < M i j`), the largest
eigenvalue `λ_max` is strictly positive, and every nonzero `λ_max`-eigenvector is either strictly
positive everywhere or strictly negative everywhere. -/
theorem perron_top_eigenvector_strict_sign [Nonempty α] {M : Matrix α α ℝ} (hM : M.IsHermitian)
    (hpos : ∀ i j, 0 < M i j) :
    let lamMax := Finset.univ.sup' Finset.univ_nonempty hM.eigenvalues
    0 < lamMax ∧
    ∀ v : α → ℝ, M *ᵥ v = lamMax • v → v ≠ 0 →
      (∀ i, 0 < v i) ∨ (∀ i, v i < 0) := by
  intro lamMax
  -- 1. `lamMax > 0` via constant trial vector `u = 1`
  have hlam_pos : 0 < lamMax := by
    let u : α → ℝ := fun _ ↦ 1
    have hray := rayleigh_le_max hM u
    have hdu : 0 < dotProduct u u := by
      simp only [u, dotProduct, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact_mod_cast Fintype.card_pos (α := α)
    have hnum : 0 < dotProduct u (M *ᵥ u) := by
      simp only [u, dotProduct, Matrix.mulVec, one_mul, mul_one]
      exact Finset.sum_pos (fun i _ ↦ Finset.sum_pos (fun j _ ↦ hpos i j) Finset.univ_nonempty)
        Finset.univ_nonempty
    nlinarith
  refine ⟨hlam_pos, fun v hv hv_ne ↦ ?_⟩
  let w : α → ℝ := fun i ↦ |v i|
  have hdw : dotProduct w w = dotProduct v v := by
    simp [w, dotProduct, abs_mul_abs_self]
  have hdv_pos : 0 < dotProduct v v := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, v i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hv_ne (funext h)
    have hle := Finset.single_le_sum (f := fun i ↦ v i * v i)
      (fun i _ ↦ mul_self_nonneg (v i)) (Finset.mem_univ i₀)
    have hpos0 : 0 < v i₀ * v i₀ := mul_self_pos.mpr hi₀
    unfold dotProduct; linarith
  have hv_ray : dotProduct v (M *ᵥ v) = lamMax * dotProduct v v := by
    rw [hv, dotProduct_smul, smul_eq_mul]
  have hle_abs : dotProduct v (M *ᵥ v) ≤ dotProduct w (M *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, w]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : v i * (M i j * v j) = M i j * (v i * v j) := by ring
    have h2 : |v i| * (M i j * |v j|) = M i j * |v i * v j| := by rw [abs_mul]; ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (hpos i j).le
  have hw_ray_le : dotProduct w (M *ᵥ w) ≤ lamMax * dotProduct w w := rayleigh_le_max hM w
  have hw_ray_eq : dotProduct w (M *ᵥ w) = lamMax * dotProduct w w := by
    have hlam_eq : lamMax * dotProduct w w = lamMax * dotProduct v v := by rw [hdw]
    linarith [hv_ray, hlam_eq]
  -- Hence `w` is also a `lamMax`-eigenvector!
  have hw_eig : M *ᵥ w = lamMax • w := mulVec_eq_of_rayleigh_eq hM hw_ray_eq
  -- And every entry of `w` is strictly positive!
  have hw_pos : ∀ i, 0 < w i := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, 0 < w j₀ := by
      obtain ⟨j₀, hj₀⟩ : ∃ j₀, v j₀ ≠ 0 := by
        by_contra h; push Not at h; exact hv_ne (funext h)
      exact ⟨j₀, abs_pos.mpr hj₀⟩
    intro i
    have hi : (M *ᵥ w) i = lamMax * w i := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun hw_eig i
    have hsum_pos : 0 < (M *ᵥ w) i := by
      simp only [Matrix.mulVec, dotProduct]
      have hle := Finset.single_le_sum (f := fun j ↦ M i j * w j)
        (fun j _ ↦ mul_nonneg (hpos i j).le (abs_nonneg _)) (Finset.mem_univ j₀)
      have h1 : 0 < M i j₀ * w j₀ := mul_pos (hpos i j₀) hj₀
      linarith
    nlinarith
  -- Equality `dotProduct v (M *ᵥ v) = dotProduct w (M *ᵥ w)` forces `v i * v j ≥ 0` for all `i, j`
  have hsame : ∀ i j, 0 ≤ v i * v j := by
    have hdiff0 : ∑ i : α, ∑ j : α, M i j * (|v i * v j| - v i * v j) = 0 := by
      have h1 : ∑ i : α, ∑ j : α, M i j * (|v i * v j| - v i * v j) =
          dotProduct w (M *ᵥ w) - dotProduct v (M *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, w]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul]; ring
      have hlam_eq : lamMax * dotProduct w w = lamMax * dotProduct v v := by rw [hdw]
      linarith [h1, hv_ray, hw_ray_eq, hlam_eq]
    have hnn_outer : ∀ i ∈ (Finset.univ : Finset α),
        0 ≤ ∑ j : α, M i j * (|v i * v j| - v i * v j) := fun i _ ↦
      Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hpos i j).le (sub_nonneg.mpr (le_abs_self _))
    intro i j
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_outer).mp hdiff0 i (Finset.mem_univ i)
    have hnn_inner : ∀ j' ∈ (Finset.univ : Finset α),
        0 ≤ M i j' * (|v i * v j'| - v i * v j') := fun j' _ ↦
      mul_nonneg (hpos i j').le (sub_nonneg.mpr (le_abs_self _))
    have hij0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_inner).mp hi0 j (Finset.mem_univ j)
    have hsub0 : |v i * v j| - v i * v j = 0 :=
      (mul_eq_zero.mp hij0).resolve_left (hpos i j).ne'
    have habs : v i * v j = |v i * v j| := by linarith
    rw [habs]; exact abs_nonneg _
  obtain ⟨i₀⟩ := ‹Nonempty α›
  have hi₀_ne : v i₀ ≠ 0 := abs_pos.mp (hw_pos i₀)
  rcases lt_or_gt_of_ne hi₀_ne with hneg | hpos₀
  · right
    intro j
    have hj_ne : v j ≠ 0 := abs_pos.mp (hw_pos j)
    have hmul := hsame i₀ j
    by_contra hj_ge; push Not at hj_ge
    have hj_pos : 0 < v j := lt_of_le_of_ne hj_ge (Ne.symm hj_ne)
    nlinarith
  · left
    intro j
    have hj_ne : v j ≠ 0 := abs_pos.mp (hw_pos j)
    have hmul := hsame i₀ j
    by_contra hj_le; push Not at hj_le
    have hj_neg : v j < 0 := lt_of_le_of_ne hj_le hj_ne
    nlinarith

/-- **Symmetric Perron–Frobenius (simplicity of the top eigenvalue).**
The top eigenvalue `λ_max` occurs at a unique index `k₀ : α` in `hM.eigenvalues`. -/
theorem perron_top_eigenvalue_simple [Nonempty α] {M : Matrix α α ℝ} (hM : M.IsHermitian)
    (hpos : ∀ i j, 0 < M i j) :
    let lamMax := Finset.univ.sup' Finset.univ_nonempty hM.eigenvalues
    ∃! k₀ : α, hM.eigenvalues k₀ = lamMax := by
  intro lamMax
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hM.eigenvalues
  refine ⟨k₀, hk₀.symm, fun k hk ↦ ?_⟩
  by_contra hne
  have hsign := (perron_top_eigenvector_strict_sign hM hpos).2
  have hv₀_eig : M *ᵥ (hM.eigenvectorBasis k₀ : α → ℝ) =
      lamMax • (hM.eigenvectorBasis k₀ : α → ℝ) := by
    simpa [← hk₀] using hM.mulVec_eigenvectorBasis k₀
  have hv_eig : M *ᵥ (hM.eigenvectorBasis k : α → ℝ) =
      lamMax • (hM.eigenvectorBasis k : α → ℝ) := by
    simpa [hk] using hM.mulVec_eigenvectorBasis k
  have hv₀_ne : (hM.eigenvectorBasis k₀ : α → ℝ) ≠ 0 := by
    intro h
    have h1 := hM.eigenvectorBasis.orthonormal.1 k₀
    have h0 : (hM.eigenvectorBasis k₀ : EuclideanSpace ℝ α) = 0 := by
      ext i; exact congrFun h i
    rw [h0, norm_zero] at h1; norm_num at h1
  have hv_ne : (hM.eigenvectorBasis k : α → ℝ) ≠ 0 := by
    intro h
    have h1 := hM.eigenvectorBasis.orthonormal.1 k
    have h0 : (hM.eigenvectorBasis k : EuclideanSpace ℝ α) = 0 := by
      ext i; exact congrFun h i
    rw [h0, norm_zero] at h1; norm_num at h1
  have horth : ∑ i : α, (hM.eigenvectorBasis k₀ : EuclideanSpace ℝ α) i *
      (hM.eigenvectorBasis k : EuclideanSpace ℝ α) i = 0 := by
    let U : Matrix α α ℝ := (hM.eigenvectorUnitary : Matrix α α ℝ)
    have hUTU : Uᵀ * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
    have hEntry : (Uᵀ * U) k₀ k = (1 : Matrix α α ℝ) k₀ k := by rw [hUTU]
    rw [Matrix.one_apply_ne (Ne.symm hne), Matrix.mul_apply] at hEntry
    simpa [Matrix.transpose_apply, U] using hEntry
  rcases hsign _ hv₀_eig hv₀_ne with h0p | h0n <;>
  rcases hsign _ hv_eig hv_ne with hkp | hkn
  · have : 0 < ∑ i : α, (hM.eigenvectorBasis k₀ : EuclideanSpace ℝ α) i *
        (hM.eigenvectorBasis k : EuclideanSpace ℝ α) i :=
      Finset.sum_pos (fun i _ ↦ mul_pos (h0p i) (hkp i)) Finset.univ_nonempty
    linarith
  · have : ∑ i : α, (hM.eigenvectorBasis k₀ : EuclideanSpace ℝ α) i *
        (hM.eigenvectorBasis k : EuclideanSpace ℝ α) i < 0 :=
      Finset.sum_neg (fun i _ ↦ mul_neg_of_pos_of_neg (h0p i) (hkn i)) Finset.univ_nonempty
    linarith
  · have : ∑ i : α, (hM.eigenvectorBasis k₀ : EuclideanSpace ℝ α) i *
        (hM.eigenvectorBasis k : EuclideanSpace ℝ α) i < 0 :=
      Finset.sum_neg (fun i _ ↦ mul_neg_of_neg_of_pos (h0n i) (hkp i)) Finset.univ_nonempty
    linarith
  · have : 0 < ∑ i : α, (hM.eigenvectorBasis k₀ : EuclideanSpace ℝ α) i *
        (hM.eigenvectorBasis k : EuclideanSpace ℝ α) i :=
      Finset.sum_pos (fun i _ ↦ mul_pos_of_neg_of_neg (h0n i) (hkn i)) Finset.univ_nonempty
    linarith

/-! ### 3. Rank-2 Cauchy–Binet minor identity -/

/-- Exact rank-2 Cauchy–Binet identity for any `2 × 2` principal minor of `M ^ r`. -/
lemma cauchy_binet_minor {M : Matrix α α ℝ} (hM : M.IsHermitian) (r : ℕ) (a b : α) :
    (M ^ r) a a * (M ^ r) b b - ((M ^ r) a b) ^ 2 =
      (1 / 2 : ℝ) * ∑ k : α, ∑ l : α,
        (hM.eigenvalues k * hM.eigenvalues l) ^ r *
          ((hM.eigenvectorBasis k : EuclideanSpace ℝ α) a *
            (hM.eigenvectorBasis l : EuclideanSpace ℝ α) b -
           (hM.eigenvectorBasis k : EuclideanSpace ℝ α) b *
            (hM.eigenvectorBasis l : EuclideanSpace ℝ α) a) ^ 2 := by
  rw [pow_apply_spectral hM r a a, pow_apply_spectral hM r b b, pow_apply_spectral hM r a b]
  set v : α → α → ℝ := fun k x ↦ (hM.eigenvectorBasis k : EuclideanSpace ℝ α) x
  set μ : α → ℝ := fun k ↦ hM.eigenvalues k ^ r
  have h1 : (∑ k : α, μ k * v k a * v k a) * (∑ l : α, μ l * v l b * v l b) =
      ∑ k : α, ∑ l : α, (μ k * μ l) * (v k a ^ 2 * v l b ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have h2 : (∑ k : α, μ k * v k a * v k a) * (∑ l : α, μ l * v l b * v l b) =
      ∑ k : α, ∑ l : α, (μ k * μ l) * (v k b ^ 2 * v l a ^ 2) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have h3 : (∑ k : α, μ k * v k a * v k b) ^ 2 =
      ∑ k : α, ∑ l : α, (μ k * μ l) * (v k a * v l b * (v k b * v l a)) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hrhs : ∑ k : α, ∑ l : α, (hM.eigenvalues k * hM.eigenvalues l) ^ r *
      (v k a * v l b - v k b * v l a) ^ 2 =
      (∑ k : α, ∑ l : α, (μ k * μ l) * (v k a ^ 2 * v l b ^ 2)) +
      (∑ k : α, ∑ l : α, (μ k * μ l) * (v k b ^ 2 * v l a ^ 2)) -
      2 * (∑ k : α, ∑ l : α, (μ k * μ l) * (v k a * v l b * (v k b * v l a))) := by
    simp only [mul_pow, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by simp only [μ]; ring
  rw [hrhs, ← h1, ← h2, ← h3]
  ring

/-- Lower bound on the `2 × 2` principal minor of `M ^ r` from any two distinct eigenindices
`k₀, k₁` when `M` is positive semidefinite (all eigenvalues `≥ 0`). -/
lemma cauchy_binet_minor_ge {M : Matrix α α ℝ} (hM : M.IsHermitian)
    (hpsd : ∀ k : α, 0 ≤ hM.eigenvalues k) {k₀ k₁ : α} (hne : k₀ ≠ k₁) (r : ℕ) (a b : α) :
    (hM.eigenvalues k₀ * hM.eigenvalues k₁) ^ r *
      ((hM.eigenvectorBasis k₀ : EuclideanSpace ℝ α) a *
        (hM.eigenvectorBasis k₁ : EuclideanSpace ℝ α) b -
       (hM.eigenvectorBasis k₀ : EuclideanSpace ℝ α) b *
        (hM.eigenvectorBasis k₁ : EuclideanSpace ℝ α) a) ^ 2 ≤
      (M ^ r) a a * (M ^ r) b b - ((M ^ r) a b) ^ 2 := by
  rw [cauchy_binet_minor hM r a b]
  set f : α × α → ℝ := fun p ↦
    (hM.eigenvalues p.1 * hM.eigenvalues p.2) ^ r *
      ((hM.eigenvectorBasis p.1 : EuclideanSpace ℝ α) a *
        (hM.eigenvectorBasis p.2 : EuclideanSpace ℝ α) b -
       (hM.eigenvectorBasis p.1 : EuclideanSpace ℝ α) b *
        (hM.eigenvectorBasis p.2 : EuclideanSpace ℝ α) a) ^ 2
  have hf_nn : ∀ p : α × α, 0 ≤ f p := fun p ↦
    mul_nonneg (pow_nonneg (mul_nonneg (hpsd p.1) (hpsd p.2)) r) (sq_nonneg _)
  have hf_symm : f (k₁, k₀) = f (k₀, k₁) := by
    simp only [f]
    have h1 : hM.eigenvalues k₁ * hM.eigenvalues k₀ = hM.eigenvalues k₀ * hM.eigenvalues k₁ :=
      mul_comm _ _
    rw [h1]
    congr 1
    ring
  have hpair_ne : (k₀, k₁) ≠ (k₁, k₀) := fun h ↦ hne (Prod.mk.inj h).1
  have hsum_eq : (∑ k : α, ∑ l : α, f (k, l)) = ∑ p : α × α, f p := (Fintype.sum_prod_type f).symm
  have hsub : ({(k₀, k₁), (k₁, k₀)} : Finset (α × α)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hf_nn p
  rw [Finset.sum_pair hpair_ne, hf_symm] at hle
  change f (k₀, k₁) ≤ (1 / 2 : ℝ) * ∑ k : α, ∑ l : α, f (k, l)
  rw [hsum_eq]
  linarith

/-- Upper bound on diagonal entries of `M ^ r` by `λ_max ^ r` for PSD `M`. -/
lemma pow_diag_le_max_pow [Nonempty α] {M : Matrix α α ℝ} (hM : M.IsHermitian)
    (hpsd : ∀ k : α, 0 ≤ hM.eigenvalues k) (r : ℕ) (a : α) :
    (M ^ r) a a ≤ (Finset.univ.sup' Finset.univ_nonempty hM.eigenvalues) ^ r := by
  set lamMax := Finset.univ.sup' Finset.univ_nonempty hM.eigenvalues
  rw [pow_apply_spectral hM r a a]
  calc ∑ k : α, hM.eigenvalues k ^ r *
        (hM.eigenvectorBasis k : EuclideanSpace ℝ α) a *
        (hM.eigenvectorBasis k : EuclideanSpace ℝ α) a
      = ∑ k : α, hM.eigenvalues k ^ r *
          (hM.eigenvectorBasis k : EuclideanSpace ℝ α) a ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ ∑ k : α, lamMax ^ r * (hM.eigenvectorBasis k : EuclideanSpace ℝ α) a ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact pow_le_pow_left₀ (hpsd k) (Finset.le_sup' hM.eigenvalues (Finset.mem_univ k)) r
    _ = lamMax ^ r * ∑ k : α, (hM.eigenvectorBasis k : EuclideanSpace ℝ α) a ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = lamMax ^ r := by rw [sum_sq_eigenvectorBasis_apply hM a, mul_one]

end Spectral

/-! ### 4. Johnson graph connectivity and nonvanishing adjacent determinant -/

/-- Two equal-cardinality `Finset ι` sets can be transformed into each other by single-element
swaps, so any function constant on adjacent pairs `insert i I`, `insert j I` is constant on all
`k`-element subsets. -/
lemma johnson_const_of_adj {ι : Type*} [DecidableEq ι] {k : ℕ}
    (f : {S : Finset ι // S.card = k} → ℝ)
    (hadj : ∀ (I : Finset ι) (i j : ι) (hi : i ∉ I) (hj : j ∉ I) (hI : I.card + 1 = k),
      f ⟨insert i I, by rw [Finset.card_insert_of_notMem hi, hI]⟩ =
      f ⟨insert j I, by rw [Finset.card_insert_of_notMem hj, hI]⟩)
    (A B : {S : Finset ι // S.card = k}) : f A = f B := by
  induction hd : (A.1 \ B.1).card generalizing A with
  | zero =>
    have hsub : A.1 ⊆ B.1 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd)
    have heq : A.1 = B.1 := Finset.eq_of_subset_of_card_le hsub (by rw [A.2, B.2])
    exact congrArg f (Subtype.ext heq)
  | succ d ih =>
    have hAB_ne : (A.1 \ B.1).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hAB_ne
    have hiA : i ∈ A.1 := (Finset.mem_sdiff.mp hi).1
    have hiB : i ∉ B.1 := (Finset.mem_sdiff.mp hi).2
    have hBA_ne : (B.1 \ A.1).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      have heq := Finset.eq_of_subset_of_card_le h (by rw [B.2, A.2])
      exact hiB (heq ▸ hiA)
    obtain ⟨j, hj⟩ := hBA_ne
    have hjB : j ∈ B.1 := (Finset.mem_sdiff.mp hj).1
    have hjA : j ∉ A.1 := (Finset.mem_sdiff.mp hj).2
    let I : Finset ι := A.1.erase i
    have hiI : i ∉ I := Finset.notMem_erase i A.1
    have hjI : j ∉ I := fun h ↦ hjA (Finset.mem_of_mem_erase h)
    have hIcard : I.card + 1 = k := by
      change (A.1.erase i).card + 1 = k
      rw [Finset.card_erase_add_one hiA, A.2]
    have hA_eq : A = ⟨insert i I, by rw [Finset.card_insert_of_notMem hiI, hIcard]⟩ := by
      apply Subtype.ext; exact (Finset.insert_erase hiA).symm
    let A' : {S : Finset ι // S.card = k} :=
      ⟨insert j I, by rw [Finset.card_insert_of_notMem hjI, hIcard]⟩
    have hstep : f A = f A' := by rw [hA_eq]; exact hadj I i j hiI hjI hIcard
    have hsdiff : A'.1 \ B.1 = (A.1 \ B.1).erase i := by
      ext x
      simp only [A', I, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨(rfl | ⟨hxi, hxA⟩), hxB⟩
        · exact absurd hjB hxB
        · exact ⟨hxi, hxA, hxB⟩
      · rintro ⟨hxi, hxA, hxB⟩
        exact ⟨Or.inr ⟨hxi, hxA⟩, hxB⟩
    have hd' : (A'.1 \ B.1).card = d := by
      rw [hsdiff, Finset.card_erase_of_mem hi, hd]; omega
    exact hstep.trans (ih A' hd')

/-- If `v₀` is strictly positive everywhere on `{S : Finset ι // S.card = k}` and `v₁` is nonzero
and orthogonal to `v₀`, then there is an adjacent pair `A = insert i I`, `A' = insert j I`
(`i ≠ j`, `i, j ∉ I`) with `v₀ A * v₁ A' - v₀ A' * v₁ A ≠ 0`. -/
theorem exists_adjacent_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {v₀ v₁ : {S : Finset ι // S.card = k} → ℝ}
    (hv₀ : ∀ A, 0 < v₀ A) (hv₁ : v₁ ≠ 0) (horth : ∑ A, v₀ A * v₁ A = 0) :
    ∃ (I : Finset ι) (i j : ι) (hi : i ∉ I) (hj : j ∉ I) (_hij : i ≠ j) (hI : I.card + 1 = k),
      let A : {S : Finset ι // S.card = k} :=
        ⟨insert i I, by rw [Finset.card_insert_of_notMem hi, hI]⟩
      let A' : {S : Finset ι // S.card = k} :=
        ⟨insert j I, by rw [Finset.card_insert_of_notMem hj, hI]⟩
      v₀ A * v₁ A' - v₀ A' * v₁ A ≠ 0 := by
  by_contra h
  push Not at h
  -- Ratio `f A = v₁ A / v₀ A` is constant on all adjacent pairs, hence constant!
  let f : {S : Finset ι // S.card = k} → ℝ := fun A ↦ v₁ A / v₀ A
  have hconst : ∀ A B, f A = f B := johnson_const_of_adj f fun I i j hi hj hI ↦ by
    by_cases hij : i = j
    · subst hij; rfl
    · have h0 := h I i j hi hj hij hI
      simp only [f]
      have hA : v₀ ⟨insert i I, by rw [Finset.card_insert_of_notMem hi, hI]⟩ ≠ 0 := (hv₀ _).ne'
      have hA' : v₀ ⟨insert j I, by rw [Finset.card_insert_of_notMem hj, hI]⟩ ≠ 0 := (hv₀ _).ne'
      rw [div_eq_div_iff hA hA']
      dsimp only at h0
      have h0' := not_not.mp h0
      linear_combination -h0'
  obtain ⟨A₀, hA₀⟩ : ∃ A₀, v₁ A₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv₁ (funext hall)
  set c : ℝ := f A₀
  have hc_ne : c ≠ 0 := div_ne_zero hA₀ (hv₀ A₀).ne'
  have hv₁_eq : ∀ A, v₁ A = c * v₀ A := fun A ↦ by
    have h1 : v₁ A / v₀ A = c := hconst A A₀
    exact (div_eq_iff (hv₀ A).ne').mp h1
  have hsum_eq : ∑ A, v₀ A * v₁ A = c * ∑ A, v₀ A ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ by rw [hv₁_eq A]; ring
  rw [hsum_eq] at horth
  have hpos_sum : 0 < ∑ A : {S : Finset ι // S.card = k}, v₀ A ^ 2 :=
    Finset.sum_pos (fun A _ ↦ sq_pos_of_pos (hv₀ A)) ⟨A₀, Finset.mem_univ A₀⟩
  rcases mul_eq_zero.mp horth with hc0 | hsum0
  · exact hc_ne hc0
  · linarith

/-- Exponential growth comparison: if `η > 0`, `μ₀ > 0`, `μ₁ ≥ 0`, `ρ ≥ 0`, and
`η * (μ₀ * μ₁) ^ r ≤ C * (μ₀ * ρ) ^ r` for all `r ≥ 1`, then `μ₁ ≤ ρ`. -/
lemma le_of_pow_le_const_mul_pow {η C μ₀ μ₁ ρ : ℝ}
    (hη : 0 < η) (hμ₀ : 0 < μ₀) (_hμ₁ : 0 ≤ μ₁) (hρ : 0 ≤ ρ)
    (hbound : ∀ r : ℕ, 1 ≤ r → η * (μ₀ * μ₁) ^ r ≤ C * (μ₀ * ρ) ^ r) :
    μ₁ ≤ ρ := by
  by_contra hgt
  push Not at hgt
  by_cases hρ0 : ρ = 0
  · have h1 := hbound 1 le_rfl
    simp only [hρ0, mul_zero, pow_one] at h1
    have hpos : 0 < η * (μ₀ * μ₁) := mul_pos hη (mul_pos hμ₀ (by linarith))
    linarith
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
    set q : ℝ := μ₁ / ρ
    have hq_gt : 1 < q := (one_lt_div hρ_pos).mpr hgt
    have hq_bound : ∀ r : ℕ, 1 ≤ r → q ^ r ≤ C / η := by
      intro r hr
      have h1 := hbound r hr
      have hden : 0 < (μ₀ * ρ) ^ r := pow_pos (mul_pos hμ₀ hρ_pos) r
      have hdiv : (μ₀ * μ₁) ^ r / (μ₀ * ρ) ^ r = q ^ r := by
        rw [← div_pow, mul_div_mul_left _ _ hμ₀.ne']
      rw [← hdiv, div_le_iff₀ hden, div_mul_eq_mul_div, le_div_iff₀ hη]
      nlinarith
    have hlim := (tendsto_pow_atTop_atTop_of_one_lt hq_gt).eventually
      (eventually_gt_atTop (max (C / η) 1))
    obtain ⟨r, hr⟩ := hlim.exists
    have hr1 : 1 ≤ max r 1 := le_max_right r 1
    have h1 := hq_bound (max r 1) hr1
    have h2 : q ^ r ≤ q ^ (max r 1) := pow_le_pow_right₀ hq_gt.le (le_max_left r 1)
    have h3 : C / η ≤ max (C / η) 1 := le_max_left _ _
    linarith

/-! ### 5. Bucket-brigade connectivity on a connected strand graph and strict positivity of `exp` -/

/-- Reachability by single-edge swaps `(true, false) ↔ (false, true)` along a symmetric relation
`adj` on `ι`. -/
inductive SwapReach {ι : Type*} [DecidableEq ι] (adj : ι → ι → Prop) :
    (ι → Bool) → (ι → Bool) → Prop
  | refl (σ : ι → Bool) : SwapReach adj σ σ
  | step {σ τ ρ : ι → Bool} {a b : ι} (hab : adj a b)
      (hσa : σ a = true) (hσb : σ b = false)
      (hτ : τ = Function.update (Function.update σ a false) b true)
      (hrest : SwapReach adj τ ρ) :
      SwapReach adj σ ρ

lemma SwapReach.trans {ι : Type*} [DecidableEq ι] {adj : ι → ι → Prop} {σ τ ρ : ι → Bool}
    (h1 : SwapReach adj σ τ) (h2 : SwapReach adj τ ρ) : SwapReach adj σ ρ := by
  induction h1 with
  | refl => exact h2
  | step hab hσa hσb hτ _ ih => exact SwapReach.step hab hσa hσb hτ (ih h2)

/-- Bucket-brigade lemma: along any nodup path `p = a :: ... ++ [b]` in `adj` with `σ a = true`
and `σ b = false`, we flip ONLY `a ↦ false` and `b ↦ true` via adjacent `(true, false)` swaps. -/
lemma swapReach_along_path {ι : Type*} [DecidableEq ι] {adj : ι → ι → Prop}
    (hsym : ∀ a b, adj a b → adj b a) :
    ∀ (l : List ι) (a b : ι) (σ : ι → Bool),
      (a :: l).Nodup → List.IsChain adj (a :: l) → (a :: l).getLast (List.cons_ne_nil a l) = b →
      l ≠ [] → σ a = true → σ b = false →
      SwapReach adj σ (Function.update (Function.update σ a false) b true)
  | [], _, _, _, _, _, _, hne, _, _ => absurd rfl hne
  | [c], a, b, σ, _, hch, hlast, _, hσa, hσb => by
    simp only [List.getLast_cons_cons, List.getLast_singleton] at hlast
    subst hlast
    have hab : adj a c := List.isChain_pair.mp hch
    exact SwapReach.step hab hσa hσb rfl (SwapReach.refl _)
  | c :: d :: rest, a, b, σ, hnd, hch, hlast, _, hσa, hσb => by
    have hac : adj a c := (List.isChain_cons_cons.mp hch).1
    have hch' : List.IsChain adj (c :: d :: rest) := (List.isChain_cons_cons.mp hch).2
    have hnd_a : a ∉ c :: d :: rest := (List.nodup_cons.mp hnd).1
    have hnd' : (c :: d :: rest).Nodup := (List.nodup_cons.mp hnd).2
    have hlast' : (c :: d :: rest).getLast (List.cons_ne_nil c _) = b := by
      simpa using hlast
    have ha_ne_c : a ≠ c := fun h ↦ hnd_a (h ▸ List.mem_cons_self)
    have ha_ne_b : a ≠ b := fun h ↦ hnd_a (h ▸ hlast' ▸ List.getLast_mem (List.cons_ne_nil c _))
    have hc_ne_b : c ≠ b := by
      have hc_not : c ∉ d :: rest := (List.nodup_cons.mp hnd').1
      have hb_in : b ∈ d :: rest := by
        rw [← hlast', List.getLast_cons (List.cons_ne_nil d rest)]
        exact List.getLast_mem (List.cons_ne_nil d rest)
      intro h; exact hc_not (h ▸ hb_in)
    cases hσc : σ c with
    | false =>
      -- Step 1: swap `a` and `c`; Step 2: bucket-brigade from `c` to `b`
      let σ₁ := Function.update (Function.update σ a false) c true
      have h1 : SwapReach adj σ σ₁ := SwapReach.step hac hσa hσc rfl (SwapReach.refl _)
      have hσ₁c : σ₁ c = true := by simp [σ₁]
      have hσ₁b : σ₁ b = false := by simp [σ₁, ha_ne_b.symm, hc_ne_b.symm, hσb]
      have h2 := swapReach_along_path hsym (d :: rest) c b σ₁ hnd' hch' hlast'
        (List.cons_ne_nil d rest) hσ₁c hσ₁b
      have heq : Function.update (Function.update σ₁ c false) b true =
          Function.update (Function.update σ a false) b true := by
        ext x
        by_cases hxb : x = b
        · subst hxb; simp
        · by_cases hxc : x = c
          · subst hxc; simp [σ₁, hc_ne_b, ha_ne_c.symm, hσc]
          · by_cases hxa : x = a
            · subst hxa; simp [σ₁, ha_ne_b, ha_ne_c]
            · simp [σ₁, hxb, hxc, hxa]
      rw [heq] at h2
      exact h1.trans h2
    | true =>
      -- Step 1: bucket-brigade from `c` to `b`; Step 2: swap `a` and `c`
      let σ₁ := Function.update (Function.update σ c false) b true
      have h1 := swapReach_along_path hsym (d :: rest) c b σ hnd' hch' hlast'
        (List.cons_ne_nil d rest) hσc hσb
      have hσ₁a : σ₁ a = true := by simp [σ₁, ha_ne_b, ha_ne_c, hσa]
      have hσ₁c : σ₁ c = false := by simp [σ₁, hc_ne_b]
      have h2 : SwapReach adj σ₁ (Function.update (Function.update σ₁ a false) c true) :=
        SwapReach.step hac hσ₁a hσ₁c rfl (SwapReach.refl _)
      have heq : Function.update (Function.update σ₁ a false) c true =
          Function.update (Function.update σ a false) b true := by
        ext x
        by_cases hxb : x = b
        · subst hxb; simp [σ₁, hc_ne_b.symm, ha_ne_b.symm]
        · by_cases hxc : x = c
          · subst hxc; simp [σ₁, hc_ne_b, ha_ne_c.symm, hσc]
          · by_cases hxa : x = a
            · subst hxa; simp [σ₁, ha_ne_b, ha_ne_c]
            · simp [σ₁, hxb, hxc, hxa]
      rw [heq] at h2
      exact h1.trans h2

/-- Any walk in `adj` can be shortened to a `Nodup` walk with the same endpoints. -/
lemma exists_nodup_path {ι : Type*} {adj : ι → ι → Prop} :
    ∀ (p : List ι) (a b : ι), p ≠ [] → p.head? = some a → p.getLast? = some b →
      List.IsChain adj p →
      ∃ q : List ι, q ≠ [] ∧ q.Nodup ∧ q.head? = some a ∧ q.getLast? = some b ∧
        List.IsChain adj q := by
  classical
  intro p
  induction hn : p.length using Nat.strong_induction_on generalizing p with
  | h n ih =>
    intro a b hp hhead hlast hch
    by_cases hnd : p.Nodup
    · exact ⟨p, hp, hnd, hhead, hlast, hch⟩
    · -- Find a repeated element `x` and cut out the cycle between its two occurrences
      rcases p with _ | ⟨u, t⟩
      · exact absurd rfl hp
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      by_cases hu : u ∈ t
      · -- Split `t = l₁ ++ u :: l₂`; replace `u :: t` with `u :: l₂` (strictly shorter!)
        obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hu
        have hch_sub : List.IsChain adj (u :: l₂) := by
          have h1 : List.IsChain adj ((u :: l₁) ++ (u :: l₂)) := by simpa using hch
          exact (List.isChain_append.mp h1).2.1
        have hlast_sub : (u :: l₂).getLast? = some b := by
          rw [← hlast]
          have hne : u :: l₂ ≠ [] := List.cons_ne_nil _ _
          have h1 : u :: (l₁ ++ u :: l₂) = (u :: l₁) ++ (u :: l₂) := rfl
          rw [h1, List.getLast?_append_of_ne_nil _ hne]
        have hlen : (u :: l₂).length < n := by
          rw [← hn]; simp
        exact ih (u :: l₂).length hlen (u :: l₂) rfl u b
          (List.cons_ne_nil _ _) rfl hlast_sub hch_sub
      · -- `u ∉ t`, so `¬ t.Nodup`; apply IH to `t` and prepend `u`!
        rcases t with _ | ⟨v, t'⟩
        · exact absurd (List.nodup_singleton u) hnd
        have hch_t : List.IsChain adj (v :: t') := (List.isChain_cons_cons.mp hch).2
        have huv : adj u v := (List.isChain_cons_cons.mp hch).1
        have hlast_t : (v :: t').getLast? = some b := by simpa using hlast
        have hlen : (v :: t').length < n := by rw [← hn]; simp
        obtain ⟨q, hq_ne, hq_nd, hq_head, hq_last, hq_ch⟩ :=
          ih (v :: t').length hlen (v :: t') rfl v b (List.cons_ne_nil _ _) rfl hlast_t hch_t
        -- If `u ∈ q`, cut `u` directly as above!
        by_cases huq : u ∈ q
        · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem huq
          have hch_sub : List.IsChain adj (u :: l₂) := (List.isChain_append.mp hq_ch).2.1
          have hnd_sub : (u :: l₂).Nodup := (List.nodup_append.mp hq_nd).2.1
          have hlast_sub : (u :: l₂).getLast? = some b := by
            rw [← hq_last, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          exact ⟨u :: l₂, List.cons_ne_nil _ _, hnd_sub, rfl, hlast_sub, hch_sub⟩
        · rcases q with _ | ⟨w, q'⟩
          · exact absurd rfl hq_ne
          simp only [List.head?_cons, Option.some.injEq] at hq_head
          subst hq_head
          refine ⟨u :: w :: q', List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨huq, hq_nd⟩, rfl,
            by simpa using hq_last, List.isChain_cons_cons.mpr ⟨huv, hq_ch⟩⟩

/-- On any connected symmetric graph `adj` on `ι`, any two configurations `σ, τ : ι → Bool` with
the same Hamming weight are connected by single-edge swaps (`SwapReach adj σ τ`). -/
theorem swapReach_of_connected {ι : Type*} [Fintype ι] [DecidableEq ι] {adj : ι → ι → Prop}
    (hsym : ∀ a b, adj a b → adj b a)
    (hconn : ∀ a b : ι, ∃ p : List ι, p ≠ [] ∧ p.head? = some a ∧ p.getLast? = some b ∧
      List.IsChain adj p)
    {σ τ : ι → Bool} (hwt : (Finset.univ.filter (fun k ↦ σ k = true)).card =
      (Finset.univ.filter (fun k ↦ τ k = true)).card) :
    SwapReach adj σ τ := by
  induction hd : (Finset.univ.filter fun k ↦ σ k = true ∧ τ k = false).card generalizing σ with
  | zero =>
    have hsub : (Finset.univ.filter fun k ↦ σ k = true) ⊆
        (Finset.univ.filter fun k ↦ τ k = true) := by
      intro k hk
      have hσk : σ k = true := (Finset.mem_filter.mp hk).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
      by_contra hτk
      have hτf : τ k = false := Bool.eq_false_iff.mpr hτk
      have hmem : k ∈ Finset.univ.filter fun k ↦ σ k = true ∧ τ k = false :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hσk, hτf⟩
      have hpos := Finset.card_pos.mpr ⟨k, hmem⟩
      omega
    have heq_set := Finset.eq_of_subset_of_card_le hsub hwt.ge
    have heq : σ = τ := by
      ext k
      have hk := Finset.ext_iff.mp heq_set k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      cases h1 : σ k <;> cases h2 : τ k <;> simp_all
    rw [heq]
    exact SwapReach.refl _
  | succ d ih =>
    have hne1 : (Finset.univ.filter fun k ↦ σ k = true ∧ τ k = false).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hne1
    have hσa : σ a = true := (Finset.mem_filter.mp ha).2.1
    have hτa : τ a = false := (Finset.mem_filter.mp ha).2.2
    -- There must also exist `b` with `σ b = false ∧ τ b = true`
    have hne2 : (Finset.univ.filter fun k ↦ σ k = false ∧ τ k = true).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsub : (Finset.univ.filter fun k ↦ τ k = true) ⊆
          (Finset.univ.filter fun k ↦ σ k = true) := by
        intro k hk
        have hτk : τ k = true := (Finset.mem_filter.mp hk).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
        by_contra hσk
        have hmem : k ∈ Finset.univ.filter fun k ↦ σ k = false ∧ τ k = true :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, Bool.eq_false_iff.mpr hσk, hτk⟩
        rw [hempty] at hmem; simp at hmem
      have heq_set := Finset.eq_of_subset_of_card_le hsub hwt.le
      have ha_in : a ∈ Finset.univ.filter fun k ↦ τ k = true := by
        rw [heq_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, hσa⟩
      have := (Finset.mem_filter.mp ha_in).2
      rw [hτa] at this; cases this
    obtain ⟨b, hb⟩ := hne2
    have hσb : σ b = false := (Finset.mem_filter.mp hb).2.1
    have hτb : τ b = true := (Finset.mem_filter.mp hb).2.2
    have hab : a ≠ b := fun h ↦ by rw [h, hσb] at hσa; cases hσa
    obtain ⟨p, hp_ne, hp_head, hp_last, hp_ch⟩ := hconn a b
    obtain ⟨q, hq_ne, hq_nd, hq_head, hq_last, hq_ch⟩ :=
      exists_nodup_path p a b hp_ne hp_head hp_last hp_ch
    rcases q with _ | ⟨u, l⟩
    · exact absurd rfl hq_ne
    simp only [List.head?_cons, Option.some.injEq] at hq_head
    subst hq_head
    have hl_ne : l ≠ [] := by
      intro hl; subst hl
      simp only [List.getLast?_singleton, Option.some.injEq] at hq_last
      exact hab hq_last
    have hq_last' : (u :: l).getLast (List.cons_ne_nil u l) = b := by
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil u l)] at hq_last
      exact Option.some.inj hq_last
    let σ' := Function.update (Function.update σ u false) b true
    have hstep : SwapReach adj σ σ' :=
      swapReach_along_path hsym l u b σ hq_nd hq_ch hq_last' hl_ne hσa hσb
    have hwt' : (Finset.univ.filter fun k ↦ σ' k = true).card =
        (Finset.univ.filter fun k ↦ τ k = true).card := by
      rw [← hwt]
      have hset : (Finset.univ.filter fun k ↦ σ' k = true) =
          insert b ((Finset.univ.filter fun k ↦ σ k = true).erase u) := by
        ext x
        by_cases hxb : x = b
        · subst hxb; simp [σ']
        · by_cases hxu : x = u
          · subst hxu; simp [σ', hab]
          · simp [σ', hxb, hxu]
      have hb_not : b ∉ (Finset.univ.filter fun k ↦ σ k = true).erase u := by
        simp [hσb]
      have hu_in : u ∈ Finset.univ.filter fun k ↦ σ k = true := by simp [hσa]
      rw [hset, Finset.card_insert_of_notMem hb_not, Finset.card_erase_add_one hu_in]
    have hd' : (Finset.univ.filter fun k ↦ σ' k = true ∧ τ k = false).card = d := by
      have hset : (Finset.univ.filter fun k ↦ σ' k = true ∧ τ k = false) =
          (Finset.univ.filter fun k ↦ σ k = true ∧ τ k = false).erase u := by
        ext x
        by_cases hxb : x = b
        · subst hxb; simp [σ', hτb]
        · by_cases hxu : x = u
          · subst hxu; simp [σ', hab]
          · simp [σ', hxb, hxu]
      rw [hset, Finset.card_erase_of_mem ha, hd]
      omega
    exact hstep.trans (ih hwt' hd')

/-- If `A` is entrywise nonnegative and `(A ^ n) i j > 0` for some `n`, then
`0 < (NormedSpace.exp (t • A)) i j` for all `t > 0` (using the `l∞` operator norm on matrices). -/
lemma exp_entry_pos_of_pow_pos {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {A : Matrix α α ℝ} (hnn : ∀ i j, 0 ≤ A i j) {t : ℝ} (ht : 0 < t)
    {i j : α} {n : ℕ} (hpow : 0 < (A ^ n) i j) :
    letI : NormedRing (Matrix α α ℝ) := Matrix.linftyOpNormedRing
    letI : NormedAlgebra ℝ (Matrix α α ℝ) := Matrix.linftyOpNormedAlgebra
    0 < (NormedSpace.exp (t • A)) i j := by
  let _ : NormedRing (Matrix α α ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix α α ℝ) := Matrix.linftyOpNormedAlgebra
  have hpow_nn : ∀ (m : ℕ) (x y : α), 0 ≤ (A ^ m) x y := by
    intro m
    induction m with
    | zero => intro x y; by_cases h : x = y <;> simp [h]
    | succ m ih =>
      intro x y
      rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (hnn x z) (ih z y)
  have hsum := congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) (t • A)
  have hsummable : Summable (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹ • (t • A) ^ m)) :=
    NormedSpace.expSeries_summable' (t • A)
  have heval_cont : Continuous (fun M : Matrix α α ℝ ↦ M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hcomp : HasSum (fun m : ℕ ↦ (((m.factorial : ℝ)⁻¹ • (t • A) ^ m) : Matrix α α ℝ) i j)
      ((NormedSpace.exp (t • A)) i j) := by
    have h1 := hsummable.hasSum
    rw [← hsum] at h1
    exact h1.map (AddMonoidHom.mk' (fun M : Matrix α α ℝ ↦ M i j) (fun _ _ ↦ rfl)) heval_cont
  have hterm_nn : ∀ m : ℕ, 0 ≤ (((m.factorial : ℝ)⁻¹ • (t • A) ^ m) : Matrix α α ℝ) i j := by
    intro m
    simp only [Matrix.smul_apply, smul_eq_mul, smul_pow]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (mul_nonneg (pow_nonneg ht.le m) (hpow_nn m i j))
  have hterm_pos : 0 < (((n.factorial : ℝ)⁻¹ • (t • A) ^ n) : Matrix α α ℝ) i j := by
    simp only [Matrix.smul_apply, smul_eq_mul, smul_pow]
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n)))
      (mul_pos (pow_pos ht n) hpow)
  have hle : (((n.factorial : ℝ)⁻¹ • (t • A) ^ n) : Matrix α α ℝ) i j ≤
      (NormedSpace.exp (t • A)) i j := by
    rw [← hcomp.tsum_eq]
    exact hcomp.summable.le_tsum n (fun m _ ↦ hterm_nn m)
  linarith

end Leaderboard.TripletFirst
