/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import CertifiedGaps.Spectral.Counting
import CertifiedGaps.Seed.FractionalCappedMass
import CertifiedGaps.Ring.Hamiltonian

/-!
# Partition functions from a few levels and a trace bound at a higher temperature

Let `H` be a Hermitian matrix with eigenvalues `E i`. A two-sided bound on
`Z(β) = ∑ i, exp (-β E i)` from finitely many approximate eigenvectors usually needs a
*counting anchor*: a number `t` below which `H` is known to have no further eigenvalue. This file
replaces the anchor by an upper bound `U ≥ Z(β')` at a smaller inverse temperature `β' ≤ β`.

* `card_le_card_window` (**window count**): if `‖(H - c) Z y‖ < ρ ‖Z y‖` for every nonzero
  coefficient vector `y`, where `Z` has `k` columns, then at least `k` eigenvalues lie in the
  open window `(c - ρ, c + ρ)`. The columns of `Z` need not be orthonormal, and nothing is
  assumed about the eigenvalues outside the window.
  `residual_lt_of_posDef` gives the hypothesis from the positive definiteness of the `k × k`
  matrix `ρ² Zᴴ Z - Wᴴ W`, `W = H Z - c Z`.
* `sum_exp_enclosure` (**tail bound**): for pairwise separated windows `(c j, ρ j)` that
  contain at least `m j` of the numbers `E i`, and `U ≥ ∑ i, exp (-β' E i)` with `0 < β' ≤ β`,

  `∑ j, m j exp (-β (c j + ρ j)) ≤ ∑ i, exp (-β E i)`
  `  ≤ ∑ j, m j exp (-β (c j - ρ j)) + (U - ∑ j, m j exp (-β' (c j + ρ j))) ^ (β / β')`.

  The levels that are not listed have total weight at most
  `D = U - ∑ j, m j exp (-β' (c j + ρ j))` at `β'`, hence at most `D ^ (β / β')` at `β`, because
  `∑ a i ^ p ≤ (∑ a i) ^ p` for `a i ≥ 0` and `p ≥ 1`. No level is assumed to be absent anywhere.
* `gibbsTrace_enclosure`: the two statements combined for `gibbsTrace H β`.

For a reflection-positive ring the bound `U` comes from shorter rings: the twisted partition
functions of `n` sites are sector moments of one transfer operator, so the moments of the rings
of at most `n - 2` sites bound the next one from above. This is the route of
`code/models/blbq_lifted_seed/METHOD.md` (Lemmas 2 and 3), which the present file makes available
to kernel-checked seeds.
-/

open Matrix Module

open scoped ComplexOrder

namespace Leaderboard.TailEnclosure

open CertifiedGaps CertifiedGaps.Spectral

/-! ### Windows -/

section Sums

variable {ι : Type*} [Fintype ι] {J : Type*} [Fintype J]

/-- The indices `i` with `E i` in the open window `(c - ρ, c + ρ)`. -/
noncomputable def window (E : ι → ℝ) (c ρ : ℝ) : Finset ι :=
  Finset.univ.filter fun i ↦ |E i - c| < ρ

theorem mem_window {E : ι → ℝ} {c ρ : ℝ} {i : ι} : i ∈ window E c ρ ↔ |E i - c| < ρ := by
  simp [window]

/-- Two windows whose centers are at least the sum of the radii apart are disjoint. -/
theorem disjoint_window {E : ι → ℝ} {c c' ρ ρ' : ℝ} (h : ρ + ρ' ≤ |c - c'|) :
    Disjoint (window E c ρ) (window E c' ρ') := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  rw [mem_window] at hi hi'
  have h1 : |c - c'| ≤ |E i - c'| + |E i - c| := by
    rw [show c - c' = (E i - c') - (E i - c) by ring]
    exact abs_sub _ _
  linarith

omit [Fintype J] in
/-- A choice of `m j` indices in the `j`th window, disjoint for different windows. -/
theorem exists_listed (E : ι → ℝ) (c ρ : J → ℝ) (m : J → ℕ)
    (hsep : ∀ j l, j ≠ l → ρ j + ρ l ≤ |c j - c l|)
    (hcount : ∀ j, m j ≤ (window E (c j) (ρ j)).card) :
    ∃ S : J → Finset ι, (∀ j, S j ⊆ window E (c j) (ρ j)) ∧ (∀ j, (S j).card = m j) ∧
      ∀ j l, j ≠ l → Disjoint (S j) (S l) := by
  choose S hS hcard using fun j ↦ Finset.exists_subset_card_eq (hcount j)
  exact ⟨S, hS, hcard, fun j l hjl ↦ Finset.disjoint_of_subset_left (hS j)
    (Finset.disjoint_of_subset_right (hS l) (disjoint_window (hsep j l hjl)))⟩

/-! ### The tail bound -/

/-- **Tail bound.** Pairwise separated windows `(c j - ρ j, c j + ρ j)` containing at least `m j`
of the numbers `E i`, and a bound `U` on `∑ i, exp (-β' E i)` with `0 < β' ≤ β`, enclose
`∑ i, exp (-β E i)`: the listed levels contribute between `m j exp (-β (c j + ρ j))` and
`m j exp (-β (c j - ρ j))`, and all other levels together at most `D ^ (β / β')`, where
`D = U - ∑ j, m j exp (-β' (c j + ρ j))` bounds their weight at `β'`. -/
theorem sum_exp_enclosure (E : ι → ℝ) (c ρ : J → ℝ) (m : J → ℕ)
    (hsep : ∀ j l, j ≠ l → ρ j + ρ l ≤ |c j - c l|)
    (hcount : ∀ j, m j ≤ (window E (c j) (ρ j)).card)
    {β' β U : ℝ} (hβ' : 0 < β') (hβ : β' ≤ β) (hU : ∑ i, Real.exp (-(β' * E i)) ≤ U) :
    ∑ j, m j * Real.exp (-(β * (c j + ρ j))) ≤ ∑ i, Real.exp (-(β * E i)) ∧
      ∑ i, Real.exp (-(β * E i)) ≤ ∑ j, m j * Real.exp (-(β * (c j - ρ j))) +
        (U - ∑ j, m j * Real.exp (-(β' * (c j + ρ j)))) ^ (β / β') := by
  classical
  obtain ⟨S, hS, hcard, hdisj⟩ := exists_listed E c ρ m hsep hcount
  have hβ0 : 0 < β := hβ'.trans_le hβ
  have hpd : (↑(Finset.univ : Finset J) : Set J).PairwiseDisjoint S :=
    fun j _ l _ hjl ↦ hdisj j l hjl
  -- The listed levels, at any nonnegative inverse temperature `b`.
  have hlow : ∀ b : ℝ, 0 ≤ b → ∑ j, m j * Real.exp (-(b * (c j + ρ j))) ≤
      ∑ i ∈ Finset.univ.biUnion S, Real.exp (-(b * E i)) := by
    intro b hb
    rw [Finset.sum_biUnion hpd]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← hcard j, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun i hi ↦ ?_
    have hi' := abs_lt.1 (mem_window.1 (hS j hi))
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith [hi'.2]) hb))
  have hupp : ∀ b : ℝ, 0 ≤ b → ∑ i ∈ Finset.univ.biUnion S, Real.exp (-(b * E i)) ≤
      ∑ j, m j * Real.exp (-(b * (c j - ρ j))) := by
    intro b hb
    rw [Finset.sum_biUnion hpd]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← hcard j, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun i hi ↦ ?_
    have hi' := abs_lt.1 (mem_window.1 (hS j hi))
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith [hi'.1]) hb))
  have hsplit : ∀ b : ℝ, ∑ i, Real.exp (-(b * E i)) =
      ∑ i ∈ Finset.univ.biUnion S, Real.exp (-(b * E i)) +
        ∑ i ∈ (Finset.univ.biUnion S)ᶜ, Real.exp (-(b * E i)) :=
    fun b ↦ (Finset.sum_add_sum_compl _ _).symm
  constructor
  · rw [hsplit β]
    exact (hlow β hβ0.le).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le))
  · rw [hsplit β]
    refine add_le_add (hupp β hβ0.le) ?_
    have hp : 1 ≤ β / β' := (one_le_div hβ').2 hβ
    -- The levels that are not listed carry at most `U` minus the listed weight at `β'`.
    have hrest : ∑ i ∈ (Finset.univ.biUnion S)ᶜ, Real.exp (-(β' * E i)) ≤
        U - ∑ j, m j * Real.exp (-(β' * (c j + ρ j))) := by
      have h1 := hsplit β'
      have h2 := hlow β' hβ'.le
      linarith
    have hpow : ∀ i, Real.exp (-(β * E i)) = Real.exp (-(β' * E i)) ^ (β / β') := by
      intro i
      have hne : β' ≠ 0 := hβ'.ne'
      have h : -(β' * E i) * (β / β') = -(β * E i) := by
        calc -(β' * E i) * (β / β') = -(β * E i) * (β' / β') := by ring
          _ = -(β * E i) := by rw [div_self hne, mul_one]
      rw [← Real.exp_mul, h]
    rw [Finset.sum_congr rfl fun i _ ↦ hpow i]
    exact sum_rpow_le_of_sum_le _ _ (fun i _ ↦ (Real.exp_pos _).le) hrest hp

end Sums

/-! ### Eigenvalues in a window, from residuals -/

section Window

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
  {A : Matrix n n 𝕜} (hA : A.IsHermitian)

/-- On the span of eigenvectors whose eigenvalues are at distance at least `ρ` from `c`, the
residual `‖A x - c x‖²` is at least `ρ² ‖x‖²`. -/
theorem le_nsq_residual_of_mem_eigSpan {s : Finset n} {c ρ : ℝ}
    (hs : ∀ i ∈ s, ρ ^ 2 ≤ (hA.eigenvalues i - c) ^ 2) {x : n → 𝕜} (hx : x ∈ eigSpan hA s) :
    ρ ^ 2 * nsq x ≤ nsq (A *ᵥ x - (c : 𝕜) • x) := by
  obtain ⟨y', rfl⟩ := hx
  simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
  set y := extendZero s y'
  have hAU : A * eigU hA = eigU hA * diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) := by
    rw [← eigU_conj hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, eigU_mul_star, Matrix.one_mul]
  have hres : A *ᵥ (eigU hA *ᵥ y) - (c : 𝕜) • (eigU hA *ᵥ y) =
      eigU hA *ᵥ (fun i ↦ ((hA.eigenvalues i - c : ℝ) : 𝕜) * y i) := by
    rw [mulVec_mulVec, hAU, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub]
    congr 1
    ext i
    rw [Pi.sub_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, RCLike.ofReal_sub, sub_mul]
  rw [hres, nsq_eigU, nsq_eigU, nsq_eq_sum, nsq_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs]
  by_cases hi : i ∈ s
  · exact mul_le_mul_of_nonneg_right (hs i hi) (by positivity)
  · simp [y, extendZero_apply_of_not_mem s y' hi]

/-- **Window count.** Let `Z` have `k` columns. If `‖A (Z y) - c (Z y)‖² < ρ² ‖Z y‖²` for every
nonzero `y`, then at least `k` eigenvalues of `A` (with multiplicity) lie in the open window
`(c - ρ, c + ρ)`. The columns of `Z` need not be orthonormal; the hypothesis forces them to be
linearly independent. -/
theorem card_le_card_window {k : Type*} [Fintype k] (Z : Matrix n k 𝕜) {c ρ : ℝ} (hρ : 0 ≤ ρ)
    (hZ : ∀ y : k → 𝕜, y ≠ 0 →
      nsq (A *ᵥ (Z *ᵥ y) - (c : 𝕜) • (Z *ᵥ y)) < ρ ^ 2 * nsq (Z *ᵥ y)) :
    Fintype.card k ≤ (window hA.eigenvalues c ρ).card := by
  set s := Finset.univ.filter fun i ↦ ¬|hA.eigenvalues i - c| < ρ with hs
  have hsum : (window hA.eigenvalues c ρ).card + s.card = Fintype.card n := by
    rw [window, hs, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hfar : ∀ i ∈ s, ρ ^ 2 ≤ (hA.eigenvalues i - c) ^ 2 := by
    intro i hi
    have h := not_lt.1 (Finset.mem_filter.1 hi).2
    calc ρ ^ 2 ≤ |hA.eigenvalues i - c| ^ 2 := pow_le_pow_left₀ hρ h 2
      _ = (hA.eigenvalues i - c) ^ 2 := sq_abs _
  have hinj : Function.Injective Z.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    by_contra hy0
    have h := hZ y hy0
    rw [Matrix.mulVecLin_apply] at hy
    rw [hy, mulVec_zero, smul_zero, sub_zero, nsq_zero, mul_zero] at h
    exact lt_irrefl _ h
  have hrank : finrank 𝕜 (LinearMap.range Z.mulVecLin) = Fintype.card k := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
  by_contra hlt
  have hcard : Fintype.card n <
      finrank 𝕜 (eigSpan hA s) + finrank 𝕜 (LinearMap.range Z.mulVecLin) := by
    rw [finrank_eigSpan, hrank]
    omega
  obtain ⟨x, hxE, hxV, hx0⟩ := exists_ne_zero_mem_inf _ _ hcard
  obtain ⟨y, rfl⟩ := hxV
  rw [Matrix.mulVecLin_apply] at hx0 hxE
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hx0 (mulVec_zero _)
  exact (hZ y hy0).not_ge (le_nsq_residual_of_mem_eigSpan hA hfar hxE)

/-- **Window count in another basis.** If `Vᴴ A V = B` with `V` unitary, a certificate for `B`
(for instance integer vectors in a basis where `B` has integer entries) counts eigenvalues of
`A`. -/
theorem card_le_card_window_of_conj {V B : Matrix n n 𝕜} (hV : Vᴴ * V = 1)
    (hB : Vᴴ * A * V = B) {k : Type*} [Fintype k] (Z : Matrix n k 𝕜) {c ρ : ℝ} (hρ : 0 ≤ ρ)
    (hZ : ∀ y : k → 𝕜, y ≠ 0 →
      nsq (B *ᵥ (Z *ᵥ y) - (c : 𝕜) • (Z *ᵥ y)) < ρ ^ 2 * nsq (Z *ᵥ y)) :
    Fintype.card k ≤ (window hA.eigenvalues c ρ).card := by
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.1 hV
  have hAV : A * V = V * B := by
    rw [← hB, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV', Matrix.one_mul]
  refine card_le_card_window hA (V * Z) hρ fun y hy ↦ ?_
  have e : A *ᵥ ((V * Z) *ᵥ y) - (c : 𝕜) • ((V * Z) *ᵥ y) =
      V *ᵥ (B *ᵥ (Z *ᵥ y) - (c : 𝕜) • (Z *ᵥ y)) := by
    rw [← mulVec_mulVec, mulVec_mulVec (Z *ᵥ y) A V, hAV, ← mulVec_mulVec, mulVec_sub,
      mulVec_smul]
  rw [e, ← mulVec_mulVec, nsq_mulVec_of_unitary hV, nsq_mulVec_of_unitary hV]
  exact hZ y hy

omit [DecidableEq n] in
/-- The hypothesis of `card_le_card_window` from the Gram matrices of `Z` and of the residual
`W = A Z - c Z`: it suffices that the `k × k` matrix `ρ² Zᴴ Z - Wᴴ W` is positive definite. -/
theorem residual_lt_of_posDef {k : Type*} [Fintype k] (Z : Matrix n k 𝕜) {c ρ : ℝ}
    (hpd : (((ρ ^ 2 : ℝ) : 𝕜) • (Zᴴ * Z) -
      (A * Z - (c : 𝕜) • Z)ᴴ * (A * Z - (c : 𝕜) • Z)).PosDef)
    (y : k → 𝕜) (hy : y ≠ 0) :
    nsq (A *ᵥ (Z *ᵥ y) - (c : 𝕜) • (Z *ᵥ y)) < ρ ^ 2 * nsq (Z *ᵥ y) := by
  have hW : A *ᵥ (Z *ᵥ y) - (c : 𝕜) • (Z *ᵥ y) = (A * Z - (c : 𝕜) • Z) *ᵥ y := by
    rw [sub_mulVec, smul_mulVec, mulVec_mulVec]
  have hpos : 0 < qform (((ρ ^ 2 : ℝ) : 𝕜) • (Zᴴ * Z) -
      (A * Z - (c : 𝕜) • Z)ᴴ * (A * Z - (c : 𝕜) • Z)) y :=
    (RCLike.pos_iff.1 (hpd.dotProduct_mulVec_pos hy)).1
  rw [qform_sub_left, ← nsq_mulVec, ← hW] at hpos
  have hG : qform (((ρ ^ 2 : ℝ) : 𝕜) • (Zᴴ * Z)) y = ρ ^ 2 * nsq (Z *ᵥ y) := by
    rw [nsq_mulVec, ← qform_smul_left]
  rw [hG] at hpos
  linarith

end Window

/-! ### The Gibbs trace -/

/-- **Partition function from certified levels and a trace bound at a higher temperature.**
For each `j` let the `m j` columns of `Z j` satisfy `‖H (Z j y) - c j (Z j y)‖ < ρ j ‖Z j y‖` for
all nonzero `y`, with pairwise separated windows, and let `U ≥ Tr exp (-β' H)` with
`0 < β' ≤ β`. Then `Tr exp (-β H)` is enclosed as in `sum_exp_enclosure`. No eigenvalue count
below a threshold is needed. -/
theorem gibbsTrace_enclosure {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) {J : Type*} [Fintype J] (m : J → ℕ)
    (Z : ∀ j, Matrix n (Fin (m j)) ℂ) (c ρ : J → ℝ) (hρ : ∀ j, 0 ≤ ρ j)
    (hsep : ∀ j l, j ≠ l → ρ j + ρ l ≤ |c j - c l|)
    (hZ : ∀ j (y : Fin (m j) → ℂ), y ≠ 0 →
      nsq (H *ᵥ (Z j *ᵥ y) - (c j : ℂ) • (Z j *ᵥ y)) < ρ j ^ 2 * nsq (Z j *ᵥ y))
    {β' β U : ℝ} (hβ' : 0 < β') (hβ : β' ≤ β) (hU : gibbsTrace H β' ≤ U) :
    ∑ j, m j * Real.exp (-(β * (c j + ρ j))) ≤ gibbsTrace H β ∧
      gibbsTrace H β ≤ ∑ j, m j * Real.exp (-(β * (c j - ρ j))) +
        (U - ∑ j, m j * Real.exp (-(β' * (c j + ρ j)))) ^ (β / β') := by
  rw [gibbsTrace_eq_sum hH] at hU ⊢
  exact sum_exp_enclosure hH.eigenvalues c ρ m hsep
    (fun j ↦ by simpa using card_le_card_window hH (Z j) (hρ j) (hZ j)) hβ' hβ hU

end Leaderboard.TailEnclosure
