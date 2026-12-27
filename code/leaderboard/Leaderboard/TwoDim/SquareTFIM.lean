/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import CertifiedGaps.Ring.Gap
import CertifiedGaps.Ring.Conjugation
import CertifiedGaps.Local.Pauli
import Leaderboard.TwoDim.CubeChainCheck

/-!
# The 2+1D square-lattice transverse-field Ising model

This module formalizes the physical two-dimensional square-lattice transverse-field Ising model
on periodic `n × m` tori (`n, m ≥ 2`):

`H_{n,m}(g) = -∑_{x,y} (Z_{x,y} Z_{x+1,y} + Z_{x,y} Z_{x,y+1} + g X_{x,y})`

and bridges it end-to-end to `CertifiedGaps.Spacetime.CubeData` and
`CertifiedGaps.Spacetime.WindowInput` with zero external transfer hypotheses:

1. A simultaneous Hadamard rotation on every spin turns `physHam g n m` into the ring of
   complete rows `(rowModel m g).hamiltonian n`, where `rowModel m g : RPRing (Fin m → Fin 2)
   (Fin m)` has real symmetric bond factors `C_y = X_y` and on-site term
   `o = -∑_y X_y X_{y+1} - g ∑_y Z_y`. Thus `physicalSpectrum g L = (rowModel L g).spectrum L`
   for every `L ≥ 2`.
2. Reindexing `(Fin n → Fin m → Fin 2) ≃ (Fin m → Fin n → Fin 2)` gives exact transpose symmetry
   `Z g n m β = Z g m n β`.
3. `RPRing.spatialMomentBounds` in both `x` and `y` (via transpose symmetry) together with
   thermal purity monotonicity proves both `squareCubeData g n₀ β₀ : Spacetime.CubeData` and
   `squareWindowInput g n₀ β₀ : Spacetime.WindowInput`.
-/

open Matrix Real CertifiedGaps CertifiedGaps.Spacetime
open scoped Kronecker

namespace Leaderboard.TwoDim.SquareTFIM

/-! ### Real one-site operators and the reflection-positive row model -/

/-- Real one-site operator `A` at position `y` of a row of `m` qubits. -/
def siteOpR {m : ℕ} (y : Fin m) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℝ :=
  of fun σ τ ↦ if ∀ i, i ≠ y → σ i = τ i then A (σ y) (τ y) else 0

theorem siteOpR_transpose {m : ℕ} (y : Fin m) {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : Aᵀ = A) :
    (siteOpR y A)ᵀ = siteOpR y A := by
  ext σ τ
  simp only [transpose_apply, siteOpR, of_apply]
  split_ifs with h1 h2 h2
  · exact congrFun (congrFun hA (σ y)) (τ y)
  · exact (h2 fun i hi ↦ (h1 i hi).symm).elim
  · exact (h1 fun i hi ↦ (h2 i hi).symm).elim
  · rfl

theorem siteOpR_map_ofReal {m : ℕ} (y : Fin m) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (siteOpR y A).map Complex.ofReal = siteOp y (A.map Complex.ofReal) := by
  ext σ τ
  rw [siteOp_apply]
  simp only [Matrix.map_apply, siteOpR, of_apply]
  split_ifs <;> simp

private theorem bondOp_transpose_real {m : ℕ} (j k : Fin m)
    {B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ} (hB : Bᵀ = B) :
    (bondOp j k B)ᵀ = bondOp j k B := by
  ext σ τ
  simp only [transpose_apply, bondOp, of_apply]
  split_ifs with h1 h2 h2
  · exact congrFun (congrFun hB (σ j, σ k)) (τ j, τ k)
  · exact (h2 fun i hj hk ↦ (h1 i hj hk).symm).elim
  · exact (h1 fun i hj hk ↦ (h2 i hj hk).symm).elim
  · rfl

private theorem pauliX_kron_transpose : (pauliX ⊗ₖ pauliX)ᵀ = pauliX ⊗ₖ pauliX := by
  rw [← kroneckerMap_transpose, pauliX_transpose]

/-- The Hadamard-rotated square-lattice TFIM as a reflection-positive ring of rows of width `m`.
For `m = 2`, the periodic sum over `y : Fin 2` counts the vertical bond twice, matching the
transfer-matrix convention of `code/models/square_tfim`. -/
noncomputable def rowModel (m : ℕ) (g : ℝ) : RPRing (Fin m → Fin 2) (Fin m) where
  C y := siteOpR y pauliX
  o := -∑ y : Fin m, bondOp y (finRotate m y) (pauliX ⊗ₖ pauliX) -
    g • ∑ y : Fin m, siteOpR y pauliZ
  C_symm y := .inl (siteOpR_transpose y pauliX_transpose)
  o_symm := by
    rw [transpose_sub, transpose_neg, transpose_smul, transpose_sum, transpose_sum]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun y _ ↦ bondOp_transpose_real y _ pauliX_kron_transpose
    · congr 1
      exact Finset.sum_congr rfl fun y _ ↦ siteOpR_transpose y pauliZ_transpose

/-- The Hadamard-rotated Hamiltonian on an `n × m` torus. -/
noncomputable def rectHam (g : ℝ) (n m : ℕ) :
    Matrix (Fin n → Fin m → Fin 2) (Fin n → Fin m → Fin 2) ℂ :=
  (rowModel m g).hamiltonian n

/-- The partition function `Z(n, m, β) = Re Tr exp(-β H_{n,m}(g))`. -/
noncomputable def Z (g : ℝ) (n m : ℕ) (β : ℝ) : ℝ :=
  (rowModel m g).partitionFunction n β

theorem Z_pos (g : ℝ) (n m : ℕ) (β : ℝ) : 0 < Z g n m β :=
  (rowModel m g).partitionFunction_pos n β

/-! ### Physical Hamiltonian and Hadamard unitary equivalence -/

/-- Complex Pauli `X`. -/
noncomputable def pauliXc : Matrix (Fin 2) (Fin 2) ℂ := pauliX.map Complex.ofReal

/-- Complex Pauli `Z`. -/
noncomputable def pauliZc : Matrix (Fin 2) (Fin 2) ℂ := pauliZ.map Complex.ofReal

/-- The single-qubit Hadamard matrix `(1/√2) !![1, 1; 1, -1]`. -/
noncomputable def hadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • !![(1 : ℂ), 1; 1, -1]

theorem hadamard_conjTranspose : hadamardᴴ = hadamard := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hadamard, conjTranspose_apply]

private theorem inv_sqrt_two_sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast; rfl

theorem hadamard_mul_self : hadamard * hadamard = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [hadamard, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply, ite_true] <;>
    (ring_nf; rw [inv_sqrt_two_sq]; norm_num)

theorem hadamard_unitary : hadamard * hadamardᴴ = 1 := by
  rw [hadamard_conjTranspose, hadamard_mul_self]

theorem hadamard_conj_X : hadamard * pauliXc * hadamardᴴ = pauliZc := by
  rw [hadamard_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [hadamard, pauliXc, pauliZc, pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, Complex.ofReal_one] <;>
    (ring_nf; rw [inv_sqrt_two_sq]; norm_num)

theorem hadamard_conj_Z : hadamard * pauliZc * hadamardᴴ = pauliXc := by
  rw [hadamard_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [hadamard, pauliXc, pauliZc, pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, Complex.ofReal_one,
      Complex.ofReal_neg] <;>
    (ring_nf; rw [inv_sqrt_two_sq]; norm_num)

/-- Simultaneous Hadamard on all `m` spins of a row. -/
noncomputable def rowHad (m : ℕ) : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  piTensor fun _ : Fin m ↦ hadamard

theorem rowHad_unitary (m : ℕ) : rowHad m * (rowHad m)ᴴ = 1 := by
  rw [rowHad, conjTranspose_piTensor, piTensor_mul]
  simp [hadamard_unitary, piTensor_one]

/-- Inter-row physical bond `-∑_y Z_y ⊗ Z_y`. -/
noncomputable def physBond (m : ℕ) :
    Matrix ((Fin m → Fin 2) × (Fin m → Fin 2)) ((Fin m → Fin 2) × (Fin m → Fin 2)) ℂ :=
  -∑ y : Fin m, siteOp y pauliZc ⊗ₖ siteOp y pauliZc

/-- Intra-row physical Hamiltonian `-∑_y Z_y Z_{y+1} - g ∑_y X_y`. -/
noncomputable def physOnsite (m : ℕ) (g : ℝ) :
    Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  -∑ y : Fin m, bondOp y (finRotate m y) (pauliZc ⊗ₖ pauliZc) -
    (g : ℂ) • ∑ y : Fin m, siteOp y pauliXc

/-- The physical 2D square-lattice transverse-field Ising Hamiltonian
`H_{n,m}(g) = -∑_{x,y} (Z_{x,y} Z_{x+1,y} + Z_{x,y} Z_{x,y+1} + g X_{x,y})` on an `n × m`
periodic torus. -/
noncomputable def physHam (g : ℝ) (n m : ℕ) :
    Matrix (Fin n → Fin m → Fin 2) (Fin n → Fin m → Fin 2) ℂ :=
  ringHamiltonian (physBond m) n + siteSum (physOnsite m g) n

private theorem pauliXc_isHermitian : pauliXc.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliXc, pauliX]

private theorem pauliZc_isHermitian : pauliZc.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZc, pauliZ]

private theorem isHermitian_sum {α ι : Type*} {s : Finset ι}
    {f : ι → Matrix α α ℂ} (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian := by
  change (∑ i ∈ s, f i)ᴴ = ∑ i ∈ s, f i
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi ↦ hf i hi

private theorem kronecker_isHermitian {α β : Type*} {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [conjTranspose_apply, kroneckerMap_apply, star_mul']
  rw [show star (A a₂ a₁) = A a₁ a₂ from congrFun (congrFun hA a₁) a₂,
    show star (B b₂ b₁) = B b₁ b₂ from congrFun (congrFun hB b₁) b₂, mul_comm]

theorem physHam_isHermitian (g : ℝ) (n m : ℕ) : (physHam g n m).IsHermitian := by
  rw [physHam]
  refine IsHermitian.add (ringHamiltonian_isHermitian ?_ n) (siteSum_isHermitian ?_ n)
  · rw [physBond]
    refine IsHermitian.neg (isHermitian_sum fun y _ ↦ ?_)
    exact kronecker_isHermitian (siteOp_isHermitian y pauliZc_isHermitian)
      (siteOp_isHermitian y pauliZc_isHermitian)
  · rw [physOnsite]
    refine IsHermitian.sub (IsHermitian.neg (isHermitian_sum fun y _ ↦ ?_)) ?_
    · exact bondOp_isHermitian y _ (kronecker_isHermitian pauliZc_isHermitian pauliZc_isHermitian)
    · have hs : (∑ y : Fin m, siteOp y pauliXc).IsHermitian :=
        isHermitian_sum fun (y : Fin m) _ ↦ siteOp_isHermitian y pauliXc_isHermitian
      rw [IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hs.eq]

/-- The physical spectrum (eigenvalues with multiplicity) of the `L × L` square-lattice TFIM. -/
noncomputable def physicalSpectrum (g : ℝ) (L : ℕ) : (Fin L → Fin L → Fin 2) → ℝ :=
  (physHam_isHermitian g L L).eigenvalues

private theorem rowHad_conj_siteOp (m : ℕ) (y : Fin m) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    rowHad m * siteOp y A * (rowHad m)ᴴ = siteOp y (hadamard * A * hadamardᴴ) := by
  have h := conj_siteOp (fun _ : Fin m ↦ hadamard) (fun _ ↦ hadamard_unitary) y A
  simpa [rowHad, conjTranspose_piTensor] using h

private theorem rowHad_conj_bondOp {m : ℕ} (hm : 2 ≤ m) (y : Fin m) :
    rowHad m * bondOp y (finRotate m y) (pauliXc ⊗ₖ pauliXc) * (rowHad m)ᴴ =
      bondOp y (finRotate m y) (pauliZc ⊗ₖ pauliZc) := by
  have h := conj_bondOp_kronecker (fun _ : Fin m ↦ hadamard) (fun _ ↦ hadamard_unitary)
    (ne_finRotate hm y) pauliXc pauliXc
  simpa [rowHad, conjTranspose_piTensor, hadamard_conj_X] using h

private theorem map_bondOp_pauliX {m : ℕ} (y : Fin m) :
    (bondOp y (finRotate m y) (pauliX ⊗ₖ pauliX)).map Complex.ofReal =
      bondOp y (finRotate m y) (pauliXc ⊗ₖ pauliXc) := by
  ext σ τ
  simp only [Matrix.map_apply, bondOp, of_apply, kroneckerMap_apply, pauliXc]
  split_ifs <;> simp

private theorem rowModel_Cc (m : ℕ) (g : ℝ) (y : Fin m) :
    (rowModel m g).Cc y = siteOp y pauliXc := by
  simp only [RPRing.Cc, rowModel, siteOpR_map_ofReal, pauliXc]

private theorem rowModel_Dc (m : ℕ) (g : ℝ) (y : Fin m) :
    (rowModel m g).Dc y = siteOp y pauliXc := by
  rw [RPRing.Dc, rowModel_Cc]
  have hRc : (rowModel m g).Rc = 1 := by
    ext σ τ
    simp only [RPRing.Rc, rowModel, Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [hRc, Matrix.one_mul, Matrix.mul_one]

private theorem rowModel_oc (m : ℕ) (g : ℝ) :
    (rowModel m g).oc =
      -∑ y : Fin m, bondOp y (finRotate m y) (pauliXc ⊗ₖ pauliXc) -
        (g : ℂ) • ∑ y : Fin m, siteOp y pauliZc := by
  ext σ τ
  simp only [RPRing.oc, rowModel, Matrix.map_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have h := congrFun (congrFun (map_bondOp_pauliX y) σ) τ
    simpa [Matrix.map_apply] using h
  · congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have h := congrFun (congrFun (siteOpR_map_ofReal y pauliZ) σ) τ
    simpa [Matrix.map_apply, pauliZc] using h

/-- **Hadamard unitary equivalence.** For all `n, m ≥ 2`, sitewise Hadamard conjugates the
reflection-positive row-ring Hamiltonian `(rowModel m g).hamiltonian n` to `physHam g n m`. -/
theorem physHam_eq_conj (g : ℝ) {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    physHam g n m = piTensor (fun _ : Fin n ↦ rowHad m) * (rowModel m g).hamiltonian n *
      piTensor (fun _ : Fin n ↦ (rowHad m)ᴴ) := by
  rw [(rowModel m g).conj_hamiltonian (fun _ : Fin n ↦ rowHad m) (fun _ ↦ rowHad_unitary m)
    (by omega), physHam, ringHamiltonian, siteSum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← bondOp_sum]
    congr 1
    rw [physBond, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [rowModel_Cc, rowModel_Dc, rowHad_conj_siteOp, hadamard_conj_X]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [rowModel_oc, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul,
      Finset.mul_sum, Finset.sum_mul, physOnsite]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun y _ ↦ (rowHad_conj_bondOp hm y).symm
    · congr 1
      exact Finset.sum_congr rfl fun y _ ↦ by rw [rowHad_conj_siteOp, hadamard_conj_Z]

/-- On every square torus `L × L` (`L ≥ 2`), the physical Hamiltonian and `rowModel L g` have
identical spectra with multiplicity. -/
theorem physicalSpectrum_eq (g : ℝ) {L : ℕ} (hL : 2 ≤ L) :
    physicalSpectrum g L = (rowModel L g).spectrum L :=
  (rowModel L g).eigenvalues_eq_spectrum (fun _ : Fin L ↦ rowHad L) (fun _ ↦ rowHad_unitary L)
    (physHam_isHermitian g L L) (physHam_eq_conj g hL hL)

/-! ### Explicit entries of `rectHam` and exact `x ↔ y` transpose symmetry -/

/-- Flip spin `(x, y)` of a 2D bit configuration. -/
def flip2D {n m : ℕ} (x : Fin n) (y : Fin m) (σ : Fin n → Fin m → Fin 2) :
    Fin n → Fin m → Fin 2 :=
  Function.update σ x (Function.update (σ x) y (1 - σ x y))

/-- Flip the horizontal edge `(x, y) — (x + 1, y)`. -/
def flipH {n m : ℕ} (x : Fin n) (y : Fin m) (σ : Fin n → Fin m → Fin 2) :
    Fin n → Fin m → Fin 2 :=
  flip2D x y (flip2D (finRotate n x) y σ)

/-- Flip the vertical edge `(x, y) — (x, y + 1)`. -/
def flipV {n m : ℕ} (x : Fin n) (y : Fin m) (σ : Fin n → Fin m → Fin 2) :
    Fin n → Fin m → Fin 2 :=
  flip2D x y (flip2D x (finRotate m y) σ)

/-- Diagonal `Z` sum `∑_{x,y} Z(σ x y)` as an integer. -/
def zSum2D {n m : ℕ} (σ : Fin n → Fin m → Fin 2) : ℤ :=
  ∑ x : Fin n, ∑ y : Fin m, if σ x y = 0 then (1 : ℤ) else -1

private theorem pauliXc_apply (a b : Fin 2) :
    pauliXc a b = if b = 1 - a then (1 : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;> simp [pauliXc, pauliX]

private theorem pauliZc_apply (a b : Fin 2) :
    pauliZc a b = if a = b then (if a = 0 then (1 : ℂ) else -1) else 0 := by
  fin_cases a <;> fin_cases b <;> simp [pauliZc, pauliZ]

private theorem fin2_sub_ne (a : Fin 2) : 1 - a ≠ a := by fin_cases a <;> decide

private theorem fin2_eq_one_sub {a b : Fin 2} (h : b ≠ a) : b = 1 - a := by
  fin_cases a <;> fin_cases b <;> simp_all

theorem flip2D_apply {n m : ℕ} (x : Fin n) (y : Fin m) (σ : Fin n → Fin m → Fin 2)
    (i : Fin n) (j : Fin m) :
    flip2D x y σ i j = if i = x ∧ j = y then 1 - σ i j else σ i j := by
  by_cases hi : i = x
  · subst hi
    by_cases hj : j = y
    · subst hj; simp [flip2D]
    · simp [flip2D, hj]
  · simp [flip2D, hi]

theorem flipH_apply {n m : ℕ} (hn : 2 ≤ n) (x : Fin n) (y : Fin m) (σ : Fin n → Fin m → Fin 2)
    (i : Fin n) (j : Fin m) :
    flipH x y σ i j = if (i = x ∨ i = finRotate n x) ∧ j = y then 1 - σ i j else σ i j := by
  have hnx : x ≠ finRotate n x := ne_finRotate hn x
  simp only [flipH, flip2D_apply]
  by_cases hi1 : i = x <;> by_cases hi2 : i = finRotate n x <;> by_cases hj : j = y <;>
    simp_all

theorem flipV_apply {n m : ℕ} (hm : 2 ≤ m) (x : Fin n) (y : Fin m) (σ : Fin n → Fin m → Fin 2)
    (i : Fin n) (j : Fin m) :
    flipV x y σ i j = if i = x ∧ (j = y ∨ j = finRotate m y) then 1 - σ i j else σ i j := by
  have hny : y ≠ finRotate m y := ne_finRotate hm y
  simp only [flipV, flip2D_apply]
  by_cases hi : i = x <;> by_cases hj1 : j = y <;> by_cases hj2 : j = finRotate m y <;>
    simp_all

/-- Explicit matrix entries of `rectHam g n m` in the computational basis:
`-∑_{x,y} δ_{τ, flipH x y σ} - ∑_{x,y} δ_{τ, flipV x y σ} - g zSum2D(σ) δ_{σ, τ}`. -/
theorem rectHam_apply (g : ℝ) {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (σ τ : Fin n → Fin m → Fin 2) :
    rectHam g n m σ τ =
      -(∑ x : Fin n, ∑ y : Fin m, if τ = flipH x y σ then (1 : ℂ) else 0) -
      (∑ x : Fin n, ∑ y : Fin m, if τ = flipV x y σ then (1 : ℂ) else 0) -
      (if σ = τ then (g : ℂ) * (zSum2D σ : ℂ) else 0) := by
  have h1 : rectHam g n m =
      -(∑ x : Fin n, ∑ y : Fin m,
          bondOp x (finRotate n x) (siteOp y pauliXc ⊗ₖ siteOp y pauliXc)) -
      (∑ x : Fin n, ∑ y : Fin m,
          siteOp x (bondOp y (finRotate m y) (pauliXc ⊗ₖ pauliXc))) -
      (g : ℂ) • (∑ x : Fin n, ∑ y : Fin m, siteOp x (siteOp y pauliZc)) := by
    rw [rectHam, RPRing.hamiltonian]
    have hbond : ∀ x : Fin n, (rowModel m g).bond n x =
        -∑ y : Fin m, bondOp x (finRotate n x) (siteOp y pauliXc ⊗ₖ siteOp y pauliXc) := fun x ↦ by
      ext a b
      simp only [RPRing.bond, RPRing.bondMatrix, rowModel_Cc, rowModel_Dc, bondOp, of_apply,
        Matrix.neg_apply, Matrix.sum_apply]
      split_ifs <;> simp
    have hsite : ∀ x : Fin n, (rowModel m g).site n x =
        -(∑ y : Fin m, siteOp x (bondOp y (finRotate m y) (pauliXc ⊗ₖ pauliXc))) -
          (g : ℂ) • ∑ y : Fin m, siteOp x (siteOp y pauliZc) := fun x ↦ by
      rw [RPRing.site, rowModel_oc]
      ext a b
      simp only [siteOp_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.sum_apply, smul_eq_mul]
      split_ifs <;> simp [Finset.mul_sum]
    simp_rw [hbond, hsite, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.smul_sum]
    abel
  rw [h1]
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  · congr 1
    · congr 1
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      have hnx : x ≠ finRotate n x := ne_finRotate hn x
      simp only [bondOp, of_apply, kroneckerMap_apply, siteOp_apply, pauliXc_apply]
      have hiff : (τ = flipH x y σ) ↔
          ((∀ i, i ≠ x → i ≠ finRotate n x → σ i = τ i) ∧
            (∀ j, j ≠ y → σ x j = τ x j) ∧ τ x y = 1 - σ x y ∧
            (∀ j, j ≠ y → σ (finRotate n x) j = τ (finRotate n x) j) ∧
            τ (finRotate n x) y = 1 - σ (finRotate n x) y) := by
        constructor
        · rintro rfl
          refine ⟨fun i hi1 hi2 ↦ funext fun j ↦ ?_, fun j hj ↦ ?_, ?_, fun j hj ↦ ?_, ?_⟩
          · rw [flipH_apply hn, ite_eq_right (by tauto)]
          · rw [flipH_apply hn, ite_eq_right (by tauto)]
          · rw [flipH_apply hn, ite_eq_left ⟨Or.inl rfl, rfl⟩]
          · rw [flipH_apply hn, ite_eq_right (by tauto)]
          · rw [flipH_apply hn, ite_eq_left ⟨Or.inr rfl, rfl⟩]
        · rintro ⟨hrows, hx_other, hx_y, hrx_other, hrx_y⟩
          funext i j
          rw [flipH_apply hn]
          by_cases hi1 : i = x
          · subst hi1
            by_cases hj : j = y
            · subst hj; rw [ite_eq_left ⟨Or.inl rfl, rfl⟩]; exact hx_y
            · rw [ite_eq_right (by tauto)]; exact (hx_other j hj).symm
          · by_cases hi2 : i = finRotate n x
            · subst hi2
              by_cases hj : j = y
              · subst hj; rw [ite_eq_left ⟨Or.inr rfl, rfl⟩]; exact hrx_y
              · rw [ite_eq_right (by tauto)]; exact (hrx_other j hj).symm
            · rw [ite_eq_right (by tauto)]; exact (congrFun (hrows i hi1 hi2) j).symm
      by_cases ht : τ = flipH x y σ
      · have h := hiff.mp ht
        have h1 : ∀ i, i ≠ x → i ≠ finRotate n x → σ i = τ i := h.1
        have h2 : ∀ j, j ≠ y → σ x j = τ x j := h.2.1
        have h3 : τ x y = 1 - σ x y := h.2.2.1
        have h4 : ∀ j, j ≠ y → σ (finRotate n x) j = τ (finRotate n x) j := h.2.2.2.1
        have h5 : τ (finRotate n x) y = 1 - σ (finRotate n x) y := h.2.2.2.2
        split_ifs; all_goals simp_all
      · simp only [ht, ite_false]
        split_ifs with ha hb hc hd he
        · exact (ht (hiff.mpr ⟨ha, hb, hc, hd, he⟩)).elim
        all_goals simp
    · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      have hny : y ≠ finRotate m y := ne_finRotate hm y
      simp only [siteOp_apply, bondOp, of_apply, kroneckerMap_apply, pauliXc_apply]
      have hiff : (τ = flipV x y σ) ↔
          ((∀ i, i ≠ x → σ i = τ i) ∧
            (∀ j, j ≠ y → j ≠ finRotate m y → σ x j = τ x j) ∧
            τ x y = 1 - σ x y ∧ τ x (finRotate m y) = 1 - σ x (finRotate m y)) := by
        constructor
        · rintro rfl
          refine ⟨fun i hi ↦ funext fun j ↦ ?_, fun j hj1 hj2 ↦ ?_, ?_, ?_⟩
          · rw [flipV_apply hm, ite_eq_right (by tauto)]
          · rw [flipV_apply hm, ite_eq_right (by tauto)]
          · rw [flipV_apply hm, ite_eq_left ⟨rfl, Or.inl rfl⟩]
          · rw [flipV_apply hm, ite_eq_left ⟨rfl, Or.inr rfl⟩]
        · rintro ⟨hrows, hcols, hy1, hy2⟩
          funext i j
          rw [flipV_apply hm]
          by_cases hi : i = x
          · subst hi
            by_cases hj1 : j = y
            · subst hj1; rw [ite_eq_left ⟨rfl, Or.inl rfl⟩]; exact hy1
            · by_cases hj2 : j = finRotate m y
              · subst hj2; rw [ite_eq_left ⟨rfl, Or.inr rfl⟩]; exact hy2
              · rw [ite_eq_right (by tauto)]; exact (hcols j hj1 hj2).symm
          · rw [ite_eq_right (by tauto)]; exact (congrFun (hrows i hi) j).symm
      by_cases ht : τ = flipV x y σ
      · have h := hiff.mp ht
        have h1 : ∀ i, i ≠ x → σ i = τ i := h.1
        have h2 : ∀ j, j ≠ y → j ≠ finRotate m y → σ x j = τ x j := h.2.1
        have h3 : τ x y = 1 - σ x y := h.2.2.1
        have h4 : τ x (finRotate m y) = 1 - σ x (finRotate m y) := h.2.2.2
        split_ifs; all_goals simp_all
      · simp only [ht, ite_false]
        split_ifs with ha hb hc hd
        · exact (ht (hiff.mpr ⟨ha, hb, hc, hd⟩)).elim
        all_goals simp
  · by_cases hst : σ = τ
    · subst hst
      simp only [ite_true, siteOp_apply, pauliZc_apply, zSum2D, Int.cast_sum, implies_true]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> simp
    · simp only [hst, ite_false, mul_eq_zero]
      right
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      simp only [siteOp_apply, pauliZc_apply]
      by_cases h1 : ∀ i, i ≠ x → σ i = τ i
      · rw [ite_eq_left h1]
        by_cases h2 : ∀ j, j ≠ y → σ x j = τ x j
        · rw [ite_eq_left h2]
          by_cases h3 : σ x y = τ x y
          · exfalso; apply hst; funext i j
            by_cases hi : i = x
            · subst hi
              by_cases hj : j = y
              · subst hj; exact h3
              · exact h2 j hj
            · exact congrFun (h1 i hi) j
          · rw [ite_eq_right h3]
        · rw [ite_eq_right h2]
      · rw [ite_eq_right h1]

/-- Gibbs trace is invariant under reindexing the basis by an equivalence `e`. -/
theorem gibbsTrace_reindex {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (H : Matrix α α ℂ) (t : ℝ) :
    gibbsTrace (Matrix.reindex e e H) t = gibbsTrace H t := by
  let f : Matrix α α ℂ ≃ₐ[ℂ] Matrix β β ℂ := Matrix.reindexAlgEquiv ℂ ℂ e
  have hf : Continuous f := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact (continuous_apply (e.symm j)).comp (continuous_apply (e.symm i))
  have hfinv : Continuous f.symm := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact (continuous_apply (e j)).comp (continuous_apply (e i))
  have hE : NormedSpace.exp ((-(t : ℂ)) • Matrix.reindex e e H) =
      Matrix.reindex e e (NormedSpace.exp ((-(t : ℂ)) • H)) := by
    have htsum : f (∑' n : ℕ, ((n.factorial : ℚ)⁻¹ • ((-(t : ℂ)) • H) ^ n)) =
        ∑' n : ℕ, f ((n.factorial : ℚ)⁻¹ • ((-(t : ℂ)) • H) ^ n) :=
      Function.LeftInverse.map_tsum (g := f.toAddMonoidHom) _ hf hfinv f.left_inv
    change NormedSpace.exp ((-(t : ℂ)) • Matrix.reindex e e H) =
      f (NormedSpace.exp ((-(t : ℂ)) • H))
    rw [NormedSpace.exp_eq_tsum_rat, NormedSpace.exp_eq_tsum_rat]
    dsimp only
    rw [htsum]
    congr 1
    funext n
    have hsm : f ((-(t : ℂ)) • H) = (-(t : ℂ)) • Matrix.reindex e e H := by
      rw [map_smul]; rfl
    rw [← hsm, ← map_pow]
    ext i j
    simp [f, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [gibbsTrace, gibbsTrace, hE]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun a ↦ NormedSpace.exp ((-(t : ℂ)) • H) a a)

/-- Swapping `x ↔ y` coordinates maps `rectHam g n m` identically to `rectHam g m n`. -/
theorem rectHam_transpose_reindex (g : ℝ) {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Matrix.reindex (Equiv.piComm fun _ : Fin n ↦ fun _ : Fin m ↦ Fin 2)
      (Equiv.piComm fun _ : Fin n ↦ fun _ : Fin m ↦ Fin 2) (rectHam g n m) =
      rectHam g m n := by
  ext σ τ
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [rectHam_apply g hn hm, rectHam_apply g hm hn]
  set σ' : Fin n → Fin m → Fin 2 := fun x y ↦ σ y x
  set τ' : Fin n → Fin m → Fin 2 := fun x y ↦ τ y x
  have heq : (σ' = τ') ↔ (σ = τ) := by
    constructor <;> intro h <;> funext a b
    · exact congrFun (congrFun h b) a
    · exact congrFun (congrFun h b) a
  have hz : zSum2D σ' = zSum2D σ := by
    simp only [zSum2D, σ']
    exact Finset.sum_comm
  have hHV : ∀ (x : Fin n) (y : Fin m), (τ' = flipH x y σ') ↔ (τ = flipV y x σ) := fun x y ↦ by
    constructor <;> intro h <;> funext a b
    · have h1 := congrFun (congrFun h b) a
      simpa only [τ', σ', flipH_apply hn, flipV_apply hn, and_comm] using h1
    · have h1 := congrFun (congrFun h b) a
      simpa only [τ', σ', flipH_apply hn, flipV_apply hn, and_comm] using h1
  have hVH : ∀ (x : Fin n) (y : Fin m), (τ' = flipV x y σ') ↔ (τ = flipH y x σ) := fun x y ↦ by
    constructor <;> intro h <;> funext a b
    · have h1 := congrFun (congrFun h b) a
      simpa only [τ', σ', flipV_apply hm, flipH_apply hm, and_comm] using h1
    · have h1 := congrFun (congrFun h b) a
      simpa only [τ', σ', flipV_apply hm, flipH_apply hm, and_comm] using h1
  have hS1 : (∑ x : Fin n, ∑ y : Fin m, if τ' = flipH x y σ' then (1 : ℂ) else 0) =
      ∑ y : Fin m, ∑ x : Fin n, if τ = flipV y x σ then (1 : ℂ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ if_congr (hHV x y) rfl rfl
  have hS2 : (∑ x : Fin n, ∑ y : Fin m, if τ' = flipV x y σ' then (1 : ℂ) else 0) =
      ∑ y : Fin m, ∑ x : Fin n, if τ = flipH y x σ then (1 : ℂ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ if_congr (hVH x y) rfl rfl
  have hD : (if σ' = τ' then (g : ℂ) * (zSum2D σ' : ℂ) else 0) =
      (if σ = τ then (g : ℂ) * (zSum2D σ : ℂ) else 0) :=
    if_congr heq (by rw [hz]) rfl
  change -(∑ x : Fin n, ∑ y : Fin m, if τ' = flipH x y σ' then (1 : ℂ) else 0) -
      (∑ x : Fin n, ∑ y : Fin m, if τ' = flipV x y σ' then (1 : ℂ) else 0) -
      (if σ' = τ' then (g : ℂ) * (zSum2D σ' : ℂ) else 0) = _
  rw [hS1, hS2, hD]
  ring

/-- **Exact `x ↔ y` transpose symmetry of the 2D partition function.** -/
theorem Z_transpose (g : ℝ) {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (β : ℝ) :
    Z g n m β = Z g m n β := by
  change gibbsTrace (rectHam g n m) β = gibbsTrace (rectHam g m n) β
  rw [← rectHam_transpose_reindex g hn hm, gibbsTrace_reindex]

/-! ### Construction of `Spacetime.CubeData` and `Spacetime.WindowInput` -/

theorem spatialMomentBounds_x (g : ℝ) (m : ℕ) {β : ℝ} (hβ : 0 < β) :
    SpatialMomentBounds (fun n ↦ Z g n m β) 2 :=
  (rowModel m g).spatialMomentBounds β hβ

theorem spatialMomentBounds_y (g : ℝ) {n : ℕ} (hn : 2 ≤ n) {β : ℝ} (hβ : 0 < β) :
    SpatialMomentBounds (fun m ↦ Z g n m β) 2 where
  sq_le m hm hme := by
    rw [Z_transpose g hn (by omega), Z_transpose g hn hm]
    exact ((rowModel n g).spatialMomentBounds β hβ).sq_le m hm hme
  squaring m hm hme := by
    rw [Z_transpose g hn (by omega), Z_transpose g hn (by omega), Z_transpose g hn hm]
    exact ((rowModel n g).spatialMomentBounds β hβ).squaring m hm hme
  le_rpow p q hp hpq hpe hqe := by
    rw [Z_transpose g hn (hp.trans hpq), Z_transpose g hn hp]
    exact ((rowModel n g).spatialMomentBounds β hβ).le_rpow p q hp hpq hpe hqe

private theorem Z_eq_partitionFunction_row (g : ℝ) (n m : ℕ) (β : ℝ) :
    Z g n m β = CertifiedGaps.partitionFunction (rowModel m g).spectrum n β :=
  (rowModel m g).partitionFunction_eq_sum n β

private theorem Z_eq_partitionFunction_phys (g : ℝ) {L : ℕ} (hL : 2 ≤ L) (β : ℝ) :
    Z g L L β = CertifiedGaps.partitionFunction (physicalSpectrum g) L β := by
  rw [Z_eq_partitionFunction_row, CertifiedGaps.partitionFunction, CertifiedGaps.partitionFunction,
    physicalSpectrum_eq g hL]

/-- **2+1D `CubeData` for the square-lattice TFIM** starting at even side `n₀ ≥ 2` and inverse
temperature `β₀ > 0`. All six directional inequalities are proved directly from
`RPRing.spatialMomentBounds`, `Z_transpose`, and thermal purity squaring. -/
noncomputable def squareCubeData (g : ℝ) {n₀ : ℕ} (hn₀ : 2 ≤ n₀) (hn₀e : Even n₀)
    {β₀ : ℝ} (hβ₀ : 0 < β₀) : CubeData where
  Z x y t := Z g (n₀ * 2 ^ x) (n₀ * 2 ^ y) (β₀ * 2 ^ t)
  positive x y t := Z_pos g _ _ _
  x_le x y t := by
    have hmul : n₀ * 2 ^ (x + 1) = 2 * (n₀ * 2 ^ x) := by ring
    have hge : 2 ≤ n₀ * 2 ^ x := by
      calc 2 ≤ n₀ := hn₀
        _ = n₀ * 1 := (mul_one n₀).symm
        _ ≤ n₀ * 2 ^ x := Nat.mul_le_mul_left n₀ Nat.one_le_two_pow
    have he : Even (n₀ * 2 ^ x) := hn₀e.mul_right _
    rw [px, hmul, div_le_one (sq_pos_of_pos (Z_pos g _ _ _))]
    exact (spatialMomentBounds_x g _ (by positivity)).sq_le _ hge he
  y_le x y t := by
    have hmul : n₀ * 2 ^ (y + 1) = 2 * (n₀ * 2 ^ y) := by ring
    have hgx : 2 ≤ n₀ * 2 ^ x := by
      calc 2 ≤ n₀ := hn₀
        _ = n₀ * 1 := (mul_one n₀).symm
        _ ≤ n₀ * 2 ^ x := Nat.mul_le_mul_left n₀ Nat.one_le_two_pow
    have hgy : 2 ≤ n₀ * 2 ^ y := by
      calc 2 ≤ n₀ := hn₀
        _ = n₀ * 1 := (mul_one n₀).symm
        _ ≤ n₀ * 2 ^ y := Nat.mul_le_mul_left n₀ Nat.one_le_two_pow
    have he : Even (n₀ * 2 ^ y) := hn₀e.mul_right _
    rw [py, hmul, div_le_one (sq_pos_of_pos (Z_pos g _ _ _))]
    exact (spatialMomentBounds_y g hgx (by positivity)).sq_le _ hgy he
  t_le x y t := by
    have hmul : β₀ * 2 ^ (t + 1) = 2 * (β₀ * 2 ^ t) := by ring
    rw [pt, hmul, Z_eq_partitionFunction_row, Z_eq_partitionFunction_row]
    exact thermalPurity_le_one (rowModel _ g).spectrum _ _
  x_square x y t := by
    have h1 : n₀ * 2 ^ (x + 1) = 2 * (n₀ * 2 ^ x) := by ring
    have h2 : n₀ * 2 ^ (x + 1 + 1) = 2 * (2 * (n₀ * 2 ^ x)) := by ring
    have hge : 2 ≤ n₀ * 2 ^ x := by
      calc 2 ≤ n₀ := hn₀
        _ = n₀ * 1 := (mul_one n₀).symm
        _ ≤ n₀ * 2 ^ x := Nat.mul_le_mul_left n₀ Nat.one_le_two_pow
    have he : Even (n₀ * 2 ^ x) := hn₀e.mul_right _
    rw [px, px, h1, h2]
    exact one_sub_div_le_squaringDefect (Z_pos g _ _ _) (Z_pos g _ _ _)
      ((spatialMomentBounds_x g _ (by positivity)).squaring _ hge he)
  y_square x y t := by
    have h1 : n₀ * 2 ^ (y + 1) = 2 * (n₀ * 2 ^ y) := by ring
    have h2 : n₀ * 2 ^ (y + 1 + 1) = 2 * (2 * (n₀ * 2 ^ y)) := by ring
    have hgx : 2 ≤ n₀ * 2 ^ x := by
      calc 2 ≤ n₀ := hn₀
        _ = n₀ * 1 := (mul_one n₀).symm
        _ ≤ n₀ * 2 ^ x := Nat.mul_le_mul_left n₀ Nat.one_le_two_pow
    have hgy : 2 ≤ n₀ * 2 ^ y := by
      calc 2 ≤ n₀ := hn₀
        _ = n₀ * 1 := (mul_one n₀).symm
        _ ≤ n₀ * 2 ^ y := Nat.mul_le_mul_left n₀ Nat.one_le_two_pow
    have he : Even (n₀ * 2 ^ y) := hn₀e.mul_right _
    rw [py, py, h1, h2]
    exact one_sub_div_le_squaringDefect (Z_pos g _ _ _) (Z_pos g _ _ _)
      ((spatialMomentBounds_y g hgx (by positivity)).squaring _ hgy he)
  t_square x y t := by
    have h1 : β₀ * 2 ^ (t + 1) = 2 * (β₀ * 2 ^ t) := by ring
    have h2 : β₀ * 2 ^ (t + 1 + 1) = 2 * (2 * (β₀ * 2 ^ t)) := by ring
    rw [pt, pt, h1, h2]
    simp only [Z_eq_partitionFunction_row]
    exact one_sub_thermalPurity_two_mul_le (rowModel _ g).spectrum _ _

theorem squareCubeData_transpose (g : ℝ) {n₀ : ℕ} (hn₀ : 2 ≤ n₀) (hn₀e : Even n₀)
    {β₀ : ℝ} (hβ₀ : 0 < β₀) (x y t : ℕ) :
    (squareCubeData g hn₀ hn₀e hβ₀).Z x y t = (squareCubeData g hn₀ hn₀e hβ₀).Z y x t := by
  have hgx : 2 ≤ n₀ * 2 ^ x := by
    calc 2 ≤ n₀ := hn₀
      _ = n₀ * 1 := (mul_one n₀).symm
      _ ≤ n₀ * 2 ^ x := Nat.mul_le_mul_left n₀ Nat.one_le_two_pow
  have hgy : 2 ≤ n₀ * 2 ^ y := by
    calc 2 ≤ n₀ := hn₀
      _ = n₀ * 1 := (mul_one n₀).symm
      _ ≤ n₀ * 2 ^ y := Nat.mul_le_mul_left n₀ Nat.one_le_two_pow
  exact Z_transpose g hgx hgy _

/-- **2+1D spatial window interpolation (`WindowInput`)** for the physical square-lattice TFIM:
for every `j` and every even square side `L ∈ [n₀ 2^j, 2 n₀ 2^j]`,
`cube D j j j ≤ P_τ(L, L, 2^j β₀)`. -/
theorem squareWindowInput (g : ℝ) {n₀ : ℕ} (hn₀ : 2 ≤ n₀) (hn₀e : Even n₀)
    {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    WindowInput (squareCubeData g hn₀ hn₀e hβ₀) (physicalSpectrum g) n₀ β₀ := by
  intro j L hlow hhigh hLe
  set D := squareCubeData g hn₀ hn₀e hβ₀
  set N : ℕ := n₀ * 2 ^ j
  set b : ℝ := β₀ * 2 ^ j
  have hN2 : 2 ≤ N := by
    calc 2 ≤ n₀ := hn₀
      _ = n₀ * 1 := (mul_one n₀).symm
      _ ≤ n₀ * 2 ^ j := Nat.mul_le_mul_left n₀ Nat.one_le_two_pow
  have hNe : Even N := hn₀e.mul_right _
  have hL2 : 2 ≤ L := hN2.trans hlow
  have hb : 0 < b := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hN2pos : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * N by omega)
  have hcube_eq : cube D j j j = Z g (2 * N) (2 * N) (2 * b) / Z g N N b ^ 8 := by
    have hx : n₀ * 2 ^ (j + 1) = 2 * N := by simp only [N]; ring
    have ht : β₀ * 2 ^ (j + 1) = 2 * b := by simp only [b]; ring
    have hD : cube D j j j =
        (Z g (2 * N) N b / Z g N N b ^ 2) ^ 4 *
        (Z g (2 * N) (2 * N) b / Z g (2 * N) N b ^ 2) ^ 2 *
        (Z g (2 * N) (2 * N) (2 * b) / Z g (2 * N) (2 * N) b ^ 2) := by
      simp only [cube, px, py, pt, D, squareCubeData, hx, ht, N, b]
    rw [hD]
    field_simp [(Z_pos g N N b).ne', (Z_pos g (2 * N) N b).ne', (Z_pos g (2 * N) (2 * N) b).ne']
  have hcube_pos : 0 < cube D j j j := by
    rw [hcube_eq]; exact div_pos (Z_pos g _ _ _) (pow_pos (Z_pos g _ _ _) 8)
  have hcube_le1 : cube D j j j ≤ 1 := by
    have h1 : px D.Z j j j ≤ 1 := D.x_le j j j
    have h2 : py D.Z (j + 1) j j ≤ 1 := D.y_le (j + 1) j j
    have h3 : pt D.Z (j + 1) (j + 1) j ≤ 1 := D.t_le (j + 1) (j + 1) j
    have p1 : 0 ≤ px D.Z j j j := (px_pos D j j j).le
    have p2 : 0 ≤ py D.Z (j + 1) j j := (py_pos D (j + 1) j j).le
    have p3 : 0 ≤ pt D.Z (j + 1) (j + 1) j := (pt_pos D (j + 1) (j + 1) j).le
    calc cube D j j j = px D.Z j j j ^ 4 * py D.Z (j + 1) j j ^ 2 * pt D.Z (j + 1) (j + 1) j := rfl
      _ ≤ 1 ^ 4 * 1 ^ 2 * 1 := by gcongr
      _ = 1 := by norm_num
  -- Numerator bound: Z(2N, 2N, 2b) ^ ((L / (2N))^2) ≤ Z(L, L, 2b)
  set θ : ℝ := ((L : ℝ) / ((2 * N : ℕ) : ℝ)) ^ 2
  have hθ_pos : 0 < θ := by positivity
  have hθ_le1 : θ ≤ 1 := by
    have hr : (L : ℝ) / ((2 * N : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hN2pos]; exact_mod_cast hhigh
    nlinarith [div_nonneg hLpos.le hN2pos.le]
  have hnum : Z g (2 * N) (2 * N) (2 * b) ^ θ ≤ Z g L L (2 * b) := by
    have h_y : Z g (2 * N) (2 * N) (2 * b) ≤
        Z g (2 * N) L (2 * b) ^ (((2 * N : ℕ) : ℝ) / (L : ℝ)) :=
      (spatialMomentBounds_y g (by omega) (by positivity)).le_rpow L (2 * N) hL2 hhigh hLe
        (even_two_mul N)
    have h_x : Z g (2 * N) L (2 * b) ≤
        Z g L L (2 * b) ^ (((2 * N : ℕ) : ℝ) / (L : ℝ)) :=
      (spatialMomentBounds_x g L (by positivity)).le_rpow L (2 * N) hL2 hhigh hLe (even_two_mul N)
    have hboth : Z g (2 * N) (2 * N) (2 * b) ≤
        Z g L L (2 * b) ^ ((((2 * N : ℕ) : ℝ) / (L : ℝ)) ^ 2) := by
      calc Z g (2 * N) (2 * N) (2 * b)
          ≤ Z g (2 * N) L (2 * b) ^ (((2 * N : ℕ) : ℝ) / (L : ℝ)) := h_y
        _ ≤ (Z g L L (2 * b) ^ (((2 * N : ℕ) : ℝ) / (L : ℝ))) ^
              (((2 * N : ℕ) : ℝ) / (L : ℝ)) :=
            Real.rpow_le_rpow (Z_pos g _ _ _).le h_x (by positivity)
        _ = Z g L L (2 * b) ^ ((((2 * N : ℕ) : ℝ) / (L : ℝ)) ^ 2) := by
            rw [← Real.rpow_mul (Z_pos g _ _ _).le, sq]
    have hmul_inv : ((((2 * N : ℕ) : ℝ) / (L : ℝ)) ^ 2) * θ = 1 := by
      simp only [θ]; field_simp [hLpos.ne', hN2pos.ne']
    calc Z g (2 * N) (2 * N) (2 * b) ^ θ
        ≤ (Z g L L (2 * b) ^ ((((2 * N : ℕ) : ℝ) / (L : ℝ)) ^ 2)) ^ θ :=
          Real.rpow_le_rpow (Z_pos g _ _ _).le hboth hθ_pos.le
      _ = Z g L L (2 * b) := by
          rw [← Real.rpow_mul (Z_pos g _ _ _).le, hmul_inv, Real.rpow_one]
  -- Denominator bound: Z(L, L, b)^2 ≤ (Z(N, N, b)^8) ^ θ
  have hden : Z g L L b ^ 2 ≤ (Z g N N b ^ 8) ^ θ := by
    have h_x : Z g L N b ≤ Z g N N b ^ ((L : ℝ) / (N : ℝ)) :=
      (spatialMomentBounds_x g N hb).le_rpow N L hN2 hlow hNe hLe
    have h_y : Z g L L b ≤ Z g L N b ^ ((L : ℝ) / (N : ℝ)) :=
      (spatialMomentBounds_y g hL2 hb).le_rpow N L hN2 hlow hNe hLe
    have hboth : Z g L L b ≤ Z g N N b ^ (((L : ℝ) / (N : ℝ)) ^ 2) := by
      calc Z g L L b
          ≤ Z g L N b ^ ((L : ℝ) / (N : ℝ)) := h_y
        _ ≤ (Z g N N b ^ ((L : ℝ) / (N : ℝ))) ^ ((L : ℝ) / (N : ℝ)) :=
            Real.rpow_le_rpow (Z_pos g _ _ _).le h_x (by positivity)
        _ = Z g N N b ^ (((L : ℝ) / (N : ℝ)) ^ 2) := by
            rw [← Real.rpow_mul (Z_pos g _ _ _).le, sq]
    have hexp : (((L : ℝ) / (N : ℝ)) ^ 2) * 2 = (8 : ℝ) * θ := by
      simp only [θ, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hNpos.ne']
      ring
    calc Z g L L b ^ 2
        ≤ (Z g N N b ^ (((L : ℝ) / (N : ℝ)) ^ 2)) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (Z_pos g _ _ _).le hboth 2
      _ = Z g N N b ^ ((((L : ℝ) / (N : ℝ)) ^ 2) * (2 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Z_pos g _ _ _).le]; norm_cast
      _ = Z g N N b ^ ((8 : ℝ) * θ) := by rw [hexp]
      _ = (Z g N N b ^ (8 : ℕ)) ^ θ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Z_pos g _ _ _).le]; norm_cast
  -- Combine: Q_j ≤ Q_j ^ θ ≤ Z(L, L, 2b) / Z(L, L, b)^2 = thermalPurity (physicalSpectrum g) L b
  have hQ_le : cube D j j j ≤ (cube D j j j) ^ θ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hcube_pos hcube_le1 hθ_le1
  have hdiv : (cube D j j j) ^ θ ≤ Z g L L (2 * b) / Z g L L b ^ 2 := by
    rw [hcube_eq, Real.div_rpow (Z_pos g _ _ _).le (pow_nonneg (Z_pos g _ _ _).le 8)]
    exact div_le_div₀ (Z_pos g _ _ _).le hnum (sq_pos_of_pos (Z_pos g _ _ _)) hden
  have htp : CertifiedGaps.thermalPurity (physicalSpectrum g) L b =
      Z g L L (2 * b) / Z g L L b ^ 2 := by
    rw [CertifiedGaps.thermalPurity, ← Z_eq_partitionFunction_phys g hL2 (2 * b),
      ← Z_eq_partitionFunction_phys g hL2 b]
  rw [htp]
  exact hQ_le.trans hdiv

/-- **End-to-end 2+1D direct-temperature bootstrap for the physical square-lattice TFIM.**
From the two scalar seed bounds `P_y(4, 2, 2β) ≥ 1 - ex` and `P_τ(4, 4, β) ≥ 1 - et`, a valid
prefix `(ex, et) ↦ (a, b, c)`, and a valid `CubeChainCertificate` starting from `(a, b, c)`,
every even square torus `L × L` (`L ≥ 4`) of `physHam g L L` has a unique ground state and
spectral gap `Δ_{L,L} > log r / (2β)`. -/
theorem gapGT_of_direct_seeds (g : ℝ) {β : ℝ} (hβ : 0 < β)
    {ex et : ℚ} (cert : CubeChainCertificate)
    (hpre : directPrefixOk ex et (cert.aAt 0) (cert.bAt 0) (cert.cAt 0) = true)
    (hv : cert.Valid = true)
    (hux : 1 - (ex : ℝ) ≤ Z g 4 4 (2 * β) / Z g 4 2 (2 * β) ^ 2)
    (hut : 1 - (et : ℝ) ≤ Z g 4 4 (2 * β) / Z g 4 4 β ^ 2)
    {L : ℕ} (hL : 4 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum g L) (Real.log (cert.r : ℝ) / (2 * β)) := by
  set D₂ := squareCubeData g (n₀ := 2) le_rfl (by decide) hβ
  have hW₂ := squareWindowInput g (n₀ := 2) le_rfl (by decide) hβ
  have hW₄ : WindowInput (D₂.shift 1) (physicalSpectrum g) 4 (2 * β) := by
    simpa [mul_comm] using window_shift D₂ (physicalSpectrum g) hW₂ 1
  have hseed : SeedBounds (D₂.shift 1) (cert.aAt 0 : ℝ) (cert.bAt 0 : ℝ) (cert.cAt 0 : ℝ) 0 0 0 :=
    direct_temperature_prefix D₂ (squareCubeData_transpose g le_rfl (by decide) hβ) hpre
      (by simpa [D₂, squareCubeData, py, mul_comm] using hux)
      (by simpa [D₂, squareCubeData, pt, mul_comm] using hut)
  exact cert.gapGT_of_valid (D₂.shift 1) (physicalSpectrum g) (by norm_num) (by positivity)
    hW₄ hv hseed hL hLe

end Leaderboard.TwoDim.SquareTFIM
