/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import CertifiedGaps.Ring.Gap
import CertifiedGaps.Local.SpinHalf
import CertifiedGaps.Local.SpinHalfRotation

/-!
# The frustrated two-leg spin-½ Heisenberg ladder

The frustrated two-leg spin-½ Heisenberg ladder with diagonal couplings `J×` (`|J×| ≤ 1`),
leg coupling `J∥ = 1`, and rung coupling `J⊥` on a periodic ring of `L` two-spin rungs
(`Fin 2 × Fin 2`):

`H_L = ∑ⱼ [ (S_{1,j}·S_{1,j+1} + S_{2,j}·S_{2,j+1})`
`          + J× (S_{1,j}·S_{2,j+1} + S_{2,j}·S_{1,j+1}) + J⊥ S_{1,j}·S_{2,j} ]`.

In the unrotated physical `Sᶻ` basis, the real symmetric rung involution
`rungRefl = J ⊗ J` (`J = 2 i Sʸ = !![0, 1; -1, 0]`) commutes with the rung exchange `S₁·S₂` and
maps `P_k ↦ s_k P_k` (`s = (-1, 1, -1)`), so `-h` has the exact reflected RP factorization
`((1 + J×)/2) ∑_k (P_k ⊗ 1 + 1 ⊗ P_k) ⊗ rungRefl (P_k ⊗ 1 + 1 ⊗ P_k) rungRefl +
 ((1 - J×)/2) ∑_k (P_k ⊗ 1 - 1 ⊗ P_k) ⊗ rungRefl (P_k ⊗ 1 - 1 ⊗ P_k) rungRefl`
(`bondMatrix_eq`), and `o = J⊥ S₁·S₂` (`oc_eq`). No frame change is needed:
`(model Jx Jperp).spectrum` is directly the physical spectrum.
-/

open Matrix Real
open scoped Kronecker

namespace Leaderboard.Models.FrustratedLadder

open CertifiedGaps CertifiedGaps.SpinHalf

private theorem neg_kron {α β γ δ R : Type*} [Ring R]
    (A : Matrix α β R) (B : Matrix γ δ R) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨a, c⟩ ⟨b, d⟩; simp [kroneckerMap_apply]

private theorem kron_neg {α β γ δ R : Type*} [Ring R]
    (A : Matrix α β R) (B : Matrix γ δ R) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨a, c⟩ ⟨b, d⟩; simp [kroneckerMap_apply]

private theorem sub_kron {α β γ δ R : Type*} [Ring R]
    (A B : Matrix α β R) (C : Matrix γ δ R) : (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨a, c⟩ ⟨b, d⟩; simp [kroneckerMap_apply, sub_mul]

private theorem kron_sub {α β γ δ R : Type*} [Ring R]
    (A : Matrix α β R) (B C : Matrix γ δ R) : A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨a, c⟩ ⟨b, d⟩; simp [kroneckerMap_apply, mul_sub]

private theorem map_mul_ofReal {m : Type*} [Fintype m] (A B : Matrix m m ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem map_smul_ofReal {m n : Type*} (r : ℝ) (A : Matrix m n ℝ) :
    (r • A).map Complex.ofReal = (r : ℂ) • A.map Complex.ofReal := by
  ext i j; simp [Complex.ofReal_mul]

/-- The real antisymmetric spin-flip matrix `J = 2 i Sʸ = !![0, 1; -1, 0]`. -/
def J : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

theorem J_transpose : Jᵀ = -J := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [J]

theorem J_mul_J : J * J = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [J, mul_apply, Fin.sum_univ_two]

/-- The real symmetric rung involution `F = J ⊗ J = -σʸ ⊗ σʸ`. -/
def rungRefl : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := J ⊗ₖ J

theorem rungRefl_transpose : rungReflᵀ = rungRefl := by
  rw [rungRefl, ← kroneckerMap_transpose, J_transpose, neg_kron, kron_neg, neg_neg]

theorem rungRefl_sq : rungRefl * rungRefl = 1 := by
  rw [rungRefl, ← mul_kronecker_mul, J_mul_J, neg_kron, kron_neg, neg_neg, one_kronecker_one]

/-- Real sign `sR = (-1, 1, -1)` of `P_k` under conjugation by `J`. -/
def sR : Fin 3 → ℝ := ![-1, 1, -1]

theorem J_mul_P_mul_J (k : Fin 3) : J * P k * J = -(sR k) • P k := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [J, P, sR, mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Physical rung exchange `S₁·S₂ = Sˣ⊗Sˣ - (iSʸ)⊗(iSʸ) + Sᶻ⊗Sᶻ` as a real matrix. -/
noncomputable def physRungExchange : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  P 0 ⊗ₖ P 0 - P 1 ⊗ₖ P 1 + P 2 ⊗ₖ P 2

theorem physRungExchange_transpose : physRungExchangeᵀ = physRungExchange := by
  rw [physRungExchange, transpose_add, transpose_sub]
  simp only [← kroneckerMap_transpose]
  have h0 : (P 0)ᵀ = P 0 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [P]
  have h1 : (P 1)ᵀ = -P 1 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [P]
  have h2 : (P 2)ᵀ = P 2 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [P]
  rw [h0, h1, h2, neg_kron, kron_neg, neg_neg]

theorem rungRefl_mul_physRungExchange :
    rungRefl * physRungExchange * rungRefl = physRungExchange := by
  have hk (k : Fin 3) : rungRefl * (P k ⊗ₖ P k) * rungRefl = P k ⊗ₖ P k := by
    rw [rungRefl, ← mul_kronecker_mul, ← mul_kronecker_mul, J_mul_P_mul_J,
      smul_kronecker, kronecker_smul, smul_smul]
    have hs : (-(sR k)) * (-(sR k)) = 1 := by fin_cases k <;> norm_num [sR]
    rw [hs, one_smul]
  rw [physRungExchange, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
    hk 0, hk 1, hk 2]

/-- The frustrated two-leg spin-½ Heisenberg ladder `(Jx, Jperp)` as a reflection-positive ring
of rungs in the unrotated physical `Sᶻ` basis, with internal rung reflection `rungRefl = J ⊗ J`. -/
noncomputable def model (Jx Jperp : ℝ) : RPRing (Fin 2 × Fin 2) (Fin 2 × Fin 3) where
  C := fun α ↦
    if α.1 = 0 then
      Real.sqrt ((1 + Jx) / 2) • (P α.2 ⊗ₖ 1 + 1 ⊗ₖ P α.2)
    else
      Real.sqrt ((1 - Jx) / 2) • (P α.2 ⊗ₖ 1 - 1 ⊗ₖ P α.2)
  o := Jperp • physRungExchange
  C_symm α := by
    rcases P_symm α.2 with hs | ha
    · left
      split_ifs <;>
        simp [transpose_smul, transpose_add, transpose_sub, ← kroneckerMap_transpose, hs]
    · right
      split_ifs <;>
        (simp [transpose_smul, transpose_add, ← kroneckerMap_transpose, ha,
          neg_kron, kron_neg, sub_eq_add_neg, smul_add]; abel)
  o_symm := by rw [transpose_smul, physRungExchange_transpose]
  refl := rungRefl
  refl_symm := rungRefl_transpose
  refl_sq := rungRefl_sq
  refl_o := by rw [Matrix.mul_smul, Matrix.smul_mul, rungRefl_mul_physRungExchange]

private theorem Rc_conj_P1 (Jx Jperp : ℝ) (k : Fin 3) :
    (model Jx Jperp).Rc * (Pc k ⊗ₖ 1) * (model Jx Jperp).Rc = s k • (Pc k ⊗ₖ 1) := by
  have hreal : rungRefl * (P k ⊗ₖ 1) * rungRefl = sR k • (P k ⊗ₖ 1) := by
    rw [rungRefl, ← mul_kronecker_mul, ← mul_kronecker_mul, J_mul_P_mul_J, Matrix.mul_one,
      J_mul_J, smul_kronecker, kron_neg, neg_smul, smul_neg, neg_neg]
  have hmap := congrArg (Matrix.map · Complex.ofReal) hreal
  rw [map_mul_ofReal, map_mul_ofReal, map_smul_ofReal] at hmap
  have h1 : (P k ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofReal = Pc k ⊗ₖ 1 := by
    ext ⟨a, b⟩ ⟨c', d⟩; by_cases hbd : b = d <;> simp [Pc, kroneckerMap_apply, one_apply, hbd]
  have hs : ((sR k : ℝ) : ℂ) = s k := by fin_cases k <;> simp [sR, s]
  change rungRefl.map Complex.ofReal * (Pc k ⊗ₖ 1) * rungRefl.map Complex.ofReal = _
  rw [← h1, ← hs]
  exact hmap

private theorem Rc_conj_P2 (Jx Jperp : ℝ) (k : Fin 3) :
    (model Jx Jperp).Rc * (1 ⊗ₖ Pc k) * (model Jx Jperp).Rc = s k • (1 ⊗ₖ Pc k) := by
  have hreal : rungRefl * (1 ⊗ₖ P k) * rungRefl = sR k • (1 ⊗ₖ P k) := by
    rw [rungRefl, ← mul_kronecker_mul, ← mul_kronecker_mul, J_mul_P_mul_J, Matrix.mul_one,
      J_mul_J, kronecker_smul, neg_kron, neg_smul, smul_neg, neg_neg]
  have hmap := congrArg (Matrix.map · Complex.ofReal) hreal
  rw [map_mul_ofReal, map_mul_ofReal, map_smul_ofReal] at hmap
  have h2 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ P k).map Complex.ofReal = 1 ⊗ₖ Pc k := by
    ext ⟨a, b⟩ ⟨c', d⟩; by_cases hac : a = c' <;> simp [Pc, kroneckerMap_apply, one_apply, hac]
  have hs : ((sR k : ℝ) : ℂ) = s k := by fin_cases k <;> simp [sR, s]
  change rungRefl.map Complex.ofReal * (1 ⊗ₖ Pc k) * rungRefl.map Complex.ofReal = _
  rw [← h2, ← hs]
  exact hmap

/-- The on-site term of `model Jx Jperp` is the physical rung Heisenberg exchange `J⊥ S₁·S₂`. -/
theorem oc_eq (Jx Jperp : ℝ) :
    (model Jx Jperp).oc = (Jperp : ℂ) • ∑ k : Fin 3, spinHalf k ⊗ₖ spinHalf k := by
  have hmap : physRungExchange.map Complex.ofReal =
      Pc 0 ⊗ₖ Pc 0 - Pc 1 ⊗ₖ Pc 1 + Pc 2 ⊗ₖ Pc 2 := by
    ext ⟨a, b⟩ ⟨c', d⟩
    simp [physRungExchange, Pc, kroneckerMap_apply]
  have hsum : Pc 0 ⊗ₖ Pc 0 - Pc 1 ⊗ₖ Pc 1 + Pc 2 ⊗ₖ Pc 2 =
      ∑ k : Fin 3, spinHalf k ⊗ₖ spinHalf k := by
    rw [Fin.sum_univ_three]
    have hc0 : c 0 = 1 := rfl
    have hc1 : c 1 = Complex.I := rfl
    have hc2 : c 2 = 1 := rfl
    simp only [Pc_eq, hc0, hc1, hc2, one_smul, smul_kronecker, kronecker_smul, smul_smul,
      Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
  change (Jperp • physRungExchange).map Complex.ofReal = _
  rw [map_smul_ofReal, hmap, hsum]

/-- For every `|Jx| ≤ 1`, the bond matrix of `model Jx Jperp` is the exact physical frustrated
two-leg ladder bond `S₁·S₁' + S₂·S₂' + J× (S₁·S₂' + S₂·S₁')`. -/
theorem bondMatrix_eq {Jx : ℝ} (h1 : -1 ≤ Jx) (h2 : Jx ≤ 1) (Jperp : ℝ) :
    (model Jx Jperp).bondMatrix =
      ∑ k : Fin 3, ((spinHalf k ⊗ₖ 1) ⊗ₖ (spinHalf k ⊗ₖ 1) +
                    (1 ⊗ₖ spinHalf k) ⊗ₖ (1 ⊗ₖ spinHalf k)) +
      (Jx : ℂ) • ∑ k : Fin 3, ((spinHalf k ⊗ₖ 1) ⊗ₖ (1 ⊗ₖ spinHalf k) +
                                (1 ⊗ₖ spinHalf k) ⊗ₖ (spinHalf k ⊗ₖ 1)) := by
  have hCc0 (k : Fin 3) : (model Jx Jperp).Cc (0, k) =
      ((Real.sqrt ((1 + Jx) / 2) : ℝ) : ℂ) • (Pc k ⊗ₖ 1 + 1 ⊗ₖ Pc k) := by
    ext ⟨a, b⟩ ⟨c', d⟩
    by_cases hac : a = c' <;> by_cases hbd : b = d <;>
      simp [RPRing.Cc, model, Pc, kroneckerMap_apply, one_apply, hac, hbd]
    ring
  have hCc1 (k : Fin 3) : (model Jx Jperp).Cc (1, k) =
      ((Real.sqrt ((1 - Jx) / 2) : ℝ) : ℂ) • (Pc k ⊗ₖ 1 - 1 ⊗ₖ Pc k) := by
    ext ⟨a, b⟩ ⟨c', d⟩
    by_cases hac : a = c' <;> by_cases hbd : b = d <;>
      simp [RPRing.Cc, model, Pc, kroneckerMap_apply, one_apply, hac, hbd]
  have hDc0 (k : Fin 3) : (model Jx Jperp).Dc (0, k) =
      (s k * ((Real.sqrt ((1 + Jx) / 2) : ℝ) : ℂ)) • (Pc k ⊗ₖ 1 + 1 ⊗ₖ Pc k) := by
    rw [RPRing.Dc, hCc0, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Rc_conj_P1, Rc_conj_P2, ← smul_add, smul_smul, mul_comm]
  have hDc1 (k : Fin 3) : (model Jx Jperp).Dc (1, k) =
      (s k * ((Real.sqrt ((1 - Jx) / 2) : ℝ) : ℂ)) • (Pc k ⊗ₖ 1 - 1 ⊗ₖ Pc k) := by
    rw [RPRing.Dc, hCc1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Rc_conj_P1, Rc_conj_P2, ← smul_sub, smul_smul, mul_comm]
  have hsqp : ((Real.sqrt ((1 + Jx) / 2) : ℝ) : ℂ) * ((Real.sqrt ((1 + Jx) / 2) : ℝ) : ℂ) =
      (((1 + Jx) / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  have hsqm : ((Real.sqrt ((1 - Jx) / 2) : ℝ) : ℂ) * ((Real.sqrt ((1 - Jx) / 2) : ℝ) : ℂ) =
      (((1 - Jx) / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  rw [RPRing.bondMatrix, Fintype.sum_prod_type, Fin.sum_univ_two, neg_add, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set A1 := Pc k ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  set A2 := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Pc k
  set S1 := spinHalf k ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  set S2 := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinHalf k
  have hA1 : A1 = c k • S1 := by simp [A1, S1, Pc_eq, smul_kronecker]
  have hA2 : A2 = c k • S2 := by simp [A2, S2, Pc_eq, kronecker_smul]
  have hterm0 : -((model Jx Jperp).Cc (0, k) ⊗ₖ (model Jx Jperp).Dc (0, k)) =
      (((1 + Jx) / 2 : ℝ) : ℂ) • ((S1 ⊗ₖ S1 + S2 ⊗ₖ S2) + (S1 ⊗ₖ S2 + S2 ⊗ₖ S1)) := by
    rw [hCc0, hDc0, smul_kronecker, kronecker_smul, smul_smul, ← neg_smul]
    have hcoeff : -(((Real.sqrt ((1 + Jx) / 2) : ℝ) : ℂ) *
        (s k * ((Real.sqrt ((1 + Jx) / 2) : ℝ) : ℂ))) * (c k ^ 2) =
        (((1 + Jx) / 2 : ℝ) : ℂ) := by
      have hsc := neg_s_mul_c_sq k
      calc -(((Real.sqrt ((1 + Jx) / 2) : ℝ) : ℂ) *
              (s k * ((Real.sqrt ((1 + Jx) / 2) : ℝ) : ℂ))) * c k ^ 2
          = (((Real.sqrt ((1 + Jx) / 2) : ℝ) : ℂ) *
              ((Real.sqrt ((1 + Jx) / 2) : ℝ) : ℂ)) * (-(s k * c k ^ 2)) := by ring
        _ = (((1 + Jx) / 2 : ℝ) : ℂ) := by rw [hsqp, hsc, mul_one]
    have hexp : (A1 + A2) ⊗ₖ (A1 + A2) =
        (c k ^ 2) • ((S1 ⊗ₖ S1 + S2 ⊗ₖ S2) + (S1 ⊗ₖ S2 + S2 ⊗ₖ S1)) := by
      rw [hA1, hA2, ← smul_add, smul_kronecker, kronecker_smul, smul_smul, ← sq,
        add_kronecker, kronecker_add, kronecker_add]
      congr 1; abel
    rw [show -(((Real.sqrt ((1 + Jx) / 2) : ℝ) : ℂ) *
        (s k * ((Real.sqrt ((1 + Jx) / 2) : ℝ) : ℂ))) • ((A1 + A2) ⊗ₖ (A1 + A2)) =
      (-(((Real.sqrt ((1 + Jx) / 2) : ℝ) : ℂ) *
        (s k * ((Real.sqrt ((1 + Jx) / 2) : ℝ) : ℂ))) * c k ^ 2) •
        ((S1 ⊗ₖ S1 + S2 ⊗ₖ S2) + (S1 ⊗ₖ S2 + S2 ⊗ₖ S1)) by rw [hexp, smul_smul], hcoeff]
  have hterm1 : -((model Jx Jperp).Cc (1, k) ⊗ₖ (model Jx Jperp).Dc (1, k)) =
      (((1 - Jx) / 2 : ℝ) : ℂ) • ((S1 ⊗ₖ S1 + S2 ⊗ₖ S2) - (S1 ⊗ₖ S2 + S2 ⊗ₖ S1)) := by
    rw [hCc1, hDc1, smul_kronecker, kronecker_smul, smul_smul, ← neg_smul]
    have hcoeff : -(((Real.sqrt ((1 - Jx) / 2) : ℝ) : ℂ) *
        (s k * ((Real.sqrt ((1 - Jx) / 2) : ℝ) : ℂ))) * (c k ^ 2) =
        (((1 - Jx) / 2 : ℝ) : ℂ) := by
      have hsc := neg_s_mul_c_sq k
      calc -(((Real.sqrt ((1 - Jx) / 2) : ℝ) : ℂ) *
              (s k * ((Real.sqrt ((1 - Jx) / 2) : ℝ) : ℂ))) * c k ^ 2
          = (((Real.sqrt ((1 - Jx) / 2) : ℝ) : ℂ) *
              ((Real.sqrt ((1 - Jx) / 2) : ℝ) : ℂ)) * (-(s k * c k ^ 2)) := by ring
        _ = (((1 - Jx) / 2 : ℝ) : ℂ) := by rw [hsqm, hsc, mul_one]
    have hexp : (A1 - A2) ⊗ₖ (A1 - A2) =
        (c k ^ 2) • ((S1 ⊗ₖ S1 + S2 ⊗ₖ S2) - (S1 ⊗ₖ S2 + S2 ⊗ₖ S1)) := by
      rw [hA1, hA2, ← smul_sub, smul_kronecker, kronecker_smul, smul_smul, ← sq,
        sub_kron, kron_sub, kron_sub]
      congr 1; abel
    rw [show -(((Real.sqrt ((1 - Jx) / 2) : ℝ) : ℂ) *
        (s k * ((Real.sqrt ((1 - Jx) / 2) : ℝ) : ℂ))) • ((A1 - A2) ⊗ₖ (A1 - A2)) =
      (-(((Real.sqrt ((1 - Jx) / 2) : ℝ) : ℂ) *
        (s k * ((Real.sqrt ((1 - Jx) / 2) : ℝ) : ℂ))) * c k ^ 2) •
        ((S1 ⊗ₖ S1 + S2 ⊗ₖ S2) - (S1 ⊗ₖ S2 + S2 ⊗ₖ S1)) by rw [hexp, smul_smul], hcoeff]
  rw [hterm0, hterm1, smul_add, smul_sub]
  have h1c : (((1 + Jx) / 2 : ℝ) : ℂ) + (((1 - Jx) / 2 : ℝ) : ℂ) = 1 := by
    push_cast; ring
  have h2c : (((1 + Jx) / 2 : ℝ) : ℂ) - (((1 - Jx) / 2 : ℝ) : ℂ) = (Jx : ℂ) := by
    push_cast; ring
  set X := S1 ⊗ₖ S1 + S2 ⊗ₖ S2
  set Y := S1 ⊗ₖ S2 + S2 ⊗ₖ S1
  calc (((1 + Jx) / 2 : ℝ) : ℂ) • X + (((1 + Jx) / 2 : ℝ) : ℂ) • Y +
        ((((1 - Jx) / 2 : ℝ) : ℂ) • X - (((1 - Jx) / 2 : ℝ) : ℂ) • Y)
      = ((((1 + Jx) / 2 : ℝ) : ℂ) + (((1 - Jx) / 2 : ℝ) : ℂ)) • X +
        ((((1 + Jx) / 2 : ℝ) : ℂ) - (((1 - Jx) / 2 : ℝ) : ℂ)) • Y := by
        rw [add_smul, sub_smul]; abel
    _ = X + (Jx : ℂ) • Y := by rw [h1c, h2c, one_smul]

end Leaderboard.Models.FrustratedLadder
