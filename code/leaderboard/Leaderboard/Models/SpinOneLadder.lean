/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import CertifiedGaps.Ring.Gap
import CertifiedGaps.Local.SpinOne

/-!
# The two-leg spin-1 Heisenberg ladder

`H_L = ∑ⱼ (S_{1,j}·S_{1,j+1} + S_{2,j}·S_{2,j+1}) + J⊥ ∑ⱼ S_{1,j}·S_{2,j}` on a periodic
ring of `L` two-spin rungs (`Fin 3 × Fin 3`), in the Cartesian spin-1 basis
`(S^α)_{s s'} = -i ε_{α s s'}` of `SpinOne.S`.

Because `G_α = i S^α` is real antisymmetric and `-S·S = ∑_α G_α ⊗ G_α`, the ladder is a
reflection-positive ring (`model Jperp`) with trivial cell reflection (`refl = 1`), bond
factors `G_α ⊗ 1` and `1 ⊗ G_α` (`bondMatrix_eq`), and real symmetric rung term
`o = -J⊥ ∑_α G_α ⊗ G_α = J⊥ S₁·S₂` (`oc_eq`).
-/

open Matrix Real
open scoped Kronecker

namespace Leaderboard.Models.SpinOneLadder

open CertifiedGaps CertifiedGaps.SpinOne

private theorem neg_kron {α β γ δ R : Type*} [Ring R]
    (A : Matrix α β R) (B : Matrix γ δ R) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨a, c⟩ ⟨b, d⟩; simp [kroneckerMap_apply]

private theorem kron_neg {α β γ δ R : Type*} [Ring R]
    (A : Matrix α β R) (B : Matrix γ δ R) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨a, c⟩ ⟨b, d⟩; simp [kroneckerMap_apply]

/-- Real symmetric rung exchange `S₁·S₂ = -∑_α G_α ⊗ G_α` in the Cartesian spin-1 basis. -/
def rungExchange : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  -∑ α : Fin 3, G α ⊗ₖ G α

theorem rungExchange_transpose : rungExchangeᵀ = rungExchange := by
  rw [rungExchange, transpose_neg, transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← kroneckerMap_transpose, G_transpose, neg_kron, kron_neg, neg_neg]

/-- The two-leg spin-1 Heisenberg ladder at rung coupling `Jperp` as a reflection-positive ring
of rungs in the Cartesian spin-1 basis (trivial internal reflection `refl = 1`). -/
def model (Jperp : ℝ) : RPRing (Fin 3 × Fin 3) (Fin 2 × Fin 3) where
  C := fun α ↦ if α.1 = 0 then G α.2 ⊗ₖ 1 else 1 ⊗ₖ G α.2
  o := Jperp • rungExchange
  C_symm α := by
    right
    split_ifs <;>
      simp [← kroneckerMap_transpose, G_transpose, neg_kron, kron_neg]
  o_symm := by rw [transpose_smul, rungExchange_transpose]

/-- The on-site term of `model Jperp` is the physical rung exchange `J⊥ S₁·S₂`. -/
theorem oc_eq (Jperp : ℝ) :
    (model Jperp).oc = (Jperp : ℂ) • SpinOne.exchange := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [RPRing.oc, model, rungExchange, SpinOne.exchange, SpinOne.S, G,
    Matrix.map_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.sum_apply,
    kroneckerMap_apply, of_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  push_cast
  linear_combination -(SpinOne.leviCivita α a c : ℂ) *
    SpinOne.leviCivita α b e * Complex.I_sq

/-- The bond matrix of `model Jperp` is the leg exchange `S₁·S₁' + S₂·S₂'`. -/
theorem bondMatrix_eq (Jperp : ℝ) :
    (model Jperp).bondMatrix =
      ∑ α : Fin 3, ((S α ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) ⊗ₖ
                      (S α ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) +
                    ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ S α) ⊗ₖ
                      ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ S α)) := by
  rw [RPRing.bondMatrix]
  simp_rw [(model Jperp).Dc_eq_of_refl rfl]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, neg_add, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  ext ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩
  simp only [RPRing.Cc, model, G, S, Matrix.add_apply, Matrix.neg_apply,
    kroneckerMap_apply, Matrix.map_apply, of_apply, one_apply, Fin.isValue, ite_true,
    one_ne_zero, ite_false]
  have hI (x y : ℂ) : Complex.I * x * (Complex.I * y) = -(x * y) := by
    linear_combination x * y * Complex.I_sq
  split_ifs <;> simp [hI]

end Leaderboard.Models.SpinOneLadder
