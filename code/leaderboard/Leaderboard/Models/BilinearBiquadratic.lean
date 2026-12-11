/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import CertifiedGaps.Heisenberg.EnergyBound
import CertifiedGaps.Ring.Gap

/-!
# The spin-1 bilinear–biquadratic chain

`H_L = ∑ⱼ (cos θ Sⱼ · Sⱼ₊₁ + sin θ (Sⱼ · Sⱼ₊₁)²)` on a periodic ring of `L` sites, in the Cartesian
basis of `SpinOne.S`. Let `G_α = i S^α` be the real antisymmetric generators and
`Q_{αβ} = -(G_α G_β + G_β G_α)/2` the real symmetric quadrupoles. Then
`(S · S)² = -½ S · S + ∑_{αβ} Q_{αβ} ⊗ Q_{αβ}` (`sum_quadrupole_kronecker`), so

`-h = (cos θ - ½ sin θ) ∑_α G_α ⊗ G_α - sin θ ∑_{αβ} Q_{αβ} ⊗ Q_{αβ}`.

The square roots of the two weights give the real bond factors of the reflection-positive ring
`model θ`. For `sin θ ≤ 0 ≤ cos θ` its bond is the physical one (`bondMatrix_eq`).
-/

open Matrix Real
open scoped Kronecker

namespace Leaderboard.Models.BilinearBiquadratic

open CertifiedGaps SpinOne SpinOneHeisenberg

/-- The integer matrix `2 Q_{αβ}`: `2 δ_{αβ} δ_{jk} - δ_{αj} δ_{βk} - δ_{αk} δ_{βj}`. -/
def quadrupoleInt (p : Fin 3 × Fin 3) : Matrix (Fin 3) (Fin 3) ℤ :=
  of fun j k ↦ (if p.1 = p.2 ∧ j = k then 2 else 0) - (if p.1 = j ∧ p.2 = k then 1 else 0) -
    (if p.1 = k ∧ p.2 = j then 1 else 0)

/-- `2 Q_{αβ} = -(G_α G_β + G_β G_α)`. -/
theorem quadrupoleInt_eq (p q : Fin 3 × Fin 3) : quadrupoleInt p q.1 q.2 =
    -(∑ l, (leviCivita p.1 q.1 l * leviCivita p.2 l q.2 +
      leviCivita p.2 q.1 l * leviCivita p.1 l q.2)) := by
  revert p q; decide +kernel

/-- `4 (S · S)² = -2 S · S + ∑ (2 Q) ⊗ (2 Q)`, entry by entry in integers. -/
theorem sum_quadrupoleInt (p p' : Fin 3 × Fin 3) :
    ∑ q, quadrupoleInt q p.1 p'.1 * quadrupoleInt q p.2 p'.2 =
      4 * ∑ r, exchangeInt p r * exchangeInt r p' + 2 * exchangeInt p p' := by
  revert p p'; decide +kernel

/-- The real quadrupole `Q_{αβ} = -(G_α G_β + G_β G_α)/2`. -/
noncomputable def quadrupole (p : Fin 3 × Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  of fun j k ↦ (quadrupoleInt p j k : ℝ) / 2

/-- The quadrupoles are symmetric. -/
theorem quadrupole_transpose (p : Fin 3 × Fin 3) : (quadrupole p)ᵀ = quadrupole p := by
  have h : ∀ p q : Fin 3 × Fin 3, quadrupoleInt p q.2 q.1 = quadrupoleInt p q.1 q.2 := by
    decide +kernel
  ext j k
  simp [quadrupole, h p (j, k)]

/-- `∑ Q ⊗ Q = (S · S)² + ½ S · S`. -/
theorem sum_quadrupole_kronecker :
    ∑ p, (quadrupole p).map ((↑) : ℝ → ℂ) ⊗ₖ (quadrupole p).map ((↑) : ℝ → ℂ) =
      exchange * exchange + (1 / 2 : ℂ) • exchange := by
  ext p p'
  have h := congrArg (Int.cast : ℤ → ℂ) (sum_quadrupoleInt p p')
  push_cast at h
  have e : ∀ q, (((quadrupole q).map ((↑) : ℝ → ℂ)) ⊗ₖ ((quadrupole q).map ((↑) : ℝ → ℂ))) p p' =
      (1 / 4 : ℂ) * ((quadrupoleInt q p.1 p'.1 : ℂ) * (quadrupoleInt q p.2 p'.2 : ℂ)) := by
    intro q
    simp only [kroneckerMap_apply, map_apply, quadrupole, of_apply]
    push_cast
    ring
  rw [Matrix.sum_apply, Finset.sum_congr rfl fun q _ ↦ e q, ← Finset.mul_sum, h,
    exchange_eq_map, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  simp only [map_apply]
  ring

/-- The bilinear–biquadratic chain at the angle `θ` as a reflection-positive ring. -/
noncomputable def model (θ : ℝ) : RPRing (Fin 3) (Fin 3 ⊕ Fin 3 × Fin 3) where
  C := Sum.elim (fun α ↦ √(cos θ - sin θ / 2) • G α) fun p ↦ √(-sin θ) • quadrupole p
  o := 0
  C_symm := by
    rintro (α | p)
    · right; simp [transpose_smul, G_transpose]
    · left; simp [transpose_smul, quadrupole_transpose]
  o_symm := transpose_zero

/-- For `sin θ ≤ 0 ≤ cos θ` the bond of `model θ` is `cos θ S · S + sin θ (S · S)²`. -/
theorem bondMatrix_eq {θ : ℝ} (hs : sin θ ≤ 0) (hc : 0 ≤ cos θ) :
    (model θ).bondMatrix =
      (cos θ : ℂ) • exchange + (sin θ : ℂ) • (exchange * exchange) := by
  have key : ∀ {w : ℝ} (A : Matrix (Fin 3) (Fin 3) ℝ), 0 ≤ w →
      (√w • A).map ((↑) : ℝ → ℂ) ⊗ₖ (√w • A).map ((↑) : ℝ → ℂ) =
        (w : ℂ) • (A.map ((↑) : ℝ → ℂ) ⊗ₖ A.map ((↑) : ℝ → ℂ)) := by
    intro w A hw
    ext p p'
    have hw' : ((√w : ℝ) : ℂ) * (√w : ℝ) = (w : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hw]
    simp only [kroneckerMap_apply, map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    rw [← hw']
    ring
  have hG : ∀ α, (model θ).Cc (Sum.inl α) ⊗ₖ (model θ).Dc (Sum.inl α) =
      ((cos θ - sin θ / 2 : ℝ) : ℂ) • -(S α ⊗ₖ S α) := fun α ↦ by
    rw [RPRing.Dc_eq_of_refl _ rfl, ← map_G_kronecker]
    exact key (G α) (by linarith)
  have hQ : ∀ p, (model θ).Cc (Sum.inr p) ⊗ₖ (model θ).Dc (Sum.inr p) =
      ((-sin θ : ℝ) : ℂ) •
        ((quadrupole p).map ((↑) : ℝ → ℂ) ⊗ₖ (quadrupole p).map ((↑) : ℝ → ℂ)) := fun p ↦ by
    rw [RPRing.Dc_eq_of_refl _ rfl]
    exact key (quadrupole p) (by linarith)
  rw [RPRing.bondMatrix, Fintype.sum_sum_type, Finset.sum_congr rfl fun α _ ↦ hG α,
    Finset.sum_congr rfl fun p _ ↦ hQ p, ← Finset.smul_sum, ← Finset.smul_sum,
    sum_quadrupole_kronecker, Finset.sum_neg_distrib, ← exchange]
  ext p p'
  simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- The bond of the certified point `θ = -1/10`. -/
theorem bondMatrix_neg_one_div_ten :
    (model (-1 / 10)).bondMatrix = (cos (-1 / 10) : ℂ) • exchange +
      (sin (-1 / 10) : ℂ) • (exchange * exchange) := by
  have h := bondMatrix_eq (θ := -1 / 10)
    (sin_nonpos_of_nonpos_of_neg_pi_le (by norm_num) (by linarith [two_le_pi]))
    (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [two_le_pi])
      (by linarith [two_le_pi]))
  simpa using h

/-- The bilinear–biquadratic chain has no on-site term. -/
theorem oc_eq (θ : ℝ) : (model θ).oc = 0 := by ext; simp [RPRing.oc, model]

end Leaderboard.Models.BilinearBiquadratic
