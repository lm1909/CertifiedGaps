/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import Leaderboard.Unconditional.CollatzWielandt
import Leaderboard.Unconditional.StaggeredHeisenbergData
import CertifiedGaps.Models.StaggeredHeisenberg

/-!
# Unconditional seeds for the spin-½ Heisenberg chain in a staggered field

This file proves, entirely inside the Lean 4 kernel (`decide +kernel`, no `sorry`, no
`native_decide`, standard axioms only), the `n₀ = 4` spatial and thermal purity seed bounds for
`CertifiedGaps.StaggeredHeisenberg.model h` at the two flagship Table I fields:

* `h = 1`, `β₀ = 4`: `P_s(4, 4) ≥ 1 - 9148698·10⁻⁸` and `P_τ(8, 4) ≥ 1 - 2962645·10⁻⁸`;
* `h = 3/4`, `β₀ = 19/4`: `P_s(4, 19/4) ≥ 1 - 17539962·10⁻⁸` and
  `P_τ(8, 19/4) ≥ 1 - 5112751·10⁻⁸`.

In the sublattice-rotated frame, `8 H_L` at `h = m / 4` is an exact integer real symmetric
stoquastic matrix. For each ring `L ∈ {4, 8}`, one packed integer ground trial vector encloses the
ground energy `E₀(L)` within `rad = 10⁻⁷`, and one packed positive integer Collatz–Wielandt vector
`w` on `{1, …, 2^L - 1}` certifies a pointwise Loewner upper bound on `Tr exp(-β H_L)` via
`Leaderboard.Unconditional.trace_le_of_ground_and_stoquastic`.
-/

open Matrix CertifiedGaps CertifiedGaps.Spectral Real
open Leaderboard.Unconditional.StaggeredHeisenbergData

namespace Leaderboard.Unconditional.StaggeredHeisenberg

/-! ### Exact constants and packed integer checker -/

/-- Ground-state vector scale `S = 2^40`. -/
def scale : ℤ := 2 ^ 40

/-- Bias `2^42` for 44-bit packed signed ground-vector entries. -/
def biasU : ℤ := 2 ^ 42

/-- Certified eigenvalue enclosure radius `10⁻⁷`. -/
noncomputable def rad : ℝ := 1 / 10 ^ 7

/-- Denominator of the rational energy enclosures `a_low = aNum / 10^8`, `b_hi = bNum / 10^8`. -/
def aDen : ℤ := 10 ^ 8

/-- Denominator `10^10` of `pow16Packed` and `TNum`. -/
def powDen : ℕ := 10 ^ 10

/-- Rational upper bound `q16Num / q16Den` on `exp (-1 / 16)`. -/
def q16Num : ℕ := 93941307

/-- Denominator `10^8` of the rational upper bound on `exp (-1 / 16)`. -/
def q16Den : ℕ := 10 ^ 8

/-- Unpack entry `s` of a 44-bit signed vector `u` (bias `2^42`). -/
def entryU (u s : ℕ) : ℤ := Int.ofNat ((u >>> (44 * s)) % 2 ^ 44) - biasU

/-- Unpack entry `i` of a 24-bit unsigned Collatz–Wielandt weight vector `w`. -/
def entryW (w i : ℕ) : ℕ := (w >>> (24 * i)) % 2 ^ 24

/-- Unpack entry `i` of an 8-bit unsigned bucket vector `k`. -/
def entryK (k i : ℕ) : ℕ := (k >>> (8 * i)) % 2 ^ 8

/-- Unpack entry `j` of the 40-bit unsigned power table `pow16Packed`. -/
def entryPow (j : ℕ) : ℕ := (pow16Packed >>> (40 * j)) % 2 ^ 40

/-- Extract bit `j` of a basis index `s`. -/
def bit (s j : ℕ) : ℕ := (s >>> j) % 2

/-- Spin `±1` of bit `j` in basis index `s`. -/
def zInt (s j : ℕ) : ℤ := if bit s j = 0 then 1 else -1

/-- Diagonal entry of `8 H_L` at `h = m / 4` on basis index `s`. -/
def diag8Nat (m : ℤ) (L s : ℕ) : ℤ :=
  (List.range L).foldl
    (fun acc j ↦ acc + (-2 * zInt s j * zInt s ((j + 1) % L) - m * zInt s j)) 0

/-- Action `(8 H_L u)[s]` on a packed signed vector `u`. -/
def applyH8 (m : ℤ) (L u s : ℕ) : ℤ :=
  diag8Nat m L s * entryU u s -
    4 * (List.range L).foldl (fun acc j ↦
      let jn := (j + 1) % L
      acc + if bit s j = bit s jn then
        entryU u ((s ^^^ (1 <<< j)) ^^^ (1 <<< jn))
      else 0) 0

/-- Restricted action `(8 H_L|_{Bᶜ} w)[s]` for `s ≥ 1`, where `w` is stored at `s - 1`. -/
def applyH8Sub (m : ℤ) (L w s : ℕ) : ℤ :=
  diag8Nat m L s * (entryW w (s - 1) : ℤ) -
    4 * (List.range L).foldl (fun acc j ↦
      let jn := (j + 1) % L
      acc + if bit s j = bit s jn then
        let s2 := (s ^^^ (1 <<< j)) ^^^ (1 <<< jn)
        if s2 = 0 then 0 else (entryW w (s2 - 1) : ℤ)
      else 0) 0

/-- Squared Euclidean norm `∑_{s < 2^L} u[s]^2`. -/
def dotU (L u : ℕ) : ℤ :=
  (List.range (2 ^ L)).foldl (fun acc s ↦ acc + entryU u s * entryU u s) 0

/-- Scaled squared residual `∑_{s < 2^L} (S · (8 H u)[s] - lam · u[s])^2`. -/
def resSqU (m : ℤ) (L u : ℕ) (lam : ℤ) : ℕ :=
  (List.range (2 ^ L)).foldl
    (fun acc s ↦ acc + (scale * applyH8 m L u s - lam * entryU u s).natAbs ^ 2) 0

/-- Kernel check for `pow16Packed`: `(q16Num / q16Den)^k ≤ entryPow k / 10^10`. -/
def checkPow16Aux : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel + 1, k, num, den =>
    decide (num * powDen ≤ entryPow k * den) &&
      checkPow16Aux fuel (k + 1) (num * q16Num) (den * q16Den)

/-- Kernel check for a packed Collatz–Wielandt weight/bucket witness on `{1, …, 2^L - 1}`. -/
def cwCheck (m : ℤ) (L bNum bDen : ℕ) (aNum : ℤ) (w k TNum : ℕ) : Bool :=
  (List.range (2 ^ L - 1)).all (fun i ↦
    let s := i + 1
    let ws := entryW w i
    let ks := entryK k i
    let hw := applyH8Sub m L w s
    decide (0 < ws) &&
    decide (16 ≤ ks) &&
    decide (ks ≤ 240) &&
    decide ((ks : ℤ) * (bDen : ℤ) * aDen * (ws : ℤ) ≤
      2 * (bNum : ℤ) * (aDen * hw - 8 * aNum * (ws : ℤ)))) &&
  decide ((List.range (2 ^ L - 1)).foldl
    (fun acc i ↦ acc + entryPow (entryK k i)) 0 ≤ TNum)

/-- Combined kernel check for one ring witness (ground residual + Collatz–Wielandt tail). -/
def ringCheck (m : ℤ) (L bNum bDen : ℕ) (lam aNum : ℤ) (u w k TNum : ℕ) : Bool :=
  decide ((dotU L u - scale ^ 2).natAbs * 10 ^ 10 ≤ (scale ^ 2).toNat) &&
  decide (resSqU m L u lam * 10 ^ 14 ≤ (scale ^ 4).toNat) &&
  cwCheck m L bNum bDen aNum w k TNum

/-! ### Real stoquastic matrix of `StaggeredHeisenberg.model (m / 4)` -/

section Hamiltonian

variable {L : ℕ}

/-- The eigenvalue `±1` of `2 S^z` on `Fin 2`. -/
def zR (a : Fin 2) : ℝ := if a = 0 then 1 else -1

/-- Flip spin `j`. -/
def flipAt (j : Fin L) (σ : Fin L → Fin 2) : Fin L → Fin 2 :=
  Function.update σ j (Fin.rev (σ j))

/-- Flip both spins of bond `(j, j + 1)`. -/
def flipPair (j : Fin L) (σ : Fin L → Fin 2) : Fin L → Fin 2 :=
  flipAt (finRotate L j) (flipAt j σ)

/-- Diagonal entry of `8 H_L` at `h = m / 4`. -/
noncomputable def diagE8 (m : ℤ) (σ : Fin L → Fin 2) : ℝ :=
  -(2 * ∑ j : Fin L, zR (σ j) * zR (σ (finRotate L j))) - (m : ℝ) * ∑ j : Fin L, zR (σ j)

/-- The real matrix of `StaggeredHeisenberg.model (m / 4)` on a ring of `L` sites. -/
noncomputable def HReal (m : ℤ) (L : ℕ) : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℝ :=
  Matrix.of fun σ τ ↦
    (if σ = τ then diagE8 m σ / 8 else 0) +
      ∑ j : Fin L, if σ j = σ (finRotate L j) ∧ τ = flipPair j σ then -(1 / 2 : ℝ) else 0

theorem flipPair_apply_self (hL : 2 ≤ L) (j : Fin L) (σ : Fin L → Fin 2) :
    flipPair j σ j = Fin.rev (σ j) := by
  have hne : j ≠ finRotate L j := ne_finRotate hL j
  dsimp only [flipPair, flipAt]
  rw [Function.update_of_ne hne, Function.update_self]

theorem flipPair_apply_next (hL : 2 ≤ L) (j : Fin L) (σ : Fin L → Fin 2) :
    flipPair j σ (finRotate L j) = Fin.rev (σ (finRotate L j)) := by
  have hne : finRotate L j ≠ j := (ne_finRotate hL j).symm
  dsimp only [flipPair, flipAt]
  rw [Function.update_self, Function.update_of_ne hne]

theorem flipPair_apply_other (j : Fin L) (σ : Fin L → Fin 2) {i : Fin L}
    (hi1 : i ≠ j) (hi2 : i ≠ finRotate L j) : flipPair j σ i = σ i := by
  dsimp only [flipPair, flipAt]
  rw [Function.update_of_ne hi2, Function.update_of_ne hi1]

theorem flipPair_involutive (hL : 2 ≤ L) (j : Fin L) (σ : Fin L → Fin 2) :
    flipPair j (flipPair j σ) = σ := by
  ext i
  by_cases hj : i = j
  · subst hj; rw [flipPair_apply_self hL, flipPair_apply_self hL, Fin.rev_rev]
  by_cases hk : i = finRotate L j
  · subst hk; rw [flipPair_apply_next hL, flipPair_apply_next hL, Fin.rev_rev]
  · rw [flipPair_apply_other j _ hj hk, flipPair_apply_other j _ hj hk]

theorem HReal_symm (m : ℤ) (hL : 2 ≤ L) (σ τ : Fin L → Fin 2) :
    HReal m L σ τ = HReal m L τ σ := by
  simp only [HReal, of_apply]
  congr 1
  · by_cases h : σ = τ
    · subst h; simp
    · simp [h, Ne.symm h]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : (σ j = σ (finRotate L j) ∧ τ = flipPair j σ) ↔
        (τ j = τ (finRotate L j) ∧ σ = flipPair j τ) := by
      constructor
      · rintro ⟨heq, rfl⟩
        refine ⟨?_, (flipPair_involutive hL j σ).symm⟩
        rw [flipPair_apply_self hL, flipPair_apply_next hL, heq]
      · rintro ⟨heq, rfl⟩
        refine ⟨?_, (flipPair_involutive hL j τ).symm⟩
        rw [flipPair_apply_self hL, flipPair_apply_next hL, heq]
    by_cases hp : σ j = σ (finRotate L j) ∧ τ = flipPair j σ
    · rw [ite_eq_left hp, ite_eq_left (hiff.1 hp)]
    · rw [ite_eq_right hp, ite_eq_right (fun h ↦ hp (hiff.2 h))]

theorem HReal_stoq (m : ℤ) (σ τ : Fin L → Fin 2) (hne : σ ≠ τ) : HReal m L σ τ ≤ 0 := by
  simp only [HReal, of_apply, ite_eq_right hne, zero_add]
  exact Finset.sum_nonpos fun j _ ↦ by split_ifs <;> norm_num

theorem staggered_bondMatrix_apply (h : ℝ) (a b c d : Fin 2) :
    (CertifiedGaps.StaggeredHeisenberg.model h).bondMatrix (a, b) (c, d) =
      ((if a = c ∧ b = d then -(zR a * zR b / 4) else 0 : ℝ) : ℂ) +
      ((if a = b ∧ c = Fin.rev a ∧ d = Fin.rev b then -(1 / 2 : ℝ) else 0 : ℝ) : ℂ) := by
  have hD : ∀ α, (CertifiedGaps.StaggeredHeisenberg.model h).Dc α =
      (CertifiedGaps.StaggeredHeisenberg.model h).Cc α :=
    RPRing.Dc_eq_of_refl _ rfl
  simp only [RPRing.bondMatrix, hD]
  simp only [Fin.sum_univ_three, Matrix.neg_apply, Matrix.add_apply, kroneckerMap_apply,
    RPRing.Cc, CertifiedGaps.StaggeredHeisenberg.model, SpinHalf.P, Matrix.map_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [zR, Fin.rev] <;> norm_num

theorem staggered_bond_apply (h : ℝ) (hL : 2 ≤ L) (j : Fin L) (σ τ : Fin L → Fin 2) :
    (CertifiedGaps.StaggeredHeisenberg.model h).bond L j σ τ =
      ((if σ = τ then -(zR (σ j) * zR (σ (finRotate L j)) / 4) else 0 : ℝ) : ℂ) +
      ((if σ j = σ (finRotate L j) ∧ τ = flipPair j σ then -(1 / 2 : ℝ) else 0 : ℝ) : ℂ) := by
  simp only [RPRing.bond, bondOp, of_apply]
  by_cases hag : ∀ i, i ≠ j → i ≠ finRotate L j → σ i = τ i
  · rw [ite_eq_left hag, staggered_bondMatrix_apply]
    congr 1
    · have hiff : (σ j = τ j ∧ σ (finRotate L j) = τ (finRotate L j)) ↔ σ = τ := by
        constructor
        · rintro ⟨h1, h2⟩
          funext i
          by_cases hj : i = j
          · subst hj; exact h1
          by_cases hk : i = finRotate L j
          · subst hk; exact h2
          · exact hag i hj hk
        · rintro rfl; exact ⟨rfl, rfl⟩
      by_cases hst : σ = τ
      · rw [ite_eq_left (hiff.2 hst), ite_eq_left hst]
      · rw [ite_eq_right (fun h' ↦ hst (hiff.1 h')), ite_eq_right hst]
    · have hiff : (σ j = σ (finRotate L j) ∧ τ j = Fin.rev (σ j) ∧
          τ (finRotate L j) = Fin.rev (σ (finRotate L j))) ↔
          (σ j = σ (finRotate L j) ∧ τ = flipPair j σ) := by
        constructor
        · rintro ⟨heq, h1, h2⟩
          refine ⟨heq, funext fun i ↦ ?_⟩
          by_cases hj : i = j
          · subst hj; rw [flipPair_apply_self hL]; exact h1
          by_cases hk : i = finRotate L j
          · subst hk; rw [flipPair_apply_next hL]; exact h2
          · rw [flipPair_apply_other j _ hj hk]; exact (hag i hj hk).symm
        · rintro ⟨heq, rfl⟩
          exact ⟨heq, flipPair_apply_self hL j σ, flipPair_apply_next hL j σ⟩
      by_cases hp : σ j = σ (finRotate L j) ∧ τ = flipPair j σ
      · rw [ite_eq_left (hiff.2 hp), ite_eq_left hp]
      · rw [ite_eq_right (fun h' ↦ hp (hiff.1 h')), ite_eq_right hp]
  · rw [ite_eq_right hag]
    have hne : σ ≠ τ := fun h ↦ hag fun i _ _ ↦ h ▸ rfl
    have hne2 : τ ≠ flipPair j σ := fun h ↦ hag fun i hi1 hi2 ↦ by
      rw [h, flipPair_apply_other j _ hi1 hi2]
    simp [hne, hne2]

theorem staggered_site_apply (h : ℝ) (j : Fin L) (σ τ : Fin L → Fin 2) :
    (CertifiedGaps.StaggeredHeisenberg.model h).site L j σ τ =
      ((if σ = τ then -(h / 2) * zR (σ j) else 0 : ℝ) : ℂ) := by
  simp only [RPRing.site, siteOp_apply]
  have hoc : ∀ a b : Fin 2, (CertifiedGaps.StaggeredHeisenberg.model h).oc a b =
      ((if a = b then -(h / 2) * zR a else 0 : ℝ) : ℂ) := fun a b ↦ by
    simp only [RPRing.oc, CertifiedGaps.StaggeredHeisenberg.model, SpinHalf.P,
      Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    fin_cases a <;> fin_cases b <;> simp [zR] <;> ring
  by_cases hst : σ = τ
  · subst hst; simp [hoc]
  · rw [ite_eq_right hst]
    split_ifs with hag
    · rw [hoc]
      have hne : σ j ≠ τ j := fun hj ↦
        hst (funext fun i ↦ if hi : i = j then hi ▸ hj else hag i hi)
      simp [hne]
    · simp

/-- `StaggeredHeisenberg.model (m / 4)` has Hamiltonian `(HReal m L).map Complex.ofReal`. -/
theorem hamiltonian_eq_HReal (m : ℤ) (hL : 2 ≤ L) :
    (CertifiedGaps.StaggeredHeisenberg.model ((m : ℝ) / 4)).hamiltonian L =
      (HReal m L).map Complex.ofReal := by
  ext σ τ
  simp only [RPRing.hamiltonian, Matrix.add_apply, Matrix.sum_apply, Matrix.map_apply,
    staggered_bond_apply _ hL, staggered_site_apply, HReal, of_apply]
  rw [Finset.sum_add_distrib]
  push_cast
  have hdiag :
      (∑ j : Fin L,
        ((if σ = τ then -(zR (σ j) * zR (σ (finRotate L j)) / 4) else 0 : ℝ) : ℂ)) +
      (∑ j : Fin L, ((if σ = τ then -((m : ℝ) / 4 / 2) * zR (σ j) else 0 : ℝ) : ℂ)) =
      ((if σ = τ then diagE8 m σ / 8 else 0 : ℝ) : ℂ) := by
    by_cases hst : σ = τ
    · subst hst
      simp only [ite_true, diagE8]
      rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_add]
      congr 1
      simp only [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum]
      ring
    · simp [hst]
  rw [add_right_comm, hdiag]

/-- Explicit action of `(HReal m L).map Complex.ofReal` on a complex vector. -/
theorem hamiltonian_mulVec_apply (m : ℤ) (hL : 2 ≤ L) (x : (Fin L → Fin 2) → ℂ)
    (σ : Fin L → Fin 2) :
    ((CertifiedGaps.StaggeredHeisenberg.model ((m : ℝ) / 4)).hamiltonian L *ᵥ x) σ =
      ((diagE8 m σ / 8 : ℝ) : ℂ) * x σ -
        ((1 / 2 : ℝ) : ℂ) *
          ∑ j : Fin L, if σ j = σ (finRotate L j) then x (flipPair j σ) else 0 := by
  rw [hamiltonian_eq_HReal m hL]
  simp only [mulVec, dotProduct, Matrix.map_apply, HReal, of_apply, Complex.ofReal_add,
    Complex.ofReal_sum, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  have h1 : ∑ τ : Fin L → Fin 2,
      ((if σ = τ then diagE8 m σ / 8 else 0 : ℝ) : ℂ) * x τ =
      ((diagE8 m σ / 8 : ℝ) : ℂ) * x σ := by
    simp only [apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h2 : ∑ τ : Fin L → Fin 2, ∑ j : Fin L,
      ((if σ j = σ (finRotate L j) ∧ τ = flipPair j σ then -(1 / 2 : ℝ) else 0 : ℝ) : ℂ) * x τ =
      -((1 / 2 : ℝ) : ℂ) *
        ∑ j : Fin L, if σ j = σ (finRotate L j) then x (flipPair j σ) else 0 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases heq : σ j = σ (finRotate L j)
    · simp only [heq, true_and, ite_true, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
      push_cast; ring
    · simp only [heq, false_and, ite_false, Complex.ofReal_zero, zero_mul,
        Finset.sum_const_zero, mul_zero]
  rw [h1, h2]
  ring

end Hamiltonian

/-! ### Bitstring encoding and bridge to the packed integer checker -/

section Bridge

variable {L : ℕ}

theorem foldl_add_eq_sum {β : Type*} [AddCommMonoid β] (f : ℕ → β) (b : β) (N : ℕ) :
    (List.range N).foldl (fun a s ↦ a + f s) b = b + ∑ s ∈ Finset.range N, f s := by
  induction N generalizing b with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]
    simp [add_assoc]

/-- The basis index `∑ⱼ σⱼ 2ʲ ∈ {0, …, 2^L - 1}`. -/
def encode (σ : Fin L → Fin 2) : ℕ := (finFunctionFinEquiv σ : ℕ)

/-- The all-zeros configuration `σ = 0` (encoded as `0`). -/
def allZero : Fin L → Fin 2 := fun _ ↦ 0

theorem encode_lt (σ : Fin L → Fin 2) : encode σ < 2 ^ L := (finFunctionFinEquiv σ).2

theorem encode_div_mod (σ : Fin L → Fin 2) (j : Fin L) : encode σ / 2 ^ (j : ℕ) % 2 = σ j := by
  have h := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv σ) j
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

theorem testBit_encode (σ : Fin L → Fin 2) (i : ℕ) :
    (encode σ).testBit i = decide (∃ h : i < L, σ ⟨i, h⟩ = 1) := by
  by_cases hi : i < L
  · rw [Nat.testBit_eq_decide_div_mod_eq, encode_div_mod σ ⟨i, hi⟩]
    simp only [hi, exists_true_left]
    congr 1
    exact propext ⟨fun h ↦ Fin.ext h, fun h ↦ by rw [h]; rfl⟩
  · rw [Nat.testBit_lt_two_pow ((encode_lt σ).trans_le (Nat.pow_le_pow_right (by norm_num)
      (by omega)))]
    simp [hi]

theorem encode_injective : Function.Injective (encode (L := L)) :=
  fun _ _ h ↦ finFunctionFinEquiv.injective (Fin.ext h)

theorem encode_allZero : encode (allZero (L := L)) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_encode, Nat.zero_testBit]
  simp [allZero]

theorem encode_eq_zero_iff (σ : Fin L → Fin 2) : encode σ = 0 ↔ σ = allZero :=
  ⟨fun h ↦ encode_injective (h.trans encode_allZero.symm), fun h ↦ h ▸ encode_allZero⟩

theorem encode_flipAt (j : Fin L) (σ : Fin L → Fin 2) :
    encode (flipAt j σ) = encode σ ^^^ (1 <<< (j : ℕ)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow, testBit_encode, testBit_encode]
  by_cases hi : i < L
  · by_cases hij : (j : ℕ) = i
    · have hj : (⟨i, hi⟩ : Fin L) = j := Fin.ext hij.symm
      simp only [hi, exists_true_left, hij, decide_true, hj, flipAt, Function.update_self]
      generalize σ j = a
      fin_cases a <;> rfl
    · have hj : (⟨i, hi⟩ : Fin L) ≠ j := fun h ↦ hij (by rw [← h])
      simp [hi, hij, flipAt, Function.update_of_ne hj]
  · have : (j : ℕ) ≠ i := by omega
    simp [hi, this]

theorem encode_flipPair (j : Fin L) (σ : Fin L → Fin 2) :
    encode (flipPair j σ) =
      (encode σ ^^^ (1 <<< (j : ℕ))) ^^^ (1 <<< (((j : ℕ) + 1) % L)) := by
  rw [flipPair, encode_flipAt, encode_flipAt, val_finRotate_eq_mod]

theorem sum_encode {β : Type*} [AddCommMonoid β] (F : ℕ → β) :
    ∑ σ : Fin L → Fin 2, F (encode σ) = ∑ s ∈ Finset.range (2 ^ L), F s := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Equiv.sum_comp finFunctionFinEquiv (fun s : Fin (2 ^ L) ↦ F s)

theorem sum_encode_erase {β : Type*} [AddCommGroup β] (F : ℕ → β) :
    ∑ σ ∈ Finset.univ.erase (allZero (L := L)), F (encode σ - 1) =
      ∑ i ∈ Finset.range (2 ^ L - 1), F i := by
  let G : ℕ → β := fun s ↦ if s = 0 then 0 else F (s - 1)
  have h1 : ∑ σ : Fin L → Fin 2, G (encode σ) =
      ∑ σ ∈ Finset.univ.erase (allZero (L := L)), F (encode σ - 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (allZero (L := L)))]
    simp only [encode_allZero, G, ite_true, zero_add]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hne : encode σ ≠ 0 := fun h ↦ (Finset.mem_erase.1 hσ).1 ((encode_eq_zero_iff σ).1 h)
    simp [hne]
  have hpow : 2 ^ L = (2 ^ L - 1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
  have h2 : ∑ s ∈ Finset.range (2 ^ L), G s = ∑ i ∈ Finset.range (2 ^ L - 1), F i := by
    rw [hpow, Finset.sum_range_succ']
    simp [G]
  rw [← h1, sum_encode, h2]

theorem bit_encode (σ : Fin L → Fin 2) (j : Fin L) : bit (encode σ) j = (σ j : ℕ) := by
  rw [bit, Nat.shiftRight_eq_div_pow, encode_div_mod]

theorem bit_encode_eq_iff (σ : Fin L → Fin 2) (j : Fin L) :
    bit (encode σ) j = bit (encode σ) (((j : ℕ) + 1) % L) ↔ σ j = σ (finRotate L j) := by
  rw [← val_finRotate_eq_mod, bit_encode, bit_encode, Fin.ext_iff]

theorem zInt_encode (σ : Fin L → Fin 2) (j : Fin L) : (zInt (encode σ) j : ℝ) = zR (σ j) := by
  rw [zInt, bit_encode]
  generalize σ j = a
  fin_cases a <;> norm_num [zR]

theorem diag8Nat_encode (m : ℤ) (σ : Fin L → Fin 2) :
    (diag8Nat m L (encode σ) : ℝ) = diagE8 m σ := by
  rw [diag8Nat, foldl_add_eq_sum, zero_add,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ -2 * zInt (encode σ) j * zInt (encode σ) ((j + 1) % L) -
      m * zInt (encode σ) j)]
  push_cast
  simp only [diagE8]
  have hrot (j : Fin L) : (zInt (encode σ) (((j : ℕ) + 1) % L) : ℝ) = zR (σ (finRotate L j)) := by
    rw [← val_finRotate_eq_mod, zInt_encode]
  simp only [zInt_encode, hrot, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  ring

/-- The packed integer vector `u` interpreted as a complex vector on configurations. -/
def vecC (u : ℕ) (σ : Fin L → Fin 2) : ℂ := ((entryU u (encode σ) : ℤ) : ℂ)

/-- The packed positive integer vector `w` interpreted as a real vector on configurations. -/
def vecW (w : ℕ) (σ : Fin L → Fin 2) : ℝ := (entryW w (encode σ - 1) : ℝ)

theorem applyH8_encode (m : ℤ) (hL : 2 ≤ L) (u : ℕ) (σ : Fin L → Fin 2) :
    ((applyH8 m L u (encode σ) : ℤ) : ℂ) =
      8 * ((CertifiedGaps.StaggeredHeisenberg.model ((m : ℝ) / 4)).hamiltonian L *ᵥ vecC u) σ := by
  rw [hamiltonian_mulVec_apply m hL, applyH8, foldl_add_eq_sum, zero_add,
    ← Fin.sum_univ_eq_sum_range (fun j ↦
      if bit (encode σ) j = bit (encode σ) (((j : ℕ) + 1) % L) then
        entryU u ((encode σ ^^^ (1 <<< j)) ^^^ (1 <<< (((j : ℕ) + 1) % L)))
      else 0)]
  push_cast
  have hsum :
      (∑ j : Fin L, if bit (encode σ) (j : ℕ) = bit (encode σ) (((j : ℕ) + 1) % L) then
        ((entryU u ((encode σ ^^^ (1 <<< (j : ℕ))) ^^^ (1 <<< (((j : ℕ) + 1) % L))) : ℤ) : ℂ)
      else 0) =
      ∑ j : Fin L, if σ j = σ (finRotate L j) then vecC u (flipPair j σ) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : σ j = σ (finRotate L j)
    · have hb := (bit_encode_eq_iff σ j).2 h
      rw [ite_eq_left hb, ite_eq_left h, ← encode_flipPair]; rfl
    · have hb : bit (encode σ) j ≠ bit (encode σ) (((j : ℕ) + 1) % L) :=
        fun h' ↦ h ((bit_encode_eq_iff σ j).1 h')
      rw [ite_eq_right hb, ite_eq_right h]
  rw [hsum]
  rw [show ((diag8Nat m L (encode σ) : ℤ) : ℂ) = ((diag8Nat m L (encode σ) : ℝ) : ℂ) by norm_cast,
    diag8Nat_encode]
  simp only [vecC]
  ring

theorem applyH8Sub_encode (m : ℤ) (w : ℕ) {σ : Fin L → Fin 2}
    (hσ : σ ∈ Finset.univ.erase (allZero (L := L))) :
    (applyH8Sub m L w (encode σ) : ℝ) =
      8 * ∑ τ ∈ Finset.univ.erase (allZero (L := L)), HReal m L σ τ * vecW w τ := by
  have hsum_erase :
      ∑ τ ∈ Finset.univ.erase (allZero (L := L)), HReal m L σ τ * vecW w τ =
        (diagE8 m σ / 8) * vecW w σ -
        (1 / 2 : ℝ) * ∑ j : Fin L,
          if σ j = σ (finRotate L j) ∧ flipPair j σ ≠ allZero then
            vecW w (flipPair j σ)
          else 0 := by
    simp only [HReal, of_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    have hdiag : ∑ τ ∈ Finset.univ.erase (allZero (L := L)),
        (if σ = τ then diagE8 m σ / 8 else 0) * vecW w τ =
        (diagE8 m σ / 8) * vecW w σ := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, hσ, ite_true]
    rw [hdiag, sub_eq_add_neg]
    congr 1
    rw [Finset.sum_comm, ← neg_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hp : σ j = σ (finRotate L j) ∧ flipPair j σ ≠ allZero
    · have hmem : flipPair j σ ∈ Finset.univ.erase (allZero (L := L)) :=
        Finset.mem_erase.2 ⟨hp.2, Finset.mem_univ _⟩
      rw [ite_eq_left hp]
      simp only [hp.1, true_and, ite_mul, zero_mul, Finset.sum_ite_eq', hmem, ite_true]
    · rw [ite_eq_right hp]
      have hzero : ∀ τ ∈ Finset.univ.erase (allZero (L := L)),
          (if σ j = σ (finRotate L j) ∧ τ = flipPair j σ then -(1 / 2 : ℝ) else 0) *
            vecW w τ = 0 := fun τ hτ ↦ by
        split_ifs with h
        · exfalso; exact hp ⟨h.1, h.2 ▸ (Finset.mem_erase.1 hτ).1⟩
        · exact zero_mul _
      rw [Finset.sum_eq_zero hzero, mul_zero]
  rw [hsum_erase, applyH8Sub, foldl_add_eq_sum, zero_add,
    ← Fin.sum_univ_eq_sum_range (fun j ↦
      if bit (encode σ) j = bit (encode σ) (((j : ℕ) + 1) % L) then
        let s2 := (encode σ ^^^ (1 <<< (j : ℕ))) ^^^ (1 <<< (((j : ℕ) + 1) % L))
        if s2 = 0 then (0 : ℤ) else (entryW w (s2 - 1) : ℤ)
      else 0)]
  push_cast
  rw [diag8Nat_encode]
  have hsum2 :
      (∑ j : Fin L, if bit (encode σ) (j : ℕ) = bit (encode σ) (((j : ℕ) + 1) % L) then
        if (encode σ ^^^ (1 <<< (j : ℕ))) ^^^ (1 <<< (((j : ℕ) + 1) % L)) = 0 then (0 : ℝ)
        else (entryW w (((encode σ ^^^ (1 <<< (j : ℕ))) ^^^ (1 <<< (((j : ℕ) + 1) % L))) - 1) : ℝ)
      else 0) =
      ∑ j : Fin L,
        if σ j = σ (finRotate L j) ∧ flipPair j σ ≠ allZero then
          vecW w (flipPair j σ)
        else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : σ j = σ (finRotate L j)
    · have hb := (bit_encode_eq_iff σ j).2 h1
      rw [ite_eq_left hb]
      by_cases h2 : flipPair j σ = allZero
      · have hs2 : (encode σ ^^^ (1 <<< (j : ℕ))) ^^^ (1 <<< (((j : ℕ) + 1) % L)) = 0 := by
          rw [← encode_flipPair, encode_eq_zero_iff]; exact h2
        rw [ite_eq_left hs2, ite_eq_right (fun h ↦ h.2 h2)]
      · have hs2 : (encode σ ^^^ (1 <<< (j : ℕ))) ^^^ (1 <<< (((j : ℕ) + 1) % L)) ≠ 0 := by
          rw [← encode_flipPair]
          intro h
          exact h2 ((encode_eq_zero_iff _).1 h)
        rw [ite_eq_right hs2, ite_eq_left ⟨h1, h2⟩, ← encode_flipPair]; rfl
    · have hb : bit (encode σ) j ≠ bit (encode σ) (((j : ℕ) + 1) % L) :=
        fun h' ↦ h1 ((bit_encode_eq_iff σ j).1 h')
      rw [ite_eq_right hb, ite_eq_right (fun h ↦ h1 h.1)]
  rw [hsum2]
  simp only [vecW]
  ring

theorem dotU_eq (u : ℕ) : ((dotU L u : ℤ) : ℝ) = nsq (vecC (L := L) u) := by
  change _ = nsq fun σ : Fin L → Fin 2 ↦ ((entryU u (encode σ) : ℤ) : ℂ)
  rw [nsq_intCast, dotU, foldl_add_eq_sum, zero_add, ← sum_encode]
  simp [sq]

theorem resSqU_eq (m : ℤ) (hL : 2 ≤ L) (u : ℕ) (lam : ℤ) :
    ((resSqU m L u lam : ℕ) : ℝ) = (8 * (scale : ℝ)) ^ 2 * nsq
      ((CertifiedGaps.StaggeredHeisenberg.model ((m : ℝ) / 4)).hamiltonian L *ᵥ vecC u -
        ((lam / (8 * scale) : ℝ) : ℂ) • vecC u) := by
  rw [resSqU, foldl_add_eq_sum, zero_add, ← sum_encode, nsq_eq_sum, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  set t : ℤ := scale * applyH8 m L u (encode σ) - lam * entryU u (encode σ)
  have key : (t : ℂ) = ((8 * scale : ℝ) : ℂ) *
      (((CertifiedGaps.StaggeredHeisenberg.model ((m : ℝ) / 4)).hamiltonian L *ᵥ vecC u -
        ((lam / (8 * scale) : ℝ) : ℂ) • vecC u : (Fin L → Fin 2) → ℂ) σ) := by
    simp only [t, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [applyH8_encode m hL]
    simp only [vecC]
    have hS' : (scale : ℂ) ≠ 0 := by norm_num [scale]
    field_simp
  have h1 : ((t.natAbs : ℕ) : ℝ) ^ 2 = ‖(t : ℂ)‖ ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, Complex.norm_intCast]
  rw [h1, key, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  push_cast
  rfl

/-! ### Power table verification -/

theorem checkPow16Aux_spec : ∀ fuel k,
    checkPow16Aux fuel k (q16Num ^ k) (q16Den ^ k) = true →
    ∀ j, k ≤ j → j < k + fuel →
      q16Num ^ j * powDen ≤ entryPow j * q16Den ^ j
  | 0, _, _, _, hkj, hjlt => by omega
  | fuel + 1, k, h, j, hkj, hjlt => by
    simp only [checkPow16Aux, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hjk : j = k
    · subst hjk; exact h.1
    · have ih := checkPow16Aux_spec fuel (k + 1) (by
        simpa [pow_succ] using h.2)
      exact ih j (by omega) (by omega)

theorem pow16Table_ok : checkPow16Aux 241 0 1 1 = true := by decide +kernel

theorem pow16Table_bound {k : ℕ} (hk : k ≤ 240) :
    (93941307 / 10 ^ 8 : ℝ) ^ k ≤ (entryPow k : ℝ) / 10 ^ 10 := by
  have hnat := checkPow16Aux_spec 241 0 (by simpa using pow16Table_ok) k (Nat.zero_le k) (by omega)
  have hreal : ((q16Num ^ k * powDen : ℕ) : ℝ) ≤ ((entryPow k * q16Den ^ k : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  dsimp only [q16Num, q16Den, powDen] at hreal
  norm_num at hreal ⊢
  exact hreal

/-! ### From `ringCheck` to two-sided Gibbs trace bounds -/

theorem natAbs_le_real {x : ℤ} {k c : ℕ} (h : x.natAbs * k ≤ c) : |(x : ℝ)| * k ≤ c := by
  have : ((x.natAbs * k : ℕ) : ℝ) ≤ c := by exact_mod_cast h
  rwa [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs] at this

theorem scale2_toNat : ((scale ^ 2).toNat : ℝ) = (scale : ℝ) ^ 2 := by
  rw [show (scale ^ 2).toNat = 2 ^ 80 by decide]; norm_num [scale]

theorem scale4_toNat : ((scale ^ 4).toNat : ℝ) = (scale : ℝ) ^ 4 := by
  rw [show (scale ^ 4).toNat = 2 ^ 160 by decide]; norm_num [scale]

theorem exists_ground_of_check {m : ℤ} (hL : 2 ≤ L) (u : ℕ) (lam : ℤ)
    (hdot : (dotU L u - scale ^ 2).natAbs * 10 ^ 10 ≤ (scale ^ 2).toNat)
    (hres : resSqU m L u lam * 10 ^ 14 ≤ (scale ^ 4).toNat) :
    ∃ i, |((CertifiedGaps.StaggeredHeisenberg.model ((m : ℝ) / 4)).spectrum L i) -
      lam / (8 * scale)| ≤ rad := by
  have hS : (0 : ℝ) < scale := by norm_num [scale]
  have : Nonempty (Fin L → Fin 2) := ⟨allZero⟩
  obtain ⟨i, hi⟩ := Spectral.exists_eigenvalue_near
    ((CertifiedGaps.StaggeredHeisenberg.model ((m : ℝ) / 4)).hamiltonian_isHermitian L)
    (vecC u) (lam / (8 * scale))
  replace hi :
      ((CertifiedGaps.StaggeredHeisenberg.model ((m : ℝ) / 4)).spectrum L i -
        lam / (8 * scale)) ^ 2 * Spectral.nsq (vecC (L := L) u) ≤
      Spectral.nsq ((CertifiedGaps.StaggeredHeisenberg.model ((m : ℝ) / 4)).hamiltonian L *ᵥ
        vecC u - ((lam / (8 * scale) : ℝ) : ℂ) • vecC u) := hi
  refine ⟨i, ?_⟩
  rw [← dotU_eq] at hi
  have hres' : ((resSqU m L u lam : ℕ) : ℝ) * 10 ^ 14 ≤ (scale : ℝ) ^ 4 := by
    have : ((resSqU m L u lam * 10 ^ 14 : ℕ) : ℝ) ≤ ((scale ^ 4).toNat : ℕ) := by
      exact_mod_cast hres
    rw [scale4_toNat] at this
    push_cast at this ⊢
    linarith
  have hdot' : |((dotU L u : ℤ) : ℝ) - (scale : ℝ) ^ 2| * 10 ^ 10 ≤ (scale : ℝ) ^ 2 := by
    have := natAbs_le_real hdot
    rw [scale2_toNat] at this
    push_cast at this ⊢
    linarith
  rw [resSqU_eq m hL] at hres'
  set d := (CertifiedGaps.StaggeredHeisenberg.model ((m : ℝ) / 4)).spectrum L i -
    lam / (8 * scale)
  set N := ((dotU L u : ℤ) : ℝ)
  set K := (scale : ℝ) ^ 2 with hK
  have hKpos : 0 < K := by positivity
  have hN : K * (1 - 1 / 10 ^ 10) ≤ N := by
    have := neg_abs_le (N - K)
    nlinarith
  have hd : d ^ 2 * N * (64 * K) ≤ ((resSqU m L u lam : ℕ) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hi (sq_nonneg (8 * (scale : ℝ)))
    have h2 : (8 * (scale : ℝ)) ^ 2 = 64 * K := by rw [hK]; ring
    rw [resSqU_eq m hL, h2]
    rw [h2] at h1
    linarith
  have hd' : d ^ 2 * (1 - 1 / 10 ^ 10) * 64 * K ^ 2 ≤ K ^ 2 / 10 ^ 14 := by
    have h3 : d ^ 2 * (K * (1 - 1 / 10 ^ 10)) * (64 * K) ≤ d ^ 2 * N * (64 * K) := by gcongr
    have h4 : ((resSqU m L u lam : ℕ) : ℝ) ≤ K ^ 2 / 10 ^ 14 := by
      rw [le_div_iff₀ (by norm_num), hK]
      rw [resSqU_eq m hL]
      linarith
    nlinarith
  have hd2 : d ^ 2 ≤ rad ^ 2 := by
    have hK2 : 0 < K ^ 2 := by positivity
    have h5 : d ^ 2 * (1 - 1 / 10 ^ 10) * 64 ≤ 1 / 10 ^ 14 := by
      rw [show K ^ 2 / 10 ^ 14 = 1 / 10 ^ 14 * K ^ 2 by ring] at hd'
      nlinarith
    rw [rad]
    nlinarith [sq_nonneg d]
  exact abs_le.2 (abs_le_of_sq_le_sq' hd2 (by norm_num [rad]))

/-- **Two-sided Gibbs partition function bounds** for a ring certified by `ringCheck`. -/
theorem partition_bounds_of_ringCheck {m : ℤ} {L bNum bDen : ℕ} {lam aNum bHiNum : ℤ}
    {u w k TNum : ℕ}
    (hL : 2 ≤ L) (hbNum : 0 < bNum) (hbDen : 0 < bDen)
    (hchk : ringCheck m L bNum bDen lam aNum u w k TNum = true)
    (ha : (aNum : ℝ) / aDen ≤ lam / (8 * scale) - rad)
    (hb : lam / (8 * scale) + rad ≤ (bHiNum : ℝ) / aDen)
    (hsep : (bHiNum : ℝ) / aDen < (aNum : ℝ) / aDen + (bDen : ℝ) / (bNum : ℝ)) :
    let M := CertifiedGaps.StaggeredHeisenberg.model ((m : ℝ) / 4)
    let β : ℝ := (bNum : ℝ) / (bDen : ℝ)
    let a₀ : ℝ := (aNum : ℝ) / (aDen : ℝ)
    let b₀ : ℝ := (bHiNum : ℝ) / (aDen : ℝ)
    (∀ β' : ℝ, 0 ≤ β' → exp (-(β' * b₀)) ≤ M.partitionFunction L β') ∧
    M.partitionFunction L β ≤ exp (-(β * a₀)) * (1 + (TNum : ℝ) / 10 ^ 10) := by
  simp only [ringCheck, cwCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hchk
  rcases hchk with ⟨⟨hdot, hres⟩, hcw_all, hTsum⟩
  obtain ⟨i₀, hi₀⟩ := exists_ground_of_check hL u lam hdot hres
  have hi₀' := abs_le.1 hi₀
  set M := CertifiedGaps.StaggeredHeisenberg.model ((m : ℝ) / 4)
  set β : ℝ := (bNum : ℝ) / (bDen : ℝ)
  set a₀ : ℝ := (aNum : ℝ) / (aDen : ℝ)
  set b₀ : ℝ := (bHiNum : ℝ) / (aDen : ℝ)
  have hβpos : 0 < β := by positivity
  have ha₀_le : a₀ ≤ M.spectrum L i₀ := by linarith
  have hb₀_ge : M.spectrum L i₀ ≤ b₀ := by linarith
  constructor
  · intro β' hβ'
    rw [RPRing.partitionFunction_eq_sum]
    exact trace_ge_of_ground (M.hamiltonian_isHermitian L) hβ' ⟨i₀, hb₀_ge⟩
  · set S := Finset.univ.erase (allZero (L := L))
    have hidx : ∀ σ ∈ S, encode σ - 1 < 2 ^ L - 1 := fun σ hσ ↦ by
      have hne : encode σ ≠ 0 := fun h ↦ (Finset.mem_erase.1 hσ).1 ((encode_eq_zero_iff σ).1 h)
      have hlt : encode σ < 2 ^ L := encode_lt σ
      omega
    have hw_pos : ∀ σ ∈ S, 0 < vecW w σ := fun σ hσ ↦ by
      have hc := (hcw_all (encode σ - 1) (hidx σ hσ)).1.1.1
      dsimp only [vecW]
      exact_mod_cast hc
    have hμ_bucket : ∀ σ ∈ S,
        ((entryK k (encode σ - 1) : ℝ) / 16) ≤ β * (cwBound (HReal m L) S (vecW w) σ - a₀) := by
      intro σ hσ
      have hne : encode σ ≠ 0 := fun h ↦ (Finset.mem_erase.1 hσ).1 ((encode_eq_zero_iff σ).1 h)
      have hsucc : encode σ - 1 + 1 = encode σ := Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)
      have hc := (hcw_all (encode σ - 1) (hidx σ hσ)).2
      rw [hsucc] at hc
      have hcr : (((entryK k (encode σ - 1) : ℤ) * (bDen : ℤ) * aDen *
          (entryW w (encode σ - 1) : ℤ) : ℤ) : ℝ) ≤
          ((2 * (bNum : ℤ) * (aDen * applyH8Sub m L w (encode σ) -
            8 * aNum * (entryW w (encode σ - 1) : ℤ)) : ℤ) : ℝ) := by exact_mod_cast hc
      push_cast at hcr
      rw [applyH8Sub_encode m w hσ] at hcr
      have hws : 0 < vecW w σ := hw_pos σ hσ
      have haDen_pos : (0 : ℝ) < aDen := by norm_num [aDen]
      have hbDen_pos : (0 : ℝ) < (bDen : ℝ) := by positivity
      have hcw_def : cwBound (HReal m L) S (vecW w) σ =
          (∑ τ ∈ S, HReal m L σ τ * vecW w τ) / vecW w σ := rfl
      rw [hcw_def, div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
      have hden_pos : 0 < (bDen : ℝ) * (aDen : ℝ) * vecW w σ := by positivity
      rw [show β * ((∑ τ ∈ S, HReal m L σ τ * vecW w τ) / vecW w σ - a₀) * 16 =
          (2 * (bNum : ℝ) * ((aDen : ℝ) * (8 * ∑ τ ∈ S, HReal m L σ τ * vecW w τ) -
            8 * (aNum : ℝ) * vecW w σ)) / ((bDen : ℝ) * (aDen : ℝ) * vecW w σ) by
        dsimp only [β, a₀]; field_simp; ring]
      rw [le_div_iff₀ hden_pos]
      dsimp only [vecW] at hcr ⊢
      linarith
    have hμ_rho : ∀ σ ∈ S, a₀ + 1 / β ≤ cwBound (HReal m L) S (vecW w) σ := fun σ hσ ↦ by
      have hk16 : (16 : ℝ) ≤ (entryK k (encode σ - 1) : ℝ) := by
        exact_mod_cast (hcw_all (encode σ - 1) (hidx σ hσ)).1.1.2
      have h1 : (1 : ℝ) ≤ β * (cwBound (HReal m L) S (vecW w) σ - a₀) := by
        have := hμ_bucket σ hσ
        linarith
      have h2 : 1 / β ≤ cwBound (HReal m L) S (vecW w) σ - a₀ := by
        rw [div_le_iff₀ hβpos]
        linarith
      linarith
    have hb_lt_rho : b₀ < a₀ + 1 / β := by
      have hinv : 1 / β = (bDen : ℝ) / (bNum : ℝ) := by dsimp only [β]; field_simp
      rw [hinv]; exact hsep
    have htr := trace_le_of_ground_and_stoquastic (M.hamiltonian_isHermitian L) (HReal m L)
      (hamiltonian_eq_HReal m hL) (HReal_symm m hL) (HReal_stoq m) allZero (vecW w)
      hw_pos hβpos.le ⟨i₀, ha₀_le, hb₀_ge⟩ hb_lt_rho hμ_rho
    rw [RPRing.partitionFunction_eq_sum]
    refine htr.trans ?_
    have htail : ∑ σ ∈ S, exp (-(β * (cwBound (HReal m L) S (vecW w) σ - a₀))) ≤
        (TNum : ℝ) / 10 ^ 10 := by
      calc ∑ σ ∈ S, exp (-(β * (cwBound (HReal m L) S (vecW w) σ - a₀)))
          ≤ ∑ σ ∈ S, (entryPow (entryK k (encode σ - 1)) : ℝ) / 10 ^ 10 := by
            refine Finset.sum_le_sum fun σ hσ ↦ ?_
            have hk240 : entryK k (encode σ - 1) ≤ 240 :=
              (hcw_all (encode σ - 1) (hidx σ hσ)).1.2
            exact (exp_neg_le_of_bucket16 (hμ_bucket σ hσ)).trans (pow16Table_bound hk240)
        _ = (∑ i ∈ Finset.range (2 ^ L - 1),
              (entryPow (entryK k i) : ℝ)) / 10 ^ 10 := by
            rw [← Finset.sum_div, sum_encode_erase (fun i ↦ (entryPow (entryK k i) : ℝ))]
        _ ≤ (TNum : ℝ) / 10 ^ 10 := by
            gcongr
            rw [foldl_add_eq_sum, zero_add] at hTsum
            exact_mod_cast hTsum
    have hrewrite :
        exp (-(β * a₀)) + ∑ σ ∈ S, exp (-(β * cwBound (HReal m L) S (vecW w) σ)) =
          exp (-(β * a₀)) *
            (1 + ∑ σ ∈ S, exp (-(β * (cwBound (HReal m L) S (vecW w) σ - a₀)))) := by
      rw [mul_add, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← exp_add]
      congr 1; ring
    rw [hrewrite]
    gcongr

/-- **Seed purity inequalities** from certified `L = 4` and `L = 8` witnesses. -/
theorem seeds_of_ringChecks {m : ℤ} {bNum bDen : ℕ}
    {lam4 a4 b4 lam8 a8 b8 : ℤ} {u4 u8 w4 k4 w8 k8 T4 T8 : ℕ} {εs εt : ℝ}
    (hbNum : 0 < bNum) (hbDen : 0 < bDen)
    (h4 : ringCheck m 4 bNum bDen lam4 a4 u4 w4 k4 T4 = true)
    (h8 : ringCheck m 8 bNum bDen lam8 a8 u8 w8 k8 T8 = true)
    (ha4 : (a4 : ℝ) / aDen ≤ lam4 / (8 * scale) - rad)
    (hb4 : lam4 / (8 * scale) + rad ≤ (b4 : ℝ) / aDen)
    (hsep4 : (b4 : ℝ) / aDen < (a4 : ℝ) / aDen + (bDen : ℝ) / (bNum : ℝ))
    (ha8 : (a8 : ℝ) / aDen ≤ lam8 / (8 * scale) - rad)
    (hb8 : lam8 / (8 * scale) + rad ≤ (b8 : ℝ) / aDen)
    (hsep8 : (b8 : ℝ) / aDen < (a8 : ℝ) / aDen + (bDen : ℝ) / (bNum : ℝ))
    (hx0 : 0 ≤ ((bNum : ℝ) / (bDen : ℝ)) * ((b8 : ℝ) / aDen - 2 * ((a4 : ℝ) / aDen)))
    (hxt0 : 0 ≤ 2 * ((bNum : ℝ) / (bDen : ℝ)) * ((b8 : ℝ) / aDen - (a8 : ℝ) / aDen))
    (hεs : let x := ((bNum : ℝ) / (bDen : ℝ)) * ((b8 : ℝ) / aDen - 2 * ((a4 : ℝ) / aDen))
      1 - εs ≤ (1 - x + x ^ 2 / 2 - x ^ 3 / 6) / (1 + (T4 : ℝ) / 10 ^ 10) ^ 2)
    (hεt : let xt := 2 * ((bNum : ℝ) / (bDen : ℝ)) * ((b8 : ℝ) / aDen - (a8 : ℝ) / aDen)
      1 - εt ≤ (1 - xt + xt ^ 2 / 2 - xt ^ 3 / 6) / (1 + (T8 : ℝ) / 10 ^ 10) ^ 2) :
    let M := CertifiedGaps.StaggeredHeisenberg.model ((m : ℝ) / 4)
    let β : ℝ := (bNum : ℝ) / (bDen : ℝ)
    1 - εs ≤ M.spatialPurity 4 β ∧ 1 - εt ≤ M.thermalPurity 8 β := by
  set M := CertifiedGaps.StaggeredHeisenberg.model ((m : ℝ) / 4)
  set β : ℝ := (bNum : ℝ) / (bDen : ℝ)
  have hβpos : 0 < β := by positivity
  obtain ⟨hl4, hu4⟩ :=
    partition_bounds_of_ringCheck (by decide : 2 ≤ 4) hbNum hbDen h4 ha4 hb4 hsep4
  obtain ⟨hl8, hu8⟩ :=
    partition_bounds_of_ringCheck (by decide : 2 ≤ 8) hbNum hbDen h8 ha8 hb8 hsep8
  have hZ4pos : 0 < M.partitionFunction 4 β := by
    rw [RPRing.partitionFunction_eq_sum]
    exact Finset.sum_pos (fun _ _ ↦ exp_pos _) ⟨allZero, Finset.mem_univ _⟩
  have hZ8pos : 0 < M.partitionFunction 8 β := by
    rw [RPRing.partitionFunction_eq_sum]
    exact Finset.sum_pos (fun _ _ ↦ exp_pos _) ⟨allZero, Finset.mem_univ _⟩
  constructor
  · -- Spatial purity `P_s(4, β) = Z_8(β) / Z_4(β)^2`
    set x : ℝ := β * ((b8 : ℝ) / aDen - 2 * ((a4 : ℝ) / aDen))
    have hlow8 : exp (-(β * ((a4 : ℝ) / aDen))) ^ 2 * exp (-x) ≤ M.partitionFunction 8 β := by
      refine le_trans (le_of_eq ?_) (hl8 β hβpos.le)
      rw [← exp_nat_mul, ← exp_add]
      exact congrArg exp (by dsimp only [x]; rw [Nat.cast_ofNat]; ring)
    have hrat := ratio_ge_of_bounds_cubic (exp_pos (-(β * ((a4 : ℝ) / aDen)))) hZ4pos hx0
      hu4 hlow8 (by positivity) le_rfl
    exact hεs.trans (by simpa [RPRing.spatialPurity] using hrat)
  · -- Thermal purity `P_τ(8, β) = Z_8(2 β) / Z_8(β)^2`
    set xt : ℝ := 2 * β * ((b8 : ℝ) / aDen - (a8 : ℝ) / aDen)
    have hlow8_2 : exp (-(β * ((a8 : ℝ) / aDen))) ^ 2 * exp (-xt) ≤
        M.partitionFunction 8 (2 * β) := by
      refine le_trans (le_of_eq ?_) (hl8 (2 * β) (by positivity))
      rw [← exp_nat_mul, ← exp_add]
      exact congrArg exp (by dsimp only [xt]; rw [Nat.cast_ofNat]; ring)
    have hrat := ratio_ge_of_bounds_cubic (exp_pos (-(β * ((a8 : ℝ) / aDen)))) hZ8pos hxt0
      hu8 hlow8_2 (by positivity) le_rfl
    exact hεt.trans (by simpa [RPRing.thermalPurity] using hrat)

end Bridge

/-! ### Unconditional seed theorems (`h = 1` and `h = 3/4`) -/

section ConcreteSeeds

theorem h1_L4_ok :
    ringCheck 4 4 4 1 h1_L4_lam h1_L4_aNum h1_L4_u h1_L4_w h1_L4_k h1_L4_TNum = true := by
  decide +kernel

theorem h1_L8_ok :
    ringCheck 4 8 4 1 h1_L8_lam h1_L8_aNum h1_L8_u h1_L8_w h1_L8_k h1_L8_TNum = true := by
  decide +kernel

/-- **Unconditional seeds for `h = 1` at `n₀ = 4`, `β₀ = 4`.** -/
theorem seeds_h1 :
    1 - (9148698e-8 : ℝ) ≤ (CertifiedGaps.StaggeredHeisenberg.model 1).spatialPurity 4 4 ∧
    1 - (2962645e-8 : ℝ) ≤ (CertifiedGaps.StaggeredHeisenberg.model 1).thermalPurity 8 4 := by
  have h := seeds_of_ringChecks (m := 4) (bNum := 4) (bDen := 1)
    (lam4 := h1_L4_lam) (a4 := h1_L4_aNum) (b4 := h1_L4_bNum)
    (lam8 := h1_L8_lam) (a8 := h1_L8_aNum) (b8 := h1_L8_bNum)
    (u4 := h1_L4_u) (u8 := h1_L8_u) (w4 := h1_L4_w) (k4 := h1_L4_k)
    (w8 := h1_L8_w) (k8 := h1_L8_k) (T4 := h1_L4_TNum) (T8 := h1_L8_TNum)
    (εs := 9148698e-8) (εt := 2962645e-8)
    (by decide) (by decide) h1_L4_ok h1_L8_ok
    (by norm_num [h1_L4_aNum, h1_L4_lam, aDen, scale, rad])
    (by norm_num [h1_L4_bNum, h1_L4_lam, aDen, scale, rad])
    (by norm_num [h1_L4_aNum, h1_L4_bNum, aDen])
    (by norm_num [h1_L8_aNum, h1_L8_lam, aDen, scale, rad])
    (by norm_num [h1_L8_bNum, h1_L8_lam, aDen, scale, rad])
    (by norm_num [h1_L8_aNum, h1_L8_bNum, aDen])
    (by norm_num [h1_L4_aNum, h1_L8_bNum, aDen])
    (by norm_num [h1_L8_aNum, h1_L8_bNum, aDen])
    (by norm_num [h1_L4_aNum, h1_L8_bNum, h1_L4_TNum, aDen])
    (by norm_num [h1_L8_aNum, h1_L8_bNum, h1_L8_TNum, aDen])
  norm_num at h ⊢
  exact h

theorem h3_4_L4_ok :
    ringCheck 3 4 19 4 h3_4_L4_lam h3_4_L4_aNum h3_4_L4_u h3_4_L4_w h3_4_L4_k h3_4_L4_TNum =
      true := by
  decide +kernel

theorem h3_4_L8_ok :
    ringCheck 3 8 19 4 h3_4_L8_lam h3_4_L8_aNum h3_4_L8_u h3_4_L8_w h3_4_L8_k h3_4_L8_TNum =
      true := by
  decide +kernel

/-- **Unconditional seeds for `h = 3/4` at `n₀ = 4`, `β₀ = 19/4`.** -/
theorem seeds_h3_4 :
    1 - (17539962e-8 : ℝ) ≤
      (CertifiedGaps.StaggeredHeisenberg.model (3 / 4)).spatialPurity 4 (19 / 4) ∧
    1 - (5112751e-8 : ℝ) ≤
      (CertifiedGaps.StaggeredHeisenberg.model (3 / 4)).thermalPurity 8 (19 / 4) := by
  have h := seeds_of_ringChecks (m := 3) (bNum := 19) (bDen := 4)
    (lam4 := h3_4_L4_lam) (a4 := h3_4_L4_aNum) (b4 := h3_4_L4_bNum)
    (lam8 := h3_4_L8_lam) (a8 := h3_4_L8_aNum) (b8 := h3_4_L8_bNum)
    (u4 := h3_4_L4_u) (u8 := h3_4_L8_u) (w4 := h3_4_L4_w) (k4 := h3_4_L4_k)
    (w8 := h3_4_L8_w) (k8 := h3_4_L8_k) (T4 := h3_4_L4_TNum) (T8 := h3_4_L8_TNum)
    (εs := 17539962e-8) (εt := 5112751e-8)
    (by decide) (by decide) h3_4_L4_ok h3_4_L8_ok
    (by norm_num [h3_4_L4_aNum, h3_4_L4_lam, aDen, scale, rad])
    (by norm_num [h3_4_L4_bNum, h3_4_L4_lam, aDen, scale, rad])
    (by norm_num [h3_4_L4_aNum, h3_4_L4_bNum, aDen])
    (by norm_num [h3_4_L8_aNum, h3_4_L8_lam, aDen, scale, rad])
    (by norm_num [h3_4_L8_bNum, h3_4_L8_lam, aDen, scale, rad])
    (by norm_num [h3_4_L8_aNum, h3_4_L8_bNum, aDen])
    (by norm_num [h3_4_L4_aNum, h3_4_L8_bNum, aDen])
    (by norm_num [h3_4_L8_aNum, h3_4_L8_bNum, aDen])
    (by norm_num [h3_4_L4_aNum, h3_4_L8_bNum, h3_4_L4_TNum, aDen])
    (by norm_num [h3_4_L8_aNum, h3_4_L8_bNum, h3_4_L8_TNum, aDen])
  norm_num at h ⊢
  exact h

end ConcreteSeeds

end Leaderboard.Unconditional.StaggeredHeisenberg
