/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import Leaderboard.LanePackedRing
import Leaderboard.LanePackedB3Data4
import Leaderboard.LanePackedB3Data6

/-!
# The traces of the short spin-1 rings at `β' = 3`, without hypotheses

Here `β' = 3` is the inverse temperature of an auxiliary table (the tables of the papers are at
`b = 49/4` and `b = 21/2`). For the rings of `n = 4, 6` sites, untwisted (`g = 0`) and with
the twist `P` (`g = 1`), the shifted trace `e^{-3κn} Z_n(3, g)`, `κ = 700741/500000`, lies
within `10⁻⁵` of `center3 n g` (`shiftedTrace3_mem_center`, `shiftedZ3_mem_center`).
No hypothesis is left: the integer totals are computed in the kernel by the packed recursion
of `Leaderboard/LanePacked.lean` (`Leaderboard/LanePackedB3Data<n>.lean`).

The proof follows `CertifiedGaps/Heisenberg/ThermalTable.lean` (the table at `b = 49/4`) with
the same matrix `D = (32 - 3n) I - 2 H_n(g)` and scale `Q = 2⁵⁵`, and the Poisson weights of mean
`24` conditioned to `j ≤ 128`: `e^{-(3/2)((3/2) n + H)} = e^{24 (D/32 - 1)}`.

* `coeffs3`: the list of coefficients given to the evaluator (`coeff3_list`).
* `coeff3`, `column3`, `total3`: the coefficients `⌊Q p_j⌋`, the integer columns and the total
  `∑_ρ ν_ρ ∑_w X_ρ(w)²`, defined like `thermalCoeff`, `thermalColumn`, `hornerTotal`.
* `column3_error`: `‖X_ρ - Q F e_ρ‖ ≤ 129 (d_n + 1) + 1`.
* `shiftedTrace3_mem`: the enclosure of the shifted trace from the total.
* `total3_four`, `total3_six`: the totals, from the kernel runs.
-/

namespace Leaderboard.LanePacked

open Finset Matrix CertifiedGaps CertifiedGaps.Trace CertifiedGaps.Trace.Packed
open CertifiedGaps.SpinOneHeisenberg CertifiedGaps.SpinOneHeisenberg.ThermalPacked
open scoped Nat

/-! ### The integer algorithm at `β' = 3` -/

/-- The coefficients of the evaluator: `⌊2⁵⁵ p_j⌋`, `j ≤ 128`, for the mean `24`. -/
def coeffs3 : List ℕ := poissonCoeffs 24 128 129 55

/-- The integer Horner coefficients `c_j = ⌊Q p_j⌋` with the Poisson weights `p_j` of mean `24`
conditioned to `j ≤ 128`. -/
def coeff3 (j : ℕ) : ℤ := ⌊thermalScale * poissonWeight 24 128 j⌋

/-- The integer column `X ← ⌊D X / 32⌋ + c_j e_ρ` for `j = 128, …, 0`, from `X = 0`. -/
def column3 (n : ℕ) (g : Fin 2) (ρ : Fin n → Fin 3) : (Fin n → Fin 3) → ℤ :=
  hornerFloor (thermalMatrix n g) 32 coeff3 ρ 128

/-- The integer total `∑_ρ ν_ρ ∑_w X_ρ(w)²` over the representatives `ρ` of the words. -/
def total3 (n : ℕ) (g : Fin 2) : ℤ :=
  ∑ ρ ∈ univ.image (thermalRep (n := n)),
    (#{x | thermalRep x = ρ} : ℤ) * ∑ w, column3 n g ρ w ^ 2

/-! ### The coefficients -/

/-- `fact` is the factorial. -/
theorem fact_eq (k : ℕ) : fact k = k ! := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fact, ih, Nat.factorial_succ]

/-- `p_j = v_j / ∑ v` with `v_j = 24ʲ 128!/j!`. -/
theorem poissonWeight3_eq {j : ℕ} (hj : j ≤ 128) :
    poissonWeight 24 128 j = (LanePacked.poissonNum 24 128 j : ℚ) /
      ((((List.range 129).map (LanePacked.poissonNum 24 128)).sum : ℕ) : ℚ) := by
  have hcast : ∀ l ≤ 128, (LanePacked.poissonNum 24 128 l : ℚ) = 24 ^ l / l ! * 128 ! :=
    fun l hl ↦ by
      rw [LanePacked.poissonNum, fact_eq, fact_eq, Nat.cast_mul,
        Nat.cast_div (Nat.factorial_dvd_factorial hl) (by positivity)]
      push_cast
      ring
  have hden : ((((List.range 129).map (LanePacked.poissonNum 24 128)).sum : ℕ) : ℚ) =
      poissonMass 24 128 * 128 ! := by
    rw [list_sum_range, Nat.cast_sum, poissonMass, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l hl ↦ hcast l (by simp at hl; omega)
  have h128 : (128 ! : ℚ) ≠ 0 := by positivity
  rw [poissonWeight, hcast j hj, hden, mul_div_mul_right _ _ h128]

/-- `c_j = ⌊2⁵⁵ p_j⌋` is the natural-number quotient. -/
theorem coeff3_eq {j : ℕ} (hj : j ≤ 128) :
    coeff3 j = ((2 ^ 55 * LanePacked.poissonNum 24 128 j /
      ((List.range 129).map (LanePacked.poissonNum 24 128)).sum : ℕ) : ℤ) := by
  rw [coeff3, poissonWeight3_eq hj, thermalScale, ← mul_div_assoc,
    show (2 : ℚ) ^ 55 * LanePacked.poissonNum 24 128 j =
      ((2 ^ 55 * LanePacked.poissonNum 24 128 j : ℕ) : ℚ) by push_cast; rfl,
    Rat.floor_natCast_div_natCast]
  norm_cast

/-- The coefficient list of `column3` is `coeffs3`. -/
theorem coeff3_list : (List.range (128 + 1)).map coeff3 = coeffs3.map (↑) := by
  refine List.ext_getElem (by simp [coeffs3, poissonCoeffs]) fun j h1 h2 ↦ ?_
  have hj : j < 129 := by simpa using h1
  rw [List.getElem_map, List.getElem_range, coeff3_eq (by omega)]
  simp only [coeffs3, poissonCoeffs, List.getElem_map, List.getElem_range]

/-- The coefficients fit below the bias of the lanes. -/
theorem coeffs3_lt : ∀ c ∈ coeffs3, c < 2 ^ 57 := by decide +kernel

/-! ### The total from the kernel runs -/

/-- The total as a sum over the word numbers. -/
theorem total3_eq_sum_range {n : ℕ} (hn : 2 ≤ n) (g : Fin 2) :
    total3 n g = ∑ x ∈ range (3 ^ n), ∑ k ∈ range (3 ^ n),
      specCol (ringBand n g) 32 (repNum n x) (coeffs3.map (↑)) k ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hD := ringBand_inRange hn g
  have hsum : total3 (m + 2) g =
      ∑ x : Fin (m + 2) → Fin 3, ∑ w, column3 (m + 2) g (thermalRep x) w ^ 2 := by
    have h := Finset.sum_comp (s := univ) (fun ρ ↦ ∑ w, column3 (m + 2) g ρ w ^ 2)
      (thermalRep (n := m + 2))
    simp only [nsmul_eq_mul] at h
    rw [h, total3]
  rw [hsum, ← sum_words (fun x ↦ ∑ k ∈ range (3 ^ (m + 2)),
    specCol (ringBand (m + 2) g) 32 (repNum (m + 2) x) (coeffs3.map (↑)) k ^ 2)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [repNum_wordNum, ← sum_words (fun k ↦ specCol (ringBand (m + 2) g) 32
    (wordNum (m + 2) (thermalRep x)) (coeffs3.map (↑)) k ^ 2)]
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [column3, hornerFloor_thermalMatrix hD, coeff3_list]

/-- The total of the untwisted ring of `n` sites from its kernel runs. -/
theorem total3_zero {n : ℕ} (hn : 2 ≤ n) (hn' : 3 * n ≤ 32) {pieces : List (ℕ × ℕ × List ℕ)}
    {table : List (ℕ × ℕ × ℕ)} {W : ℕ}
    (hsum : ((ringCfg n false).pos.map Term.c).sum + ((ringCfg n false).neg.map Term.c).sum +
      2 ^ 6 ≤ 2 ^ 72)
    (hrow : (ringCfg n false).rowCheck = true)
    (hcols : ColsOk (ringCfg n false) (2 * n) (poissonCoeffs 24 128 129 55) table)
    (hreps : RepsOk n pieces) (hchk : repCheck n pieces table = true)
    (hW : (table.map fun e ↦ e.2.1 * e.2.2).sum = W) : total3 n 0 = W := by
  rw [← hW, total3_eq_sum_range hn]
  refine specTotal_eq_of_table (ringCfg_sem_zero hn') (ringCfg_ok hn false hsum hrow) ?_
    coeffs3_lt hcols hreps hchk
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by norm_num) n

/-- The total of the twisted ring of `n` sites from its kernel runs. -/
theorem total3_one {n : ℕ} (hn : 2 ≤ n) (hn' : 3 * n ≤ 32) {pieces : List (ℕ × ℕ × List ℕ)}
    {table : List (ℕ × ℕ × ℕ)} {W : ℕ}
    (hsum : ((ringCfg n true).pos.map Term.c).sum + ((ringCfg n true).neg.map Term.c).sum +
      2 ^ 6 ≤ 2 ^ 72)
    (hrow : (ringCfg n true).rowCheck = true)
    (hcols : ColsOk (ringCfg n true) (2 * n) (poissonCoeffs 24 128 129 55) table)
    (hreps : RepsOk n pieces) (hchk : repCheck n pieces table = true)
    (hW : (table.map fun e ↦ e.2.1 * e.2.2).sum = W) : total3 n 1 = W := by
  rw [← hW, total3_eq_sum_range hn]
  refine specTotal_eq_of_table (ringCfg_sem_one hn') (ringCfg_ok hn true hsum hrow) ?_
    coeffs3_lt hcols hreps hchk
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by norm_num) n

/-- The integer totals at `β' = 3` as computed by the generator (they appear in no paper):
`g = 0` untwisted, `g = 1` twisted. -/
def ringTotal3 : ℕ → Fin 2 → ℕ
  | 4, 0 => 1493731907389471794256155586506192
  | 4, 1 => 296657743094320158776355976650617
  | 6, 0 => 560187144367544313791470536097576
  | 6, 1 => 242330195282474482761738298192361
  | _, _ => 0

/-- **The totals of the ring of `4` sites at `β' = 3`.** -/
theorem total3_four (g : Fin 2) : total3 4 g = ringTotal3 4 g := by
  fin_cases g
  · exact total3_zero (by norm_num) (by norm_num) Ring4.sumCheckI3 Ring4.rowCheckI3
      Ring4.colsOkI3 Ring4.repsOk Ring4.repCheckI3 Ring4.totalI3
  · exact total3_one (by norm_num) (by norm_num) Ring4.sumCheckP3 Ring4.rowCheckP3
      Ring4.colsOkP3 Ring4.repsOk Ring4.repCheckP3 Ring4.totalP3

/-- **The totals of the ring of `6` sites at `β' = 3`.** -/
theorem total3_six (g : Fin 2) : total3 6 g = ringTotal3 6 g := by
  fin_cases g
  · exact total3_zero (by norm_num) (by norm_num) Ring6.sumCheckI3 Ring6.rowCheckI3
      Ring6.colsOkI3 Ring6.repsOk Ring6.repCheckI3 Ring6.totalI3
  · exact total3_one (by norm_num) (by norm_num) Ring6.sumCheckP3 Ring6.rowCheckP3
      Ring6.colsOkP3 Ring6.repsOk Ring6.repCheckP3 Ring6.totalP3

/-! ### The column error -/

/-- The half-step factor is the Poisson exponential: `F = e^{-(3/2)((3/2) n + H)} = e^{24(R - 1)}`
at `β' = 3`. -/
theorem gibbsHalf_hamZ_three (n : ℕ) (g : Fin 2) :
    gibbsHalf (hamZ n g) 3 (3 * n / 2) =
      NormedSpace.exp ((24 : ℂ) • (thermalR n g - 1)) := by
  rw [gibbsHalf, thermalR_eq]
  congr 1
  push_cast
  module

/-- `η(24, 128) < 2⁻⁷⁰`. -/
theorem poissonError_24_128 : poissonError 24 128 < 1 / 2 ^ 70 := by
  have h := poissonError_le_three_pow_div 24 128
  simp only [Nat.cast_ofNat] at h
  refine h.trans_lt ?_
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  calc (3 : ℝ) ^ 24 * 2 ^ 70 < (2 ^ 2) ^ 24 * 2 ^ 70 := by gcongr; norm_num
    _ = 2 ^ 118 := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ 128 := pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- The instance `(m, J) = (24, 128)` of the Fox–Glynn estimate. -/
theorem nsq_exp_sub_poisson_24_128 {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Matrix ι ι ℂ}
    (hR : R.IsHermitian) (hspec : ∀ i, |hR.eigenvalues i| ≤ 1) (v : ι → ℂ) :
    Spectral.nsq ((NormedSpace.exp ((24 : ℂ) • (R - 1)) -
        ∑ j ∈ range 129, (poissonWeight 24 128 j : ℂ) • R ^ j) *ᵥ v)
      ≤ (1 / 2 ^ 70) ^ 2 * Spectral.nsq v := by
  have h := nsq_exp_sub_poisson_mulVec_le hR hspec (m := 24) (by norm_num) 128 v
  simp only [Rat.cast_ofNat] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Spectral.nsq_nonneg v))
  exact pow_le_pow_left₀ (poissonError_nonneg (by norm_num) _) poissonError_24_128.le 2

/-- The column error `129 (d_n + 1) + 1`. -/
def columnError3 (n : ℕ) : ℕ := 129 * (thermalDim n + 1) + 1

/-- The Frobenius error `d_n` times the column error. -/
def frobeniusError3 (n : ℕ) : ℕ := thermalDim n * columnError3 n

open Spectral in
/-- **The column error**: `‖X_ρ - Q F e_ρ‖ ≤ 129 (d_n + 1) + 1`. The Horner recursion is within
`129 (d_n + 1)` of `Q ∑ p_j R^j e_ρ` (`hornerFloor_error_nsq`), and the Poisson polynomial is
within `2⁻⁷⁰` of `F`, which `Q = 2⁵⁵` scales to less than `1`. -/
theorem column3_error {n : ℕ} (h3 : 3 ≤ n) (h12 : n ≤ 12) (g : Fin 2) (ρ : Fin n → Fin 3) :
    nsq ((fun w ↦ (column3 n g ρ w : ℂ)) - ((thermalScale : ℝ) : ℂ) •
      (gibbsHalf (hamZ n g) 3 (3 * n / 2) *ᵥ Pi.single ρ 1)) ≤ (columnError3 n : ℝ) ^ 2 := by
  set R := thermalR n g with hRdef
  have hR := thermalR_isHermitian n g
  have hspec := Spectral.abs_eigenvalues_le_one_of_qform hR (abs_qform_thermalR_le h3 h12 g)
  set e : (Fin n → Fin 3) → ℂ := Pi.single ρ 1
  set P := ∑ j ∈ range 129, (poissonWeight 24 128 j : ℂ) • R ^ j with hP
  set Q : ℝ := (thermalScale : ℝ) with hQ
  have hH := hornerFloor_error_nsq (by norm_num) (thermalMatrix_contraction h3 h12 g)
    (sqrt_card_le_thermalDim n) ρ (c := coeff3)
    (a := fun j ↦ ((thermalScale * poissonWeight 24 128 j : ℚ) : ℝ)) 128
    (fun j _ ↦ by rw [coeff3, ← Rat.floor_cast (α := ℝ)]; exact abs_floor_sub_le_one _)
  have hpoly : (∑ j ∈ range (128 + 1),
      (((thermalScale * poissonWeight 24 128 j : ℚ) : ℝ) : ℂ) •
        (((32 : ℕ) : ℂ)⁻¹ • (thermalMatrix n g).map ((↑) : ℤ → ℂ)) ^ j) = (Q : ℂ) • P := by
    rw [hP, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, hQ, hRdef, thermalR]
    push_cast
    rfl
  rw [hpoly] at hH
  have hF := nsq_exp_sub_poisson_24_128 hR hspec e
  have he : nsq e = 1 := by
    rw [Spectral.nsq_eq_sum, Finset.sum_eq_single ρ (fun b _ hb ↦ by simp [e, hb]) (by simp)]
    simp [e]
  rw [he, mul_one] at hF
  rw [gibbsHalf_hamZ_three]
  have hsplit : (fun w ↦ (column3 n g ρ w : ℂ)) -
      (Q : ℂ) • (NormedSpace.exp ((24 : ℂ) • (R - 1)) *ᵥ e) =
      (fun i ↦ (column3 n g ρ i : ℂ) - (((Q : ℂ) • P) *ᵥ e) i) +
        (-(Q : ℂ)) • ((NormedSpace.exp ((24 : ℂ) • (R - 1)) - P) *ᵥ e) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_mulVec,
      Matrix.sub_mulVec]
    ring
  have hQ0 : 0 ≤ Q := by rw [hQ, thermalScale]; positivity
  have hQ2 : nsq ((-(Q : ℂ)) • ((NormedSpace.exp ((24 : ℂ) • (R - 1)) - P) *ᵥ e)) ≤
      (Q * (1 / 2 ^ 70)) ^ 2 := by
    rw [nsq_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hQ0, mul_pow]
    exact mul_le_mul_of_nonneg_left hF (by positivity)
  have hd0 : (0 : ℝ) ≤ thermalDim n := Nat.cast_nonneg _
  have hH' : nsq (fun i ↦ (column3 n g ρ i : ℂ) - (((Q : ℂ) • P) *ᵥ e) i) ≤
      (129 * ((thermalDim n : ℝ) + 1)) ^ 2 := by
    have h129 : ((128 : ℕ) : ℝ) + 1 = 129 := by norm_num
    rw [h129] at hH
    exact hH
  rw [hsplit]
  refine (nsq_add_le_sq (a := 129 * ((thermalDim n : ℝ) + 1)) (b := Q * (1 / 2 ^ 70))
    (by positivity) (by positivity) hH' hQ2).trans ?_
  have hQv : Q * (1 / 2 ^ 70) ≤ 1 := by rw [hQ, thermalScale]; norm_num
  rw [columnError3]
  push_cast
  gcongr

/-! ### The enclosure of the shifted trace -/

/-- The exponent `x_n = 3 n (3/2 - κ)` of the shift. -/
def thermalX3 (n : ℕ) : ℚ := 3 * n * (3 / 2 - kappa)

/-- The Taylor sum `s_n = ∑_{j ≤ 100} x_n^j / j!`. -/
def taylorS3 (n : ℕ) : ℚ := ∑ j ∈ range 101, thermalX3 n ^ j / j !

/-- The Taylor remainder bound `t_n = x_n^100 / 100!`. -/
def taylorT3 (n : ℕ) : ℚ := thermalX3 n ^ 100 / 100 !

/-- The lower endpoint `s_n max(0, r - ℰ_n)² / Q²` with `r = ⌊√W⌋`. -/
def lower3 (n W : ℕ) : ℚ :=
  taylorS3 n * max 0 ((Nat.sqrt W : ℚ) - frobeniusError3 n) ^ 2 / thermalScale ^ 2

/-- The upper endpoint `(s_n + t_n)(r + 1 + ℰ_n)² / Q²`. -/
def upper3 (n W : ℕ) : ℚ :=
  (taylorS3 n + taylorT3 n) * ((Nat.sqrt W : ℚ) + 1 + frobeniusError3 n) ^ 2 / thermalScale ^ 2

theorem thermalX3_mem {n : ℕ} (h12 : n ≤ 12) :
    0 ≤ (thermalX3 n : ℝ) ∧ (thermalX3 n : ℝ) < 15 := by
  have hn : (n : ℝ) ≤ 12 := by exact_mod_cast h12
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  simp only [thermalX3, kappa]
  push_cast
  constructor <;> nlinarith

open Spectral in
/-- **The enclosure of one shifted trace from its integer total** at `β' = 3`:
`L ≤ e^{-3κn} Z_n(3, g) ≤ U`. -/
theorem shiftedTrace3_mem {n : ℕ} (h4 : 4 ≤ n) (h12 : n ≤ 12) (g : Fin 2) {W : ℕ}
    (hW : total3 n g = W) :
    (lower3 n W : ℝ) ≤ shiftedTrace 3 kappa n (gibbsTrace (hamZ n g) 3) ∧
      shiftedTrace 3 kappa n (gibbsTrace (hamZ n g) 3) ≤ upper3 n W := by
  set a : ℝ := (kappa : ℝ) * n with ha
  set c : ℝ := 3 * n / 2 - a with hc
  have hH' : (hamZ n g + (a : ℂ) • 1).IsHermitian :=
    (hamZ_isHermitian n g).add (isHermitian_one.smul (Complex.conj_ofReal a))
  have hshift : shiftedTrace 3 kappa n (gibbsTrace (hamZ n g) 3) =
      gibbsTrace (hamZ n g + (a : ℂ) • 1) 3 := by
    rw [gibbsTrace_add_smul_one, shiftedTrace, ha, mul_assoc]
  have hhalf : gibbsHalf (hamZ n g + (a : ℂ) • 1) 3 c =
      gibbsHalf (hamZ n g) 3 (3 * n / 2) := by
    rw [gibbsHalf_add_smul_one, hc, add_sub_cancel]
  have hx : (3 : ℝ) * c = (thermalX3 n : ℝ) := by
    rw [hc, ha, thermalX3]; push_cast; ring
  obtain ⟨hx0, hx15⟩ := thermalX3_mem h12
  obtain ⟨hs, ht⟩ := exp_mem_Icc_taylor_100 hx0 hx15
  have hS : (taylorS3 n : ℝ) = ∑ j ∈ range 101, (thermalX3 n : ℝ) ^ j / j ! := by
    push_cast [taylorS3]; rfl
  have hT : (taylorT3 n : ℝ) = (thermalX3 n : ℝ) ^ 100 / (100 ! : ℝ) := by
    push_cast [taylorT3]; rfl
  have hQ : (0 : ℝ) < (thermalScale : ℝ) := by rw [thermalScale]; positivity
  have h := gibbsTrace_enclosure_of_rep hH' 3 c thermalRep
    (fun r ↦ by
      rw [hhalf]
      exact nsq_gibbsHalf_rep (wordGens n) (isColumnSymmetry_wordGens (by omega) g) thermalRep
        exists_closure_thermalRep _ _ r)
    (fun ρ w ↦ (column3 n g ρ w : ℂ)) (Q := (thermalScale : ℝ)) (E := columnError3 n)
    (ℰ := frobeniusError3 n) hQ (Nat.cast_nonneg _)
    (fun ρ _ ↦ by rw [hhalf]; exact column3_error (by omega) h12 g ρ)
    (Nat.cast_nonneg _) ?_ (W := W) (r := Nat.sqrt W) ?_ (by exact_mod_cast Nat.sqrt_le' W)
    (by exact_mod_cast Nat.lt_succ_sqrt' W) (s := (taylorS3 n : ℝ)) (t := (taylorT3 n : ℝ))
    (by rw [hx, hS]; exact hs) (by rw [hx, hS, hT]; exact ht)
  · rw [hshift]
    have hL : (lower3 n W : ℝ) = (taylorS3 n : ℝ) *
        max 0 ((Nat.sqrt W : ℝ) - (frobeniusError3 n : ℝ)) ^ 2 / (thermalScale : ℝ) ^ 2 := by
      push_cast [lower3]; rfl
    have hU : (upper3 n W : ℝ) = ((taylorS3 n : ℝ) + (taylorT3 n : ℝ)) *
        ((Nat.sqrt W : ℝ) + 1 + (frobeniusError3 n : ℝ)) ^ 2 / (thermalScale : ℝ) ^ 2 := by
      push_cast [upper3]; rfl
    rw [hL, hU]
    exact h
  · rw [card_words, frobeniusError3, Nat.cast_mul, mul_pow]
    have h3 : ((3 ^ n : ℕ) : ℝ) ≤ (thermalDim n : ℝ) ^ 2 := by
      exact_mod_cast (three_pow_lt_thermalDim_sq n).le
    exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  · simp_rw [Spectral.nsq_intCast]
    have := congrArg (Int.cast : ℤ → ℝ) hW
    rw [total3] at this
    push_cast at this ⊢
    exact this

/-! ### The table at `β' = 3` -/

/-- The lengths of the table. -/
def lengths3 : List ℕ := [4, 6]

/-- The centers of the shifted traces `e^{-3κn} Z_n(3, g)`, in units `10⁻⁶`. -/
def center3 : ℕ → Fin 2 → ℚ
  | 4, 0 => 3753211 / 10 ^ 6
  | 4, 1 => 745394 / 10 ^ 6
  | 6, 0 => 2542017 / 10 ^ 6
  | 6, 1 => 1099646 / 10 ^ 6
  | _, _ => 0

/-- The rational check: both endpoints lie within `10⁻⁵` of the centers. -/
theorem checks3 : ∀ n ∈ lengths3, ∀ g : Fin 2,
    center3 n g - 1 / 10 ^ 5 ≤ lower3 n (ringTotal3 n g) ∧
      upper3 n (ringTotal3 n g) ≤ center3 n g + 1 / 10 ^ 5 := by
  decide +kernel

/-- The totals, from the kernel runs. -/
theorem total3_eq : ∀ n ∈ lengths3, ∀ g : Fin 2, total3 n g = ringTotal3 n g := by
  intro n hn g
  simp only [lengths3, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl
  · exact total3_four g
  · exact total3_six g

/-- **The shifted traces at `β' = 3`**: `e^{-3κn} Tr e^{-3 H_n(g)}` lies within `10⁻⁵` of
`center3 n g` for the rings of the table and both twists. No hypothesis. -/
theorem shiftedTrace3_mem_center : ∀ n ∈ lengths3, ∀ g : Fin 2,
    |shiftedTrace 3 kappa n (gibbsTrace (hamZ n g) 3) - (center3 n g : ℝ)| ≤ 1 / 10 ^ 5 := by
  intro n hn g
  have hn' : 4 ≤ n ∧ n ≤ 12 := by
    simp only [lengths3, List.mem_cons, List.not_mem_nil, or_false] at hn
    omega
  obtain ⟨hl, hu⟩ := shiftedTrace3_mem hn'.1 hn'.2 g (total3_eq n hn g)
  obtain ⟨cl, cu⟩ := checks3 n hn g
  have cl' := (Rat.cast_le (K := ℝ)).2 cl
  have cu' := (Rat.cast_le (K := ℝ)).2 cu
  push_cast at cl' cu'
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- **The same for the partition functions** of the periodic and of the `P`-twisted ring. -/
theorem shiftedZ3_mem_center : ∀ n ∈ lengths3,
    |shiftedTrace 3 kappa n (partitionFunction n 3) - (center3 n 0 : ℝ)| ≤ 1 / 10 ^ 5 ∧
      |shiftedTrace 3 kappa n (twistedPartitionFunction n 3) - (center3 n 1 : ℝ)| ≤
        1 / 10 ^ 5 := by
  intro n hn
  have hne : n ≠ 1 := by
    simp only [lengths3, List.mem_cons, List.not_mem_nil, or_false] at hn
    omega
  have h0 := shiftedTrace3_mem_center n hn 0
  have h1 := shiftedTrace3_mem_center n hn 1
  rw [gibbsTrace_hamZ_zero hne] at h0
  rw [gibbsTrace_hamZ_one hne] at h1
  exact ⟨h0, h1⟩

end Leaderboard.LanePacked
