/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import CertifiedGaps.CubeChain

/-!
# Kernel-checked three-direction cube chains and direct-temperature prefix

This module layers two finite rational certificate checkers on top of
`CertifiedGaps.Spacetime.gapGT_of_cube_chain` without modifying `code/lean/`:

1. `CubeChainCertificate`: a rational list of staggered defects `(a_j, b_j, c_j)`, rate `r > 1`,
   and tail bound `ε ≤ 1/1000`, verified in the Lean kernel by `decide +kernel`.
2. `direct_temperature_prefix`: the finite face/cube/squaring prefix from
   `code/models/square_tfim/METHOD.md`, turning the two scalar seed bounds
   `P_y(4, 2, 2β) ≥ 1 - e_x` and `P_τ(4, 4, β) ≥ 1 - e_t` (with `x ↔ y` transpose symmetry)
   into staggered `SeedBounds` at side `4` and inverse temperature `2β`.
-/

open Real CertifiedGaps CertifiedGaps.Spacetime

namespace Leaderboard.TwoDim

/-! ### Rational 3D cube chain certificates -/

/-- Rational cube product `(1 - x)^4 (1 - y)^2 (1 - z)`. -/
def cubeProdQ (x y z : ℚ) : ℚ := (1 - x) ^ 4 * (1 - y) ^ 2 * (1 - z)

/-- One rational staggered update `(x, y, z) ↦ (x', y', z')`. -/
def cubeStepQ (x y z x' y' z' : ℚ) : Bool :=
  let q1 := cubeProdQ x y z
  let q2 := cubeProdQ y z x'
  let q3 := cubeProdQ z x' y'
  decide (0 < q1) && decide ((1 - q1) ^ 2 ≤ 2 * q1 ^ 2 * x') &&
  decide (0 < q2) && decide ((1 - q2) ^ 2 ≤ 2 * q2 ^ 2 * y') &&
  decide (0 < q3) && decide ((1 - q3) ^ 2 ≤ 2 * q3 ^ 2 * z')

/-- A finite rational certificate for the three-direction spacetime bootstrap. -/
structure CubeChainCertificate where
  /-- Upper bounds on the `x`-direction defects at scales `0, …, J`. -/
  a : List ℚ
  /-- Upper bounds on the `y`-direction defects at scales `0, …, J`. -/
  b : List ℚ
  /-- Upper bounds on the thermal defects at scales `0, …, J`. -/
  c : List ℚ
  /-- Certified rate `r > 1`; the gap bound is `log r / β₀`. -/
  r : ℚ
  /-- Tail defect bound `0 < ε ≤ 1/1000` at scale `J`. -/
  ε : ℚ

namespace CubeChainCertificate

/-- Number of doubling steps `J = a.length - 1`. -/
def steps (cert : CubeChainCertificate) : ℕ := cert.a.length - 1

/-- The `j`-th `x`-defect bound. -/
def aAt (cert : CubeChainCertificate) (j : ℕ) : ℚ := cert.a.getD j 0

/-- The `j`-th `y`-defect bound. -/
def bAt (cert : CubeChainCertificate) (j : ℕ) : ℚ := cert.b.getD j 0

/-- The `j`-th thermal defect bound. -/
def cAt (cert : CubeChainCertificate) (j : ℕ) : ℚ := cert.c.getD j 0

/-- Decidable check of all range, step, rate, and tail inequalities. -/
def Valid (cert : CubeChainCertificate) : Bool :=
  let J := cert.steps
  decide (cert.a.length = cert.b.length) &&
  decide (cert.b.length = cert.c.length) &&
  decide (1 ≤ cert.a.length) &&
  decide (1 < cert.r) &&
  decide (0 < cert.ε) &&
  decide (cert.ε ≤ 1 / 1000) &&
  (List.range cert.a.length).all (fun j ↦
    let aj := cert.aAt j
    let bj := cert.bAt j
    let cj := cert.cAt j
    decide (0 ≤ aj) && decide (aj < 1) &&
    decide (0 ≤ bj) && decide (bj < 1) &&
    decide (0 ≤ cj) && decide (cj < 1)) &&
  (List.range J).all (fun j ↦
    let qj := cubeProdQ (cert.aAt j) (cert.bAt j) (cert.cAt j)
    cubeStepQ (cert.aAt j) (cert.bAt j) (cert.cAt j)
      (cert.aAt (j + 1)) (cert.bAt (j + 1)) (cert.cAt (j + 1)) &&
    decide (cert.r ^ 2 ^ j * (1 - qj) < qj)) &&
  decide (cert.aAt J ≤ cert.ε) &&
  decide (cert.bAt J ≤ cert.ε) &&
  decide (cert.cAt J ≤ cert.ε) &&
  decide (cert.r ^ 2 ^ J * (25 * cert.ε) ≤ 1)

private theorem cubeProdQ_cast (x y z : ℚ) :
    (cubeProdQ x y z : ℝ) = cubeProduct (x : ℝ) (y : ℝ) (z : ℝ) := by
  simp [cubeProdQ, cubeProduct]

private theorem squaringDefect_of_mul_le {q x' : ℚ} (hq : 0 < q)
    (hle : (1 - q) ^ 2 ≤ 2 * q ^ 2 * x') :
    squaringDefect (1 - (q : ℝ)) ≤ (x' : ℝ) := by
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hler : (1 - (q : ℝ)) ^ 2 ≤ 2 * (q : ℝ) ^ 2 * (x' : ℝ) := by exact_mod_cast hle
  rw [squaringDefect, sub_sub_cancel, div_le_iff₀ (by positivity)]
  linarith

private theorem cubeStep_of_cubeStepQ {x y z x' y' z' : ℚ}
    (h : cubeStepQ x y z x' y' z' = true) :
    CubeStep (x : ℝ) (y : ℝ) (z : ℝ) (x' : ℝ) (y' : ℝ) (z' : ℝ) := by
  simp only [cubeStepQ, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hq1, hs1⟩, hq2⟩, hs2⟩, hq3⟩, hs3⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← cubeProdQ_cast]; exact_mod_cast hq1
  · rw [← cubeProdQ_cast]; exact squaringDefect_of_mul_le hq1 hs1
  · rw [← cubeProdQ_cast]; exact_mod_cast hq2
  · rw [← cubeProdQ_cast]; exact squaringDefect_of_mul_le hq2 hs2
  · rw [← cubeProdQ_cast]; exact_mod_cast hq3
  · rw [← cubeProdQ_cast]; exact squaringDefect_of_mul_le hq3 hs3

/-- Extract all real-valued hypotheses of `Spacetime.gapGT_of_cube_chain` from a kernel-checked
`CubeChainCertificate`. -/
theorem gapGT_of_valid {ι : ℕ → Type*} [∀ L, Fintype (ι L)] [∀ L, Nonempty (ι L)]
    (D : CubeData) (E : (L : ℕ) → ι L → ℝ) {n₀ : ℕ} (hn₀ : 0 < n₀) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hW : WindowInput D E n₀ β₀) (cert : CubeChainCertificate) (hv : cert.Valid = true)
    (hseed : SeedBounds D (cert.aAt 0 : ℝ) (cert.bAt 0 : ℝ) (cert.cAt 0 : ℝ) 0 0 0)
    {L : ℕ} (hL : n₀ ≤ L) (hLe : Even L) :
    GapGT (E L) (Real.log (cert.r : ℝ) / β₀) := by
  simp only [Valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hv
  rcases hv with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hlen⟩, hr1⟩, hε0⟩, hε1⟩, hrange⟩, hstep⟩, haJ⟩, hbJ⟩, hcJ⟩, htail⟩
  have hsteps : cert.steps < cert.a.length := by simp only [steps]; omega
  refine gapGT_of_cube_chain D E hn₀ hβ₀ hW
    (fun j ↦ (cert.aAt j : ℝ)) (fun j ↦ (cert.bAt j : ℝ)) (fun j ↦ (cert.cAt j : ℝ))
    cert.steps (r := (cert.r : ℝ)) (ε := (cert.ε : ℝ)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hseed hL hLe
  · exact_mod_cast (show (0 : ℚ) < cert.r by linarith)
  · intro j hj
    have hlt : j < cert.a.length := by omega
    have hr := hrange j hlt
    exact ⟨by exact_mod_cast hr.1.1.1.1.2.le, by exact_mod_cast hr.1.1.2.le,
      by exact_mod_cast hr.2.le⟩
  · intro j hj
    exact cubeStep_of_cubeStepQ (hstep j hj).1
  · intro j hj
    have hq := (hstep j hj).2
    rw [← cubeProdQ_cast]
    exact_mod_cast hq
  · exact_mod_cast hε0
  · have h : (cert.ε : ℝ) ≤ ((1 / 1000 : ℚ) : ℝ) := by exact_mod_cast hε1
    norm_num at h; exact h
  · exact ⟨by exact_mod_cast haJ, by exact_mod_cast hbJ, by exact_mod_cast hcJ⟩
  · have h : (cert.r : ℝ) ^ 2 ^ cert.steps * (25 * (cert.ε : ℝ)) ≤ ((1 : ℚ) : ℝ) := by
      exact_mod_cast htail
    simpa using h

end CubeChainCertificate

/-! ### Direct-temperature prefix -/

/-- Rational check of the direct-temperature prefix equations
`a ≥ f(ex)`, `b ≥ f(1 - (1 - ex)^2 (1 - a))`, `c ≥ f(1 - (1 - et)^4 (1 - a)^2 (1 - b))`. -/
def directPrefixOk (ex et a b c : ℚ) : Bool :=
  let px := 1 - ex
  let pt := 1 - et
  let qb := px ^ 2 * (1 - a)
  let qc := pt ^ 4 * (1 - a) ^ 2 * (1 - b)
  decide (0 ≤ ex) && decide (ex < 1) &&
  decide (0 ≤ et) && decide (et < 1) &&
  decide (0 ≤ a) && decide (a < 1) &&
  decide (0 ≤ b) && decide (b < 1) &&
  decide (ex ^ 2 ≤ 2 * px ^ 2 * a) &&
  decide (0 < qb) && decide ((1 - qb) ^ 2 ≤ 2 * qb ^ 2 * b) &&
  decide (0 < qc) && decide ((1 - qc) ^ 2 ≤ 2 * qc ^ 2 * c)

/-- **Face identity.** For any `CubeData`, `py(x+1, y, t) ≥ py(x, y, t)^2 * px(x, y+1, t)`. -/
theorem py_step_x_ge (D : CubeData) (x y t : ℕ) :
    py D.Z x y t ^ 2 * px D.Z x (y + 1) t ≤ py D.Z (x + 1) y t := by
  have heq : py D.Z x y t ^ 2 * px D.Z x (y + 1) t =
      px D.Z x y t ^ 2 * py D.Z (x + 1) y t := by
    unfold px py
    field_simp [(D.positive x y t).ne', (D.positive (x + 1) y t).ne',
      (D.positive x (y + 1) t).ne']
  rw [heq]
  exact mul_le_of_le_one_left (py_pos D _ _ _).le
    (pow_le_one₀ (px_pos D _ _ _).le (D.x_le _ _ _))

/-- **Direct-temperature prefix (`square_tfim/METHOD.md`).** Given transpose-symmetric side-2
`CubeData` `D` (where `(x, y, t) = (1, 0, 1)` is `(4, 2, 2β)` and `(1, 1, 0)` is `(4, 4, β)`),
the two scalar seed bounds `py(1, 0, 1) ≥ 1 - ex` and `pt(1, 1, 0) ≥ 1 - et` produce staggered
`SeedBounds (D.shift 1) a b c 0 0 0` at side `4` and inverse temperature `2β`. -/
theorem direct_temperature_prefix (D : CubeData)
    (htrans : ∀ x y t, D.Z x y t = D.Z y x t)
    {ex et a b c : ℚ} (hok : directPrefixOk ex et a b c = true)
    (hux : 1 - (ex : ℝ) ≤ py D.Z 1 0 1)
    (hut : 1 - (et : ℝ) ≤ pt D.Z 1 1 0) :
    SeedBounds (D.shift 1) (a : ℝ) (b : ℝ) (c : ℝ) 0 0 0 := by
  simp only [directPrefixOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hex0, hex1⟩, het0⟩, het1⟩, ha0⟩, ha1⟩, hb0⟩, hb1⟩, hsa⟩, hqb⟩, hsb⟩, hqc⟩, hsc⟩
  have hpx011 : px D.Z 0 1 1 = py D.Z 1 0 1 := by
    simp only [px, py, htrans 1 1 1, htrans 0 1 1]
  have ha_sq : squaringDefect (ex : ℝ) ≤ (a : ℝ) := by
    have h1 : (0 : ℝ) < 1 - (ex : ℝ) := by exact_mod_cast sub_pos.mpr hex1
    have h2 : (ex : ℝ) ^ 2 ≤ 2 * (1 - (ex : ℝ)) ^ 2 * (a : ℝ) := by exact_mod_cast hsa
    rw [squaringDefect, div_le_iff₀ (by positivity)]
    linarith
  have h1a : 1 - (a : ℝ) ≤ px D.Z 1 1 1 := by
    have hd : 1 - px D.Z 0 1 1 ≤ (ex : ℝ) := by linarith [hpx011]
    have hsq := (D.x_square 0 1 1).trans
      ((squaringDefect_mono (sub_nonneg.mpr (D.x_le 0 1 1)) hd
        (by exact_mod_cast hex1)).trans ha_sq)
    linarith
  have hqb_r : (0 : ℝ) < (1 - (ex : ℝ)) ^ 2 * (1 - (a : ℝ)) := by exact_mod_cast hqb
  have hb_sq : squaringDefect (1 - (1 - (ex : ℝ)) ^ 2 * (1 - (a : ℝ))) ≤ (b : ℝ) := by
    have h2 : (1 - (1 - (ex : ℝ)) ^ 2 * (1 - (a : ℝ))) ^ 2 ≤
        2 * ((1 - (ex : ℝ)) ^ 2 * (1 - (a : ℝ))) ^ 2 * (b : ℝ) := by exact_mod_cast hsb
    rw [squaringDefect, sub_sub_cancel, div_le_iff₀ (by positivity)]
    linarith
  have h1b : 1 - (b : ℝ) ≤ py D.Z 2 1 1 := by
    have hface := py_step_x_ge D 1 0 1
    have hprod : (1 - (ex : ℝ)) ^ 2 * (1 - (a : ℝ)) ≤ py D.Z 2 0 1 := by
      refine (mul_le_mul (pow_le_pow_left₀ (by exact_mod_cast sub_nonneg.mpr hex1.le) hux 2)
        h1a (by exact_mod_cast sub_nonneg.mpr ha1.le) (sq_nonneg _)).trans hface
    have hd : 1 - py D.Z 2 0 1 ≤ 1 - (1 - (ex : ℝ)) ^ 2 * (1 - (a : ℝ)) := by linarith
    have hsq := (D.y_square 2 0 1).trans
      ((squaringDefect_mono (sub_nonneg.mpr (D.y_le 2 0 1)) hd (by linarith)).trans hb_sq)
    linarith
  have hqc_r : (0 : ℝ) < (1 - (et : ℝ)) ^ 4 * (1 - (a : ℝ)) ^ 2 * (1 - (b : ℝ)) := by
    exact_mod_cast hqc
  have hc_sq : squaringDefect (1 - (1 - (et : ℝ)) ^ 4 * (1 - (a : ℝ)) ^ 2 * (1 - (b : ℝ))) ≤
      (c : ℝ) := by
    have h2 : (1 - (1 - (et : ℝ)) ^ 4 * (1 - (a : ℝ)) ^ 2 * (1 - (b : ℝ))) ^ 2 ≤
        2 * ((1 - (et : ℝ)) ^ 4 * (1 - (a : ℝ)) ^ 2 * (1 - (b : ℝ))) ^ 2 * (c : ℝ) := by
      exact_mod_cast hsc
    rw [squaringDefect, sub_sub_cancel, div_le_iff₀ (by positivity)]
    linarith
  have h1c : 1 - (c : ℝ) ≤ pt D.Z 2 2 1 := by
    have hcube := cube_le_x_last D.rotate.rotate 0 1 1
    have hcube' : pt D.Z 1 1 0 ^ 4 * px D.Z 1 1 1 ^ 2 * py D.Z 2 1 1 ≤ pt D.Z 2 2 0 := by
      simpa [cube, CubeData.rotate, px, py, pt] using hcube
    have hprod : (1 - (et : ℝ)) ^ 4 * (1 - (a : ℝ)) ^ 2 * (1 - (b : ℝ)) ≤ pt D.Z 2 2 0 := by
      refine (mul_le_mul
        (mul_le_mul (pow_le_pow_left₀ (by exact_mod_cast sub_nonneg.mpr het1.le) hut 4)
          (pow_le_pow_left₀ (by exact_mod_cast sub_nonneg.mpr ha1.le) h1a 2) (sq_nonneg _)
          (pow_nonneg (pt_pos D 1 1 0).le 4))
        h1b (by exact_mod_cast sub_nonneg.mpr hb1.le)
        (mul_nonneg (pow_nonneg (pt_pos D 1 1 0).le 4) (sq_nonneg _))).trans hcube'
    have hd : 1 - pt D.Z 2 2 0 ≤
        1 - (1 - (et : ℝ)) ^ 4 * (1 - (a : ℝ)) ^ 2 * (1 - (b : ℝ)) := by linarith
    have hsq := (D.t_square 2 2 0).trans
      ((squaringDefect_mono (sub_nonneg.mpr (D.t_le 2 2 0)) hd (by linarith)).trans hc_sq)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · simpa [CubeData.shift, px] using h1a
  · simpa [CubeData.shift, py] using h1b
  · simpa [CubeData.shift, pt] using h1c

end Leaderboard.TwoDim
