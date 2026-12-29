/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import Leaderboard.TwoDim.SquareTFIMBounds42
import Leaderboard.TwoDim.SquareTFIMBounds44

/-!
# Unconditional 2+1D Lean 4 spectral gap theorems for the square-lattice TFIM

This module proves the first **unconditional** 2+1D spectral gap theorems in Lean 4 for the
physical square-lattice transverse-field Ising model `physHam g L L` on every even `L × L` torus
(`L ≥ 4`), with **zero seed hypotheses** and **zero matrix squaring**, covering the entire
infinite high-field ray `g ∈ [19, ∞)` (including the benchmark points `g = 20` and `g = 24`):

* `unconditional_ge_19`: `∀ g ≥ 19`, `Δ_{L,L}(g) > (log (10459 / 10000) / 10) * g`
* `unconditional_ge_20`: `∀ g ≥ 20`, `Δ_{L,L}(g) > (log (12847 / 6250) / 10) * g`
* `unconditional_ge_24`: `∀ g ≥ 24`, `Δ_{L,L}(g) > (log (157893 / 25000) / 9) * g`
* `unconditional_ge_30`: `∀ g ≥ 30`, `Δ_{L,L}(g) > (log (1000213 / 50000) / 9) * g`
* `unconditional_ge_40`: `∀ g ≥ 40`, `Δ_{L,L}(g) > (log (6485951 / 100000) / 9) * g`
-/

open CertifiedGaps Leaderboard.TwoDim Leaderboard.TwoDim.SquareTFIM
  Leaderboard.TwoDim.SquareTFIMBounds

set_option Elab.async false

namespace Leaderboard.TwoDim.SquareTFIMUnconditional

/-- Rational parameter bundle certifying a uniform 2+1D spectral gap on the ray `[g₀, ∞)`
at inverse temperature `β(g) = α / (2 g)`. -/
structure RayParams where
  /-- Left endpoint of the high-field ray `g ≥ g₀`. -/
  g₀ : ℚ
  /-- Dimensionless temperature scale `α = 2 g β`. -/
  α : ℚ
  /-- `4 × 2` Cauchy–Schwarz weight between `E₁₂` and `k = 2 \ E₁₂`. -/
  γ₄₂_₂ : ℚ
  /-- `4 × 2` Cauchy–Schwarz weight between `E₁₂` and `k = 4`. -/
  γ₄₂_₄ : ℚ
  /-- `4 × 2` Cauchy–Schwarz weight between `k = 1` and `k = 3`. -/
  η₄₂ : ℚ
  /-- `4 × 4` Cauchy–Schwarz weight between `E₃₂` and `k = 2 \ E₃₂`. -/
  γ₄₄_₂ : ℚ
  /-- `4 × 4` Cauchy–Schwarz weight between `E₃₂` and `k = 4`. -/
  γ₄₄_₄ : ℚ
  /-- `4 × 4` Cauchy–Schwarz weight between `k = 1` and `k = 3`. -/
  η₄₄ : ℚ
  /-- Certified spatial defect upper bound `ex` uniform on `[g₀, ∞)`. -/
  ex : ℚ
  /-- Certified thermal defect upper bound `et` uniform on `[g₀, ∞)`. -/
  et : ℚ

/-- Decidable rational verification of all positivity, excitation-gap, and purity bounds at `g₀`. -/
def RayParams.Ok (p : RayParams) : Bool :=
  let s42 := 6 * p.γ₄₂_₂ + 10 * p.γ₄₂_₄
  let s44 := 6 * p.γ₄₄_₂ + 25 * p.γ₄₄_₄
  let d42 := 24 / (4 * p.g₀ - s42)
  let d44 := 32 / (4 * p.g₀ - s44)
  let e44 := 8 * p.g₀ / (p.g₀ ^ 2 + 2)
  let s2 := p.α / p.g₀
  let s1 := p.α / (2 * p.g₀)
  let g12 := 4 * p.g₀ - s42
  let g1  := 2 * p.g₀ - 4 - 12 * p.η₄₂
  let g2o := 4 * p.g₀ - 6 / p.γ₄₂_₂ - 10
  let g3  := 6 * p.g₀ - 3 / p.η₄₂ - 13
  let g4  := 8 * p.g₀ - 6 / p.γ₄₂_₄ - 10
  let g5  := 10 * p.g₀ - 16
  let h32 := 4 * p.g₀ - s44
  let h1  := 2 * p.g₀ - 4 - 28 * p.η₄₄
  let h2o := 4 * p.g₀ - 8 / p.γ₄₄_₂ - 24
  let h3  := 6 * p.g₀ - 3 / p.η₄₄ - 29
  let h4  := 8 * p.g₀ - 6 / p.γ₄₄_₄ - 26
  let h5  := 10 * p.g₀ - 32
  let h6  := 12 * p.g₀ - 32
  let h7  := 14 * p.g₀ - 32
  let R42 := 12 * invExpSumQ 14 (s2 * g12) + 8 * invExpSumQ 14 (s2 * g1) +
    16 * invExpSumQ 14 (s2 * g2o) + 56 * invExpSumQ 14 (s2 * g3) +
    70 * invExpSumQ 14 (s2 * g4) + 93 * invExpSumQ 14 (s2 * g5)
  let R44 := 32 * invExpSumQ 14 (s1 * h32) + 16 * invExpSumQ 14 (s1 * h1) +
    88 * invExpSumQ 14 (s1 * h2o) + 560 * invExpSumQ 14 (s1 * h3) +
    1820 * invExpSumQ 14 (s1 * h4) + 4368 * invExpSumQ 14 (s1 * h5) +
    8008 * invExpSumQ 14 (s1 * h6) + 50643 * invExpSumQ 14 (s1 * h7)
  let dx := s2 * (2 * d42 - e44)
  let dt := s2 * (d44 - e44)
  decide (0 < p.g₀) && decide (0 < p.α) &&
  decide (0 < p.γ₄₂_₂) && decide (p.γ₄₂_₂ ≤ 1) &&
  decide (0 < p.γ₄₂_₄) && decide (p.γ₄₂_₄ ≤ 1) &&
  decide (0 < p.η₄₂) && decide (p.η₄₂ ≤ 1) &&
  decide (0 < p.γ₄₄_₂) && decide (p.γ₄₄_₂ ≤ 1) &&
  decide (0 < p.γ₄₄_₄) && decide (p.γ₄₄_₄ ≤ 1) &&
  decide (0 < p.η₄₄) && decide (p.η₄₄ ≤ 1) &&
  decide (0 < g12) && decide (0 < g1) && decide (0 < g2o) &&
  decide (0 < g3) && decide (0 < g4) && decide (0 < g5) &&
  decide (0 < h32) && decide (0 < h1) && decide (0 < h2o) &&
  decide (0 < h3) && decide (0 < h4) && decide (0 < h5) &&
  decide (0 < h6) && decide (0 < h7) &&
  decide (0 ≤ dx) && decide (dx ≤ 1) && decide (0 ≤ dt) && decide (dt ≤ 1) &&
  decide (0 ≤ 1 - p.ex) && decide (0 ≤ 1 - p.et) &&
  decide ((1 - p.ex) * (1 + R42) ^ 2 ≤ 1 - dx + dx ^ 2 / 2 - dx ^ 3 / 6) &&
  decide ((1 - p.et) * (1 + R44) ^ 2 ≤ 1 - dt + dt ^ 2 / 2 - dt ^ 3 / 6)

private theorem inv_gap_mono {g₀ g c K : ℝ} (hg₀ : 0 < g₀) (hle : g₀ ≤ g) (hK : 0 ≤ K) :
    (c * g₀ - K) / g₀ ≤ (c * g - K) / g := by
  have hg : 0 < g := hg₀.trans_le hle
  rw [sub_div, sub_div, mul_div_cancel_right₀ c hg₀.ne', mul_div_cancel_right₀ c hg.ne']
  have : K / g ≤ K / g₀ := div_le_div_of_nonneg_left hK hg₀ hle
  linarith

private theorem exp_gap_le_at_g0 {g₀ g α c K : ℝ} {q : ℚ}
    (hg₀ : 0 < g₀) (hle : g₀ ≤ g) (hα : 0 < α) (hK : 0 ≤ K)
    (hq : (q : ℝ) = (α / g₀) * (c * g₀ - K)) (hq0 : 0 ≤ q) :
    Real.exp (-((α / g) * (c * g - K))) ≤ (invExpSumQ 14 q : ℝ) := by
  have h1 : (q : ℝ) ≤ (α / g) * (c * g - K) := by
    rw [hq, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (inv_gap_mono hg₀ hle hK) hα.le
  exact (Real.exp_le_exp.2 (neg_le_neg h1)).trans (exp_neg_le_invExpSumQ 14 hq0)

private theorem diff_x_mono {g₀ g s : ℝ} (hg₀ : 0 < g₀) (hle : g₀ ≤ g) (hs : 0 ≤ s)
    (hden0 : 0 < 4 * g₀ - s) :
    (1 / g) * (2 * (24 / (4 * g - s)) - 8 * g / (g ^ 2 + 2)) ≤
      (1 / g₀) * (2 * (24 / (4 * g₀ - s)) - 8 * g₀ / (g₀ ^ 2 + 2)) := by
  have hg : 0 < g := hg₀.trans_le hle
  have hden : 0 < 4 * g - s := by linarith
  have hrew : ∀ x : ℝ, 0 < x → 0 < 4 * x - s →
      (1 / x) * (2 * (24 / (4 * x - s)) - 8 * x / (x ^ 2 + 2)) =
        (16 + 8 * s / x + 96 / x ^ 2) / ((4 - s / x) * (x ^ 2 + 2)) := fun x hx hdx ↦ by
    have hx' : x ≠ 0 := hx.ne'
    have hdx' : 4 * x - s ≠ 0 := hdx.ne'
    have h4x : x * 4 - s ≠ 0 := by linarith
    have h4 : 4 - s / x ≠ 0 := by
      have : 0 < 4 - s / x := by
        rw [sub_pos, div_lt_iff₀ hx]; linarith
      exact this.ne'
    have hx2 : x ^ 2 + 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [hrew g hg hden, hrew g₀ hg₀ hden0]
  have hnum : 16 + 8 * s / g + 96 / g ^ 2 ≤ 16 + 8 * s / g₀ + 96 / g₀ ^ 2 := by
    have h1 : 8 * s / g ≤ 8 * s / g₀ := div_le_div_of_nonneg_left (by positivity) hg₀ hle
    have h2 : 96 / g ^ 2 ≤ 96 / g₀ ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hg₀) (pow_le_pow_left₀ hg₀.le hle 2)
    linarith
  have hden1 : 0 < 4 - s / g₀ := by rw [sub_pos, div_lt_iff₀ hg₀]; linarith
  have hden2 : 4 - s / g₀ ≤ 4 - s / g := by
    have : s / g ≤ s / g₀ := div_le_div_of_nonneg_left hs hg₀ hle
    linarith
  have hden3 : g₀ ^ 2 + 2 ≤ g ^ 2 + 2 := by nlinarith only [hg₀, hle]
  have hden_le : (4 - s / g₀) * (g₀ ^ 2 + 2) ≤ (4 - s / g) * (g ^ 2 + 2) :=
    mul_le_mul hden2 hden3 (by positivity) (by linarith)
  exact div_le_div₀ (by positivity) hnum (by positivity) hden_le

private theorem diff_t_mono {g₀ g s : ℝ} (hg₀ : 0 < g₀) (hle : g₀ ≤ g) (hs : 0 ≤ s)
    (hden0 : 0 < 4 * g₀ - s) :
    (1 / g) * (32 / (4 * g - s) - 8 * g / (g ^ 2 + 2)) ≤
      (1 / g₀) * (32 / (4 * g₀ - s) - 8 * g₀ / (g₀ ^ 2 + 2)) := by
  have hg : 0 < g := hg₀.trans_le hle
  have hden : 0 < 4 * g - s := by linarith
  have hrew : ∀ x : ℝ, 0 < x → 0 < 4 * x - s →
      (1 / x) * (32 / (4 * x - s) - 8 * x / (x ^ 2 + 2)) =
        (8 * s / x + 64 / x ^ 2) / ((4 - s / x) * (x ^ 2 + 2)) := fun x hx hdx ↦ by
    have hx' : x ≠ 0 := hx.ne'
    have hdx' : 4 * x - s ≠ 0 := hdx.ne'
    have h4x : x * 4 - s ≠ 0 := by linarith
    have h4 : 4 - s / x ≠ 0 := by
      have : 0 < 4 - s / x := by
        rw [sub_pos, div_lt_iff₀ hx]; linarith
      exact this.ne'
    have hx2 : x ^ 2 + 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [hrew g hg hden, hrew g₀ hg₀ hden0]
  have hnum : 8 * s / g + 64 / g ^ 2 ≤ 8 * s / g₀ + 64 / g₀ ^ 2 := by
    have h1 : 8 * s / g ≤ 8 * s / g₀ := div_le_div_of_nonneg_left (by positivity) hg₀ hle
    have h2 : 64 / g ^ 2 ≤ 64 / g₀ ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hg₀) (pow_le_pow_left₀ hg₀.le hle 2)
    linarith
  have hden1 : 0 < 4 - s / g₀ := by rw [sub_pos, div_lt_iff₀ hg₀]; linarith
  have hden2 : 4 - s / g₀ ≤ 4 - s / g := by
    have : s / g ≤ s / g₀ := div_le_div_of_nonneg_left hs hg₀ hle
    linarith
  have hden3 : g₀ ^ 2 + 2 ≤ g ^ 2 + 2 := by nlinarith only [hg₀, hle]
  have hden_le : (4 - s / g₀) * (g₀ ^ 2 + 2) ≤ (4 - s / g) * (g ^ 2 + 2) :=
    mul_le_mul hden2 hden3 (by positivity) (by linarith)
  exact div_le_div₀ (by positivity) hnum (by positivity) hden_le

/-- **Master unconditional 2+1D ray theorem.**
From a kernel-checked `RayParams` and `CubeChainCertificate`, every coupling `g ≥ p.g₀` and
every even square torus `L × L` (`L ≥ 4`) satisfies
`Δ_{L,L}(g) > (Real.log cert.r / p.α) * g`. -/
theorem unconditional_ray (p : RayParams) (cert : CubeChainCertificate)
    (hok : p.Ok = true)
    (hpre : directPrefixOk p.ex p.et (cert.aAt 0) (cert.bAt 0) (cert.cAt 0) = true)
    (hv : cert.Valid = true)
    {g : ℝ} (hg : (p.g₀ : ℝ) ≤ g) {L : ℕ} (hL : 4 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum g L) (Real.log (cert.r : ℝ) / (p.α : ℝ) * g) := by
  simp only [RayParams.Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg₀q, hαq⟩, hg42_2⟩, hg42_21⟩, hg42_4⟩, hg42_41⟩,
      he42⟩, he421⟩, hg44_2⟩, hg44_21⟩, hg44_4⟩, hg44_41⟩, he44⟩, he441⟩,
      hg12q⟩, hg1q⟩, hg2oq⟩, hg3q⟩, hg4q⟩, hg5q⟩,
      hh32q⟩, hh1q⟩, hh2oq⟩, hh3q⟩, hh4q⟩, hh5q⟩, hh6q⟩, hh7q⟩,
      hdxq⟩, hdx1q⟩, hdtq⟩, hdt1q⟩, -⟩, -⟩, hpxq⟩, hptq⟩
  have hg₀ : (0 : ℝ) < (p.g₀ : ℝ) := by exact_mod_cast hg₀q
  have hα : (0 : ℝ) < (p.α : ℝ) := by exact_mod_cast hαq
  have hg_pos : 0 < g := hg₀.trans_le hg
  set β : ℝ := (p.α : ℝ) / (2 * g)
  have hβ : 0 < β := by positivity
  have h2β : 2 * β = (p.α : ℝ) / g := by simp only [β]; field_simp [hg_pos.ne']
  have hc_g42_2 : (0 : ℝ) < (p.γ₄₂_₂ : ℝ) := by exact_mod_cast hg42_2
  have hc_g42_21 : (p.γ₄₂_₂ : ℝ) ≤ 1 := by exact_mod_cast hg42_21
  have hc_g42_4 : (0 : ℝ) < (p.γ₄₂_₄ : ℝ) := by exact_mod_cast hg42_4
  have hc_g42_41 : (p.γ₄₂_₄ : ℝ) ≤ 1 := by exact_mod_cast hg42_41
  have hc_e42 : (0 : ℝ) < (p.η₄₂ : ℝ) := by exact_mod_cast he42
  have hc_e421 : (p.η₄₂ : ℝ) ≤ 1 := by exact_mod_cast he421
  have hc_g44_2 : (0 : ℝ) < (p.γ₄₄_₂ : ℝ) := by exact_mod_cast hg44_2
  have hc_g44_21 : (p.γ₄₄_₂ : ℝ) ≤ 1 := by exact_mod_cast hg44_21
  have hc_g44_4 : (0 : ℝ) < (p.γ₄₄_₄ : ℝ) := by exact_mod_cast hg44_4
  have hc_g44_41 : (p.γ₄₄_₄ : ℝ) ≤ 1 := by exact_mod_cast hg44_41
  have hc_e44 : (0 : ℝ) < (p.η₄₄ : ℝ) := by exact_mod_cast he44
  have hc_e441 : (p.η₄₄ : ℝ) ≤ 1 := by exact_mod_cast he441
  have hZ44_lb := Z_44_ge_of_trial hg_pos (by positivity : 0 ≤ 2 * β)
  -- Upper bound on Z(4, 2, 2β)
  set s42 : ℝ := 6 * (p.γ₄₂_₂ : ℝ) + 10 * (p.γ₄₂_₄ : ℝ)
  set d42 : ℝ := 24 / (4 * g - s42)
  have hg12_0 : 0 < 4 * (p.g₀ : ℝ) - s42 := by simp only [s42]; exact_mod_cast hg12q
  have hg1_0 : 0 < 2 * (p.g₀ : ℝ) - 4 - 12 * (p.η₄₂ : ℝ) := by exact_mod_cast hg1q
  have hg2o_0 : 0 < 4 * (p.g₀ : ℝ) - 6 / (p.γ₄₂_₂ : ℝ) - 10 := by exact_mod_cast hg2oq
  have hg3_0 : 0 < 6 * (p.g₀ : ℝ) - 3 / (p.η₄₂ : ℝ) - 13 := by exact_mod_cast hg3q
  have hg4_0 : 0 < 8 * (p.g₀ : ℝ) - 6 / (p.γ₄₂_₄ : ℝ) - 10 := by exact_mod_cast hg4q
  have hg5_0 : 0 < 10 * (p.g₀ : ℝ) - 16 := by exact_mod_cast hg5q
  have hZ42_ub := Z_42_le_analytic (g := g) (β := 2 * β) hg_pos (by positivity)
    hc_g42_2 hc_g42_21 hc_g42_4 hc_g42_41 hc_e42 hc_e421
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  let s42q : ℚ := 6 * p.γ₄₂_₂ + 10 * p.γ₄₂_₄
  let s2q : ℚ := p.α / p.g₀
  let R42q : ℚ :=
    12 * invExpSumQ 14 (s2q * (4 * p.g₀ - s42q)) +
    8 * invExpSumQ 14 (s2q * (2 * p.g₀ - 4 - 12 * p.η₄₂)) +
    16 * invExpSumQ 14 (s2q * (4 * p.g₀ - 6 / p.γ₄₂_₂ - 10)) +
    56 * invExpSumQ 14 (s2q * (6 * p.g₀ - 3 / p.η₄₂ - 13)) +
    70 * invExpSumQ 14 (s2q * (8 * p.g₀ - 6 / p.γ₄₂_₄ - 10)) +
    93 * invExpSumQ 14 (s2q * (10 * p.g₀ - 16))
  have hR42_le :
      12 * Real.exp (-(2 * β * (4 * g - s42))) +
      8 * Real.exp (-(2 * β * (2 * g - 4 - 12 * (p.η₄₂ : ℝ)))) +
      16 * Real.exp (-(2 * β * (4 * g - 6 / (p.γ₄₂_₂ : ℝ) - 10))) +
      56 * Real.exp (-(2 * β * (6 * g - 3 / (p.η₄₂ : ℝ) - 13))) +
      70 * Real.exp (-(2 * β * (8 * g - 6 / (p.γ₄₂_₄ : ℝ) - 10))) +
      93 * Real.exp (-(2 * β * (10 * g - 16))) ≤ (R42q : ℝ) := by
    rw [h2β]
    have e1 := exp_gap_le_at_g0 (c := 4) (K := s42) (q := s2q * (4 * p.g₀ - s42q))
      hg₀ hg hα (by positivity) (by push_cast [s2q, s42q, s42]; ring)
      (mul_nonneg (div_nonneg hαq.le hg₀q.le) hg12q.le)
    have e2 := exp_gap_le_at_g0 (c := 2) (K := 4 + 12 * (p.η₄₂ : ℝ))
      (q := s2q * (2 * p.g₀ - 4 - 12 * p.η₄₂))
      hg₀ hg hα (by positivity) (by push_cast [s2q]; ring)
      (mul_nonneg (div_nonneg hαq.le hg₀q.le) hg1q.le)
    have e3 := exp_gap_le_at_g0 (c := 4) (K := 6 / (p.γ₄₂_₂ : ℝ) + 10)
      (q := s2q * (4 * p.g₀ - 6 / p.γ₄₂_₂ - 10))
      hg₀ hg hα (by positivity) (by push_cast [s2q]; ring)
      (mul_nonneg (div_nonneg hαq.le hg₀q.le) hg2oq.le)
    have e4 := exp_gap_le_at_g0 (c := 6) (K := 3 / (p.η₄₂ : ℝ) + 13)
      (q := s2q * (6 * p.g₀ - 3 / p.η₄₂ - 13))
      hg₀ hg hα (by positivity) (by push_cast [s2q]; ring)
      (mul_nonneg (div_nonneg hαq.le hg₀q.le) hg3q.le)
    have e5 := exp_gap_le_at_g0 (c := 8) (K := 6 / (p.γ₄₂_₄ : ℝ) + 10)
      (q := s2q * (8 * p.g₀ - 6 / p.γ₄₂_₄ - 10))
      hg₀ hg hα (by positivity) (by push_cast [s2q]; ring)
      (mul_nonneg (div_nonneg hαq.le hg₀q.le) hg4q.le)
    have e6 := exp_gap_le_at_g0 (c := 10) (K := 16)
      (q := s2q * (10 * p.g₀ - 16))
      hg₀ hg hα (by norm_num) (by push_cast [s2q]; ring)
      (mul_nonneg (div_nonneg hαq.le hg₀q.le) hg5q.le)
    simp only [R42q, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
    have r2 : 2 * g - 4 - 12 * (p.η₄₂ : ℝ) = 2 * g - (4 + 12 * (p.η₄₂ : ℝ)) := by ring
    have r3 : 4 * g - 6 / (p.γ₄₂_₂ : ℝ) - 10 = 4 * g - (6 / (p.γ₄₂_₂ : ℝ) + 10) := by ring
    have r4 : 6 * g - 3 / (p.η₄₂ : ℝ) - 13 = 6 * g - (3 / (p.η₄₂ : ℝ) + 13) := by ring
    have r5 : 8 * g - 6 / (p.γ₄₂_₄ : ℝ) - 10 = 8 * g - (6 / (p.γ₄₂_₄ : ℝ) + 10) := by ring
    rw [r2, r3, r4, r5]
    linarith
  have hZ42_ub' : Z g 4 2 (2 * β) ≤ Real.exp (2 * β * (8 * g + d42)) * (1 + (R42q : ℝ)) := by
    refine hZ42_ub.trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hR42_pos : 0 < 1 + (R42q : ℝ) := by
    have : 0 ≤ 12 * Real.exp (-(2 * β * (4 * g - s42))) +
        8 * Real.exp (-(2 * β * (2 * g - 4 - 12 * (p.η₄₂ : ℝ)))) +
        16 * Real.exp (-(2 * β * (4 * g - 6 / (p.γ₄₂_₂ : ℝ) - 10))) +
        56 * Real.exp (-(2 * β * (6 * g - 3 / (p.η₄₂ : ℝ) - 13))) +
        70 * Real.exp (-(2 * β * (8 * g - 6 / (p.γ₄₂_₄ : ℝ) - 10))) +
        93 * Real.exp (-(2 * β * (10 * g - 16))) := by positivity
    linarith
  -- Spatial purity lower bound `hux`
  have hux : 1 - (p.ex : ℝ) ≤ Z g 4 4 (2 * β) / Z g 4 2 (2 * β) ^ 2 := by
    let dxq : ℚ := s2q * (2 * (24 / (4 * p.g₀ - s42q)) - 8 * p.g₀ / (p.g₀ ^ 2 + 2))
    have hdx_le : 2 * β * (2 * d42 - 8 * g / (g ^ 2 + 2)) ≤ (dxq : ℝ) := by
      have hm := diff_x_mono hg₀ hg (by positivity : 0 ≤ s42) hg12_0
      have h1 : 2 * β * (2 * d42 - 8 * g / (g ^ 2 + 2)) =
          (p.α : ℝ) * ((1 / g) * (2 * (24 / (4 * g - s42)) - 8 * g / (g ^ 2 + 2))) := by
        rw [h2β]; simp only [d42]; ring
      have h2 : (dxq : ℝ) =
          (p.α : ℝ) * ((1 / (p.g₀ : ℝ)) * (2 * (24 / (4 * (p.g₀ : ℝ) - s42)) -
            8 * (p.g₀ : ℝ) / ((p.g₀ : ℝ) ^ 2 + 2))) := by
        push_cast [dxq, s2q, s42q, s42]; ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left hm hα.le
    have hexp_lb : 1 - (dxq : ℝ) + (dxq : ℝ) ^ 2 / 2 - (dxq : ℝ) ^ 3 / 6 ≤
        Real.exp (-(2 * β * (2 * d42 - 8 * g / (g ^ 2 + 2)))) := by
      have hdx0 : (0 : ℝ) ≤ (dxq : ℝ) := by exact_mod_cast hdxq
      have hdx1 : (dxq : ℝ) ≤ 1 := by exact_mod_cast hdx1q
      exact (exp_neg_ge_cubic hdx0 hdx1).trans (Real.exp_le_exp.2 (neg_le_neg hdx_le))
    have hpx_r : (1 - (p.ex : ℝ)) * (1 + (R42q : ℝ)) ^ 2 ≤
        1 - (dxq : ℝ) + (dxq : ℝ) ^ 2 / 2 - (dxq : ℝ) ^ 3 / 6 := by
      exact_mod_cast hpxq
    have hsq_ub : Z g 4 2 (2 * β) ^ 2 ≤
        Real.exp (2 * β * (16 * g + 2 * d42)) * (1 + (R42q : ℝ)) ^ 2 := by
      calc Z g 4 2 (2 * β) ^ 2
          ≤ (Real.exp (2 * β * (8 * g + d42)) * (1 + (R42q : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (Z_pos g 4 2 (2 * β)).le hZ42_ub' 2
        _ = (Real.exp (2 * β * (8 * g + d42)) ^ 2) * (1 + (R42q : ℝ)) ^ 2 := mul_pow _ _ 2
        _ = Real.exp (2 * β * (16 * g + 2 * d42)) * (1 + (R42q : ℝ)) ^ 2 := by
            congr 1; rw [sq, ← Real.exp_add]; congr 1; ring
    have hdiv_ge : Real.exp (-(2 * β * (2 * d42 - 8 * g / (g ^ 2 + 2)))) /
        (1 + (R42q : ℝ)) ^ 2 ≤ Z g 4 4 (2 * β) / Z g 4 2 (2 * β) ^ 2 := by
      have hnum_eq : Real.exp (2 * β * (16 * g + 8 * g / (g ^ 2 + 2))) /
          (Real.exp (2 * β * (16 * g + 2 * d42)) * (1 + (R42q : ℝ)) ^ 2) =
          Real.exp (-(2 * β * (2 * d42 - 8 * g / (g ^ 2 + 2)))) / (1 + (R42q : ℝ)) ^ 2 := by
        rw [div_mul_eq_div_div, ← Real.exp_sub]
        congr 2; ring
      rw [← hnum_eq]
      exact div_le_div₀ (Z_pos g 4 4 (2 * β)).le hZ44_lb
        (sq_pos_of_pos (Z_pos g 4 2 (2 * β))) hsq_ub
    have hstep1 : 1 - (p.ex : ℝ) ≤
        Real.exp (-(2 * β * (2 * d42 - 8 * g / (g ^ 2 + 2)))) / (1 + (R42q : ℝ)) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hR42_pos)]
      exact hpx_r.trans hexp_lb
    exact hstep1.trans hdiv_ge
  -- Upper bound on Z(4, 4, β)
  set s44 : ℝ := 6 * (p.γ₄₄_₂ : ℝ) + 25 * (p.γ₄₄_₄ : ℝ)
  set d44 : ℝ := 32 / (4 * g - s44)
  have hh32_0 : 0 < 4 * (p.g₀ : ℝ) - s44 := by simp only [s44]; exact_mod_cast hh32q
  have hh1_0 : 0 < 2 * (p.g₀ : ℝ) - 4 - 28 * (p.η₄₄ : ℝ) := by exact_mod_cast hh1q
  have hh2o_0 : 0 < 4 * (p.g₀ : ℝ) - 8 / (p.γ₄₄_₂ : ℝ) - 24 := by exact_mod_cast hh2oq
  have hh3_0 : 0 < 6 * (p.g₀ : ℝ) - 3 / (p.η₄₄ : ℝ) - 29 := by exact_mod_cast hh3q
  have hh4_0 : 0 < 8 * (p.g₀ : ℝ) - 6 / (p.γ₄₄_₄ : ℝ) - 26 := by exact_mod_cast hh4q
  have hh5_0 : 0 < 10 * (p.g₀ : ℝ) - 32 := by exact_mod_cast hh5q
  have hZ44_ub := Z_44_le_analytic (g := g) (β := β) hg_pos hβ.le
    hc_g44_2 hc_g44_21 hc_g44_4 hc_g44_41 hc_e44 hc_e441
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  let s44q : ℚ := 6 * p.γ₄₄_₂ + 25 * p.γ₄₄_₄
  let s1q : ℚ := p.α / (2 * p.g₀)
  let R44q : ℚ :=
    32 * invExpSumQ 14 (s1q * (4 * p.g₀ - s44q)) +
    16 * invExpSumQ 14 (s1q * (2 * p.g₀ - 4 - 28 * p.η₄₄)) +
    88 * invExpSumQ 14 (s1q * (4 * p.g₀ - 8 / p.γ₄₄_₂ - 24)) +
    560 * invExpSumQ 14 (s1q * (6 * p.g₀ - 3 / p.η₄₄ - 29)) +
    1820 * invExpSumQ 14 (s1q * (8 * p.g₀ - 6 / p.γ₄₄_₄ - 26)) +
    4368 * invExpSumQ 14 (s1q * (10 * p.g₀ - 32)) +
    8008 * invExpSumQ 14 (s1q * (12 * p.g₀ - 32)) +
    50643 * invExpSumQ 14 (s1q * (14 * p.g₀ - 32))
  have hR44_le :
      32 * Real.exp (-(β * (4 * g - s44))) +
      16 * Real.exp (-(β * (2 * g - 4 - 28 * (p.η₄₄ : ℝ)))) +
      88 * Real.exp (-(β * (4 * g - 8 / (p.γ₄₄_₂ : ℝ) - 24))) +
      560 * Real.exp (-(β * (6 * g - 3 / (p.η₄₄ : ℝ) - 29))) +
      1820 * Real.exp (-(β * (8 * g - 6 / (p.γ₄₄_₄ : ℝ) - 26))) +
      4368 * Real.exp (-(β * (10 * g - 32))) +
      8008 * Real.exp (-(β * (12 * g - 32))) +
      50643 * Real.exp (-(β * (14 * g - 32))) ≤ (R44q : ℝ) := by
    have hβ_eq : β = ((p.α : ℝ) / 2) / g := by simp only [β]; ring
    have hα2 : 0 < (p.α : ℝ) / 2 := by positivity
    have hs1_nonneg : (0 : ℚ) ≤ s1q := div_nonneg hαq.le (by linarith)
    rw [hβ_eq]
    have e1 := exp_gap_le_at_g0 (α := (p.α : ℝ) / 2) (c := 4) (K := s44)
      (q := s1q * (4 * p.g₀ - s44q)) hg₀ hg hα2 (by positivity)
      (by push_cast [s1q, s44q, s44]; ring) (mul_nonneg hs1_nonneg hh32q.le)
    have e2 := exp_gap_le_at_g0 (α := (p.α : ℝ) / 2) (c := 2) (K := 4 + 28 * (p.η₄₄ : ℝ))
      (q := s1q * (2 * p.g₀ - 4 - 28 * p.η₄₄)) hg₀ hg hα2 (by positivity)
      (by push_cast [s1q]; ring) (mul_nonneg hs1_nonneg hh1q.le)
    have e3 := exp_gap_le_at_g0 (α := (p.α : ℝ) / 2) (c := 4) (K := 8 / (p.γ₄₄_₂ : ℝ) + 24)
      (q := s1q * (4 * p.g₀ - 8 / p.γ₄₄_₂ - 24)) hg₀ hg hα2 (by positivity)
      (by push_cast [s1q]; ring) (mul_nonneg hs1_nonneg hh2oq.le)
    have e4 := exp_gap_le_at_g0 (α := (p.α : ℝ) / 2) (c := 6) (K := 3 / (p.η₄₄ : ℝ) + 29)
      (q := s1q * (6 * p.g₀ - 3 / p.η₄₄ - 29)) hg₀ hg hα2 (by positivity)
      (by push_cast [s1q]; ring) (mul_nonneg hs1_nonneg hh3q.le)
    have e5 := exp_gap_le_at_g0 (α := (p.α : ℝ) / 2) (c := 8) (K := 6 / (p.γ₄₄_₄ : ℝ) + 26)
      (q := s1q * (8 * p.g₀ - 6 / p.γ₄₄_₄ - 26)) hg₀ hg hα2 (by positivity)
      (by push_cast [s1q]; ring) (mul_nonneg hs1_nonneg hh4q.le)
    have e6 := exp_gap_le_at_g0 (α := (p.α : ℝ) / 2) (c := 10) (K := 32)
      (q := s1q * (10 * p.g₀ - 32)) hg₀ hg hα2 (by norm_num)
      (by push_cast [s1q]; ring) (mul_nonneg hs1_nonneg hh5q.le)
    have e7 := exp_gap_le_at_g0 (α := (p.α : ℝ) / 2) (c := 12) (K := 32)
      (q := s1q * (12 * p.g₀ - 32)) hg₀ hg hα2 (by norm_num)
      (by push_cast [s1q]; ring) (mul_nonneg hs1_nonneg hh6q.le)
    have e8 := exp_gap_le_at_g0 (α := (p.α : ℝ) / 2) (c := 14) (K := 32)
      (q := s1q * (14 * p.g₀ - 32)) hg₀ hg hα2 (by norm_num)
      (by push_cast [s1q]; ring) (mul_nonneg hs1_nonneg hh7q.le)
    simp only [R44q, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
    have r2 : 2 * g - 4 - 28 * (p.η₄₄ : ℝ) = 2 * g - (4 + 28 * (p.η₄₄ : ℝ)) := by ring
    have r3 : 4 * g - 8 / (p.γ₄₄_₂ : ℝ) - 24 = 4 * g - (8 / (p.γ₄₄_₂ : ℝ) + 24) := by ring
    have r4 : 6 * g - 3 / (p.η₄₄ : ℝ) - 29 = 6 * g - (3 / (p.η₄₄ : ℝ) + 29) := by ring
    have r5 : 8 * g - 6 / (p.γ₄₄_₄ : ℝ) - 26 = 8 * g - (6 / (p.γ₄₄_₄ : ℝ) + 26) := by ring
    rw [r2, r3, r4, r5]
    linarith
  have hZ44_ub' : Z g 4 4 β ≤ Real.exp (β * (16 * g + d44)) * (1 + (R44q : ℝ)) := by
    refine hZ44_ub.trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hR44_pos : 0 < 1 + (R44q : ℝ) := by
    have : 0 ≤ 32 * Real.exp (-(β * (4 * g - s44))) +
        16 * Real.exp (-(β * (2 * g - 4 - 28 * (p.η₄₄ : ℝ)))) +
        88 * Real.exp (-(β * (4 * g - 8 / (p.γ₄₄_₂ : ℝ) - 24))) +
        560 * Real.exp (-(β * (6 * g - 3 / (p.η₄₄ : ℝ) - 29))) +
        1820 * Real.exp (-(β * (8 * g - 6 / (p.γ₄₄_₄ : ℝ) - 26))) +
        4368 * Real.exp (-(β * (10 * g - 32))) +
        8008 * Real.exp (-(β * (12 * g - 32))) +
        50643 * Real.exp (-(β * (14 * g - 32))) := by positivity
    linarith
  -- Thermal purity lower bound `hut`
  have hut : 1 - (p.et : ℝ) ≤ Z g 4 4 (2 * β) / Z g 4 4 β ^ 2 := by
    let dtq : ℚ := s2q * (32 / (4 * p.g₀ - s44q) - 8 * p.g₀ / (p.g₀ ^ 2 + 2))
    have hdt_le : 2 * β * (d44 - 8 * g / (g ^ 2 + 2)) ≤ (dtq : ℝ) := by
      have hm := diff_t_mono hg₀ hg (by positivity : 0 ≤ s44) hh32_0
      have h1 : 2 * β * (d44 - 8 * g / (g ^ 2 + 2)) =
          (p.α : ℝ) * ((1 / g) * (32 / (4 * g - s44) - 8 * g / (g ^ 2 + 2))) := by
        rw [h2β]; simp only [d44]; ring
      have h2 : (dtq : ℝ) =
          (p.α : ℝ) * ((1 / (p.g₀ : ℝ)) * (32 / (4 * (p.g₀ : ℝ) - s44) -
            8 * (p.g₀ : ℝ) / ((p.g₀ : ℝ) ^ 2 + 2))) := by
        push_cast [dtq, s2q, s44q, s44]; ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left hm hα.le
    have hexp_lb : 1 - (dtq : ℝ) + (dtq : ℝ) ^ 2 / 2 - (dtq : ℝ) ^ 3 / 6 ≤
        Real.exp (-(2 * β * (d44 - 8 * g / (g ^ 2 + 2)))) := by
      have hdt0 : (0 : ℝ) ≤ (dtq : ℝ) := by exact_mod_cast hdtq
      have hdt1 : (dtq : ℝ) ≤ 1 := by exact_mod_cast hdt1q
      exact (exp_neg_ge_cubic hdt0 hdt1).trans (Real.exp_le_exp.2 (neg_le_neg hdt_le))
    have hpt_r : (1 - (p.et : ℝ)) * (1 + (R44q : ℝ)) ^ 2 ≤
        1 - (dtq : ℝ) + (dtq : ℝ) ^ 2 / 2 - (dtq : ℝ) ^ 3 / 6 := by
      exact_mod_cast hptq
    have hsq_ub : Z g 4 4 β ^ 2 ≤
        Real.exp (2 * β * (16 * g + d44)) * (1 + (R44q : ℝ)) ^ 2 := by
      calc Z g 4 4 β ^ 2
          ≤ (Real.exp (β * (16 * g + d44)) * (1 + (R44q : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (Z_pos g 4 4 β).le hZ44_ub' 2
        _ = (Real.exp (β * (16 * g + d44)) ^ 2) * (1 + (R44q : ℝ)) ^ 2 := mul_pow _ _ 2
        _ = Real.exp (2 * β * (16 * g + d44)) * (1 + (R44q : ℝ)) ^ 2 := by
            congr 1; rw [sq, ← Real.exp_add]; congr 1; ring
    have hdiv_ge : Real.exp (-(2 * β * (d44 - 8 * g / (g ^ 2 + 2)))) /
        (1 + (R44q : ℝ)) ^ 2 ≤ Z g 4 4 (2 * β) / Z g 4 4 β ^ 2 := by
      have hnum_eq : Real.exp (2 * β * (16 * g + 8 * g / (g ^ 2 + 2))) /
          (Real.exp (2 * β * (16 * g + d44)) * (1 + (R44q : ℝ)) ^ 2) =
          Real.exp (-(2 * β * (d44 - 8 * g / (g ^ 2 + 2)))) / (1 + (R44q : ℝ)) ^ 2 := by
        rw [div_mul_eq_div_div, ← Real.exp_sub]
        congr 2; ring
      rw [← hnum_eq]
      exact div_le_div₀ (Z_pos g 4 4 (2 * β)).le hZ44_lb (sq_pos_of_pos (Z_pos g 4 4 β)) hsq_ub
    have hstep1 : 1 - (p.et : ℝ) ≤
        Real.exp (-(2 * β * (d44 - 8 * g / (g ^ 2 + 2)))) / (1 + (R44q : ℝ)) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hR44_pos)]
      exact hpt_r.trans hexp_lb
    exact hstep1.trans hdiv_ge
  -- Feed both unconditional bounds into the 2+1D direct-temperature spacetime bootstrap
  have hgap := gapGT_of_direct_seeds g hβ cert hpre hv hux hut hL hLe
  have heq : Real.log (cert.r : ℝ) / (2 * β) = Real.log (cert.r : ℝ) / (p.α : ℝ) * g := by
    rw [h2β, div_div_eq_mul_div, mul_div_right_comm]
  rwa [heq] at hgap

/-! ### Five unconditional infinite-ray 2+1D theorems (`g ≥ 19, 20, 24, 30, 40`) -/

def ray_ge_19 : RayParams where
  g₀ := 19
  α := 10
  γ₄₂_₂ := 1 / 5
  γ₄₂_₄ := 1 / 10
  η₄₂ := 1 / 10
  γ₄₄_₂ := 1 / 2
  γ₄₄_₄ := 1 / 8
  η₄₄ := 1 / 10
  ex := 11480463 / 100000000
  et := 2196493 / 50000000

def chain_ge_19 : CubeChainCertificate where
  a :=
    [18060943 / 2 ^ 31, 117765 / 2 ^ 23, 305225 / 2 ^ 24, 345207 / 2 ^ 24, 82283 / 2 ^ 22,
     221879 / 2 ^ 24, 276193 / 2 ^ 26, 69103 / 2 ^ 28, 96133 / 2 ^ 37, 75285 / 2 ^ 54]
  b :=
    [11057931 / 2 ^ 28, 179155 / 2 ^ 22, 352051 / 2 ^ 23, 79567 / 2 ^ 21, 241135 / 2 ^ 23,
     239719 / 2 ^ 24, 91645 / 2 ^ 25, 80071 / 2 ^ 30, 25599 / 2 ^ 39, 80159 / 2 ^ 62]
  c :=
    [19502247 / 2 ^ 29, 63455 / 2 ^ 21, 105653 / 2 ^ 22, 41937 / 2 ^ 21, 109207 / 2 ^ 23,
     160925 / 2 ^ 25, 63143 / 2 ^ 27, 105221 / 2 ^ 35, 52791 / 2 ^ 49, 44445 / 2 ^ 79]
  r := 10459 / 10000
  ε := 75285 / 2 ^ 54

private theorem ray_ge_19_ok : ray_ge_19.Ok = true := by decide +kernel
private theorem prefix_ge_19 :
    directPrefixOk ray_ge_19.ex ray_ge_19.et
      (chain_ge_19.aAt 0) (chain_ge_19.bAt 0) (chain_ge_19.cAt 0) = true := by
  decide +kernel
private theorem valid_ge_19 : chain_ge_19.Valid = true := by decide +kernel

/-- **Unconditional 2+1D spectral gap on the infinite ray `g ≥ 19`.**
For every `g ≥ 19` and every even `L × L` square torus (`L ≥ 4`),
`Δ_{L,L}(g) > (log(10459 / 10000) / 10) * g ≈ 0.004487 * g`
(at `g = 19`: `> 0.0852`). -/
theorem unconditional_ge_19 {g : ℝ} (hg : (19 : ℝ) ≤ g)
    {L : ℕ} (hL : 4 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum g L) (Real.log (10459 / 10000 : ℝ) / 10 * g) := by
  have h := unconditional_ray ray_ge_19 chain_ge_19
    ray_ge_19_ok prefix_ge_19 valid_ge_19
    (by simpa [ray_ge_19] using hg) hL hLe
  have heq : Real.log (chain_ge_19.r : ℝ) / (ray_ge_19.α : ℝ) * g =
      Real.log (10459 / 10000 : ℝ) / 10 * g := by
    simp only [chain_ge_19, ray_ge_19]; norm_num
  rwa [heq] at h

/-- Concrete specialization at `g = 19`: `Δ_{L,L}(19) > 0.0852` for even `L ≥ 4`. -/
theorem unconditional_g19 {L : ℕ} (hL : 4 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum 19 L)
      (Real.log (10459 / 10000 : ℝ) / 10 * 19) :=
  unconditional_ge_19 le_rfl hL hLe

def ray_ge_20 : RayParams where
  g₀ := 20
  α := 10
  γ₄₂_₂ := 1 / 5
  γ₄₂_₄ := 1 / 10
  η₄₂ := 1 / 10
  γ₄₄_₂ := 1 / 2
  γ₄₄_₄ := 1 / 12
  η₄₄ := 1 / 10
  ex := 5185321 / 50000000
  et := 1650493 / 50000000

def chain_ge_20 : CubeChainCertificate where
  a :=
    [14375091 / 2 ^ 31, 29303 / 2 ^ 22, 191207 / 2 ^ 26, 254897 / 2 ^ 30, 132333 / 2 ^ 37,
     192113 / 2 ^ 54, 39187 / 2 ^ 85, 47377 / 2 ^ 152, 137015 / 2 ^ 287, 35807 / 2 ^ 552]
  b :=
    [17207873 / 2 ^ 29, 313473 / 2 ^ 24, 313829 / 2 ^ 26, 230807 / 2 ^ 30, 210673 / 2 ^ 39,
     10595 / 2 ^ 53, 219247 / 2 ^ 94, 91685 / 2 ^ 166, 32067 / 2 ^ 311, 31381 / 2 ^ 604]
  c :=
    [20951939 / 2 ^ 30, 234339 / 2 ^ 25, 6437 / 2 ^ 23, 243849 / 2 ^ 35, 33155 / 2 ^ 46,
     137411 / 2 ^ 76, 72069 / 2 ^ 131, 158507 / 2 ^ 244, 191685 / 2 ^ 468, 35041 / 2 ^ 913]
  r := 12847 / 6250
  ε := 35807 / 2 ^ 552

private theorem ray_ge_20_ok : ray_ge_20.Ok = true := by decide +kernel
private theorem prefix_ge_20 :
    directPrefixOk ray_ge_20.ex ray_ge_20.et
      (chain_ge_20.aAt 0) (chain_ge_20.bAt 0) (chain_ge_20.cAt 0) = true := by
  decide +kernel
private theorem valid_ge_20 : chain_ge_20.Valid = true := by decide +kernel

/-- **Unconditional 2+1D spectral gap on the infinite ray `g ≥ 20`.**
For every `g ≥ 20` and every even `L × L` square torus (`L ≥ 4`),
`Δ_{L,L}(g) > (log(12847 / 6250) / 10) * g ≈ 0.072052 * g`
(at `g = 20`: `> 1.4410`). -/
theorem unconditional_ge_20 {g : ℝ} (hg : (20 : ℝ) ≤ g)
    {L : ℕ} (hL : 4 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum g L) (Real.log (12847 / 6250 : ℝ) / 10 * g) := by
  have h := unconditional_ray ray_ge_20 chain_ge_20
    ray_ge_20_ok prefix_ge_20 valid_ge_20
    (by simpa [ray_ge_20] using hg) hL hLe
  have heq : Real.log (chain_ge_20.r : ℝ) / (ray_ge_20.α : ℝ) * g =
      Real.log (12847 / 6250 : ℝ) / 10 * g := by
    simp only [chain_ge_20, ray_ge_20]; norm_num
  rwa [heq] at h

/-- Concrete specialization at `g = 20`: `Δ_{L,L}(20) > 1.4410` for even `L ≥ 4`. -/
theorem unconditional_g20 {L : ℕ} (hL : 4 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum 20 L)
      (Real.log (12847 / 6250 : ℝ) / 10 * 20) :=
  unconditional_ge_20 le_rfl hL hLe

def ray_ge_24 : RayParams where
  g₀ := 24
  α := 9
  γ₄₂_₂ := 1 / 5
  γ₄₂_₄ := 1 / 10
  η₄₂ := 1 / 10
  γ₄₄_₂ := 1 / 2
  γ₄₄_₄ := 1 / 12
  η₄₄ := 1 / 10
  ex := 6511911 / 100000000
  et := 1371299 / 50000000

def chain_ge_24 : CubeChainCertificate where
  a :=
    [10419197 / 2 ^ 32, 230771 / 2 ^ 28, 78053 / 2 ^ 31, 17955 / 2 ^ 39, 148641 / 2 ^ 63,
     222283 / 2 ^ 106, 100637 / 2 ^ 190, 9699 / 2 ^ 357, 183735 / 2 ^ 702, 128779 / 2 ^ 1383]
  b :=
    [724527 / 2 ^ 26, 8777 / 2 ^ 22, 222861 / 2 ^ 32, 213583 / 2 ^ 43, 88187 / 2 ^ 64,
     237377 / 2 ^ 110, 107475 / 2 ^ 198, 176253 / 2 ^ 377, 237009 / 2 ^ 734, 214285 / 2 ^ 1447]
  c :=
    [19673221 / 2 ^ 31, 230763 / 2 ^ 28, 109543 / 2 ^ 34, 46099 / 2 ^ 47, 259429 / 2 ^ 78,
     256743 / 2 ^ 135, 125727 / 2 ^ 248, 15075 / 2 ^ 473, 110965 / 2 ^ 932, 187885 / 2 ^ 1845]
  r := 157893 / 25000
  ε := 128779 / 2 ^ 1383

private theorem ray_ge_24_ok : ray_ge_24.Ok = true := by decide +kernel
private theorem prefix_ge_24 :
    directPrefixOk ray_ge_24.ex ray_ge_24.et
      (chain_ge_24.aAt 0) (chain_ge_24.bAt 0) (chain_ge_24.cAt 0) = true := by
  decide +kernel
private theorem valid_ge_24 : chain_ge_24.Valid = true := by decide +kernel

/-- **Unconditional 2+1D spectral gap on the infinite ray `g ≥ 24`.**
For every `g ≥ 24` and every even `L × L` square torus (`L ≥ 4`),
`Δ_{L,L}(g) > (log(157893 / 25000) / 9) * g ≈ 0.204782 * g`
(at `g = 24`: `> 4.9147`). -/
theorem unconditional_ge_24 {g : ℝ} (hg : (24 : ℝ) ≤ g)
    {L : ℕ} (hL : 4 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum g L) (Real.log (157893 / 25000 : ℝ) / 9 * g) := by
  have h := unconditional_ray ray_ge_24 chain_ge_24
    ray_ge_24_ok prefix_ge_24 valid_ge_24
    (by simpa [ray_ge_24] using hg) hL hLe
  have heq : Real.log (chain_ge_24.r : ℝ) / (ray_ge_24.α : ℝ) * g =
      Real.log (157893 / 25000 : ℝ) / 9 * g := by
    simp only [chain_ge_24, ray_ge_24]; norm_num
  rwa [heq] at h

/-- Concrete specialization at `g = 24`: `Δ_{L,L}(24) > 4.9147` for even `L ≥ 4`. -/
theorem unconditional_g24 {L : ℕ} (hL : 4 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum 24 L)
      (Real.log (157893 / 25000 : ℝ) / 9 * 24) :=
  unconditional_ge_24 le_rfl hL hLe

def ray_ge_30 : RayParams where
  g₀ := 30
  α := 9
  γ₄₂_₂ := 1 / 5
  γ₄₂_₄ := 1 / 10
  η₄₂ := 1 / 10
  γ₄₄_₂ := 1 / 2
  γ₄₄_₄ := 1 / 12
  η₄₄ := 1 / 16
  ex := 2076749 / 50000000
  et := 1507291 / 100000000

def chain_ge_30 : CubeChainCertificate where
  a :=
    [32262301 / 2 ^ 35, 218815 / 2 ^ 31, 112699 / 2 ^ 38, 31677 / 2 ^ 53, 102157 / 2 ^ 89,
     193347 / 2 ^ 159, 147525 / 2 ^ 297, 20779 / 2 ^ 571, 26353 / 2 ^ 1125, 169551 / 2 ^ 2235]
  b :=
    [4307273 / 2 ^ 30, 240299 / 2 ^ 30, 34083 / 2 ^ 36, 9227 / 2 ^ 52, 166549 / 2 ^ 92,
     105815 / 2 ^ 163, 85425 / 2 ^ 306, 55675 / 2 ^ 592, 23649 / 2 ^ 1164, 68271 / 2 ^ 2312]
  c :=
    [20401061 / 2 ^ 33, 214253 / 2 ^ 32, 177473 / 2 ^ 43, 240355 / 2 ^ 66, 110189 / 2 ^ 110,
     185267 / 2 ^ 201, 261871 / 2 ^ 382, 261599 / 2 ^ 743, 4079 / 2 ^ 1459, 259973 / 2 ^ 2909]
  r := 1000213 / 50000
  ε := 169551 / 2 ^ 2235

private theorem ray_ge_30_ok : ray_ge_30.Ok = true := by decide +kernel
private theorem prefix_ge_30 :
    directPrefixOk ray_ge_30.ex ray_ge_30.et
      (chain_ge_30.aAt 0) (chain_ge_30.bAt 0) (chain_ge_30.cAt 0) = true := by
  decide +kernel
private theorem valid_ge_30 : chain_ge_30.Valid = true := by decide +kernel

/-- **Unconditional 2+1D spectral gap on the infinite ray `g ≥ 30`.**
For every `g ≥ 30` and every even `L × L` square torus (`L ≥ 4`),
`Δ_{L,L}(g) > (log(1000213 / 50000) / 9) * g ≈ 0.332882 * g`
(at `g = 30`: `> 9.9864`). -/
theorem unconditional_ge_30 {g : ℝ} (hg : (30 : ℝ) ≤ g)
    {L : ℕ} (hL : 4 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum g L) (Real.log (1000213 / 50000 : ℝ) / 9 * g) := by
  have h := unconditional_ray ray_ge_30 chain_ge_30
    ray_ge_30_ok prefix_ge_30 valid_ge_30
    (by simpa [ray_ge_30] using hg) hL hLe
  have heq : Real.log (chain_ge_30.r : ℝ) / (ray_ge_30.α : ℝ) * g =
      Real.log (1000213 / 50000 : ℝ) / 9 * g := by
    simp only [chain_ge_30, ray_ge_30]; norm_num
  rwa [heq] at h

/-- Concrete specialization at `g = 30`: `Δ_{L,L}(30) > 9.9864` for even `L ≥ 4`. -/
theorem unconditional_g30 {L : ℕ} (hL : 4 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum 30 L)
      (Real.log (1000213 / 50000 : ℝ) / 9 * 30) :=
  unconditional_ge_30 le_rfl hL hLe

def ray_ge_40 : RayParams where
  g₀ := 40
  α := 9
  γ₄₂_₂ := 1 / 5
  γ₄₂_₄ := 1 / 10
  η₄₂ := 1 / 10
  γ₄₄_₂ := 1 / 2
  γ₄₄_₄ := 1 / 12
  η₄₄ := 1 / 16
  ex := 2322597 / 100000000
  et := 241489 / 25000000

def chain_ge_40 : CubeChainCertificate where
  a :=
    [9713581 / 2 ^ 35, 633 / 2 ^ 26, 255365 / 2 ^ 46, 83725 / 2 ^ 68, 182355 / 2 ^ 117,
     156191 / 2 ^ 213, 193463 / 2 ^ 406, 71493 / 2 ^ 790, 9749 / 2 ^ 1558, 185631 / 2 ^ 3104]
  b :=
    [20137641 / 2 ^ 34, 44477 / 2 ^ 31, 2477 / 2 ^ 39, 51089 / 2 ^ 68, 159935 / 2 ^ 119,
     195157 / 2 ^ 218, 18161 / 2 ^ 412, 80523 / 2 ^ 809, 197875 / 2 ^ 1600, 149363 / 2 ^ 3179]
  c :=
    [7360825 / 2 ^ 33, 207425 / 2 ^ 35, 164293 / 2 ^ 49, 205935 / 2 ^ 78, 161779 / 2 ^ 135,
     195 / 2 ^ 240, 152101 / 2 ^ 479, 22063 / 2 ^ 935, 59421 / 2 ^ 1854, 215507 / 2 ^ 3691]
  r := 6485951 / 100000
  ε := 185631 / 2 ^ 3104

private theorem ray_ge_40_ok : ray_ge_40.Ok = true := by decide +kernel
private theorem prefix_ge_40 :
    directPrefixOk ray_ge_40.ex ray_ge_40.et
      (chain_ge_40.aAt 0) (chain_ge_40.bAt 0) (chain_ge_40.cAt 0) = true := by
  decide +kernel
private theorem valid_ge_40 : chain_ge_40.Valid = true := by decide +kernel

/-- **Unconditional 2+1D spectral gap on the infinite ray `g ≥ 40`.**
For every `g ≥ 40` and every even `L × L` square torus (`L ≥ 4`),
`Δ_{L,L}(g) > (log(6485951 / 100000) / 9) * g ≈ 0.46358 * g`
(at `g = 40`: `> 18.5432`). -/
theorem unconditional_ge_40 {g : ℝ} (hg : (40 : ℝ) ≤ g)
    {L : ℕ} (hL : 4 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum g L) (Real.log (6485951 / 100000 : ℝ) / 9 * g) := by
  have h := unconditional_ray ray_ge_40 chain_ge_40
    ray_ge_40_ok prefix_ge_40 valid_ge_40
    (by simpa [ray_ge_40] using hg) hL hLe
  have heq : Real.log (chain_ge_40.r : ℝ) / (ray_ge_40.α : ℝ) * g =
      Real.log (6485951 / 100000 : ℝ) / 9 * g := by
    simp only [chain_ge_40, ray_ge_40]; norm_num
  rwa [heq] at h

/-- Concrete specialization at `g = 40`: `Δ_{L,L}(40) > 18.5432` for even `L ≥ 4`. -/
theorem unconditional_g40 {L : ℕ} (hL : 4 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum 40 L)
      (Real.log (6485951 / 100000 : ℝ) / 9 * 40) :=
  unconditional_ge_40 le_rfl hL hLe

end Leaderboard.TwoDim.SquareTFIMUnconditional
