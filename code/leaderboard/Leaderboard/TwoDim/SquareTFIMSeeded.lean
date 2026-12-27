/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import Leaderboard.TwoDim.SquareTFIM

/-!
# Seeded 2+1D Lean 4 gap theorems for the square-lattice TFIM (`g / J ∈ {15, 16, 18, 20, 24}`)

Each theorem takes only the two scalar finite-volume purity bounds at side `4`
(`P_y(4, 2, 2β) ≥ 1 - e_x` and `P_τ(4, 4, β) ≥ 1 - e_t`) matching the stored certificates in
`data/models/square_tfim/certificate_g*.json.gz`, verifies the direct-temperature prefix and a
9-step three-direction cube chain in the Lean kernel (`decide +kernel`), and concludes a uniform
spectral gap lower bound for `physHam g L L` on every even `L × L` square torus (`L ≥ 4`).
-/

open CertifiedGaps Leaderboard.TwoDim Leaderboard.TwoDim.SquareTFIM

namespace Leaderboard.TwoDim.SquareTFIMSeeded

/-- Kernel-checked 9-step 3D cube chain for square-lattice TFIM at `g = 15`. -/
def chain_g15 : CubeChainCertificate where
  a :=
    [19302733 / 2 ^ 31, 106451 / 2 ^ 23, 177255 / 2 ^ 24, 271891 / 2 ^ 26, 92543 / 2 ^ 28,
     217957 / 2 ^ 37, 219857 / 2 ^ 53, 190703 / 2 ^ 85, 138887 / 2 ^ 149, 147169 / 2 ^ 278]
  b :=
    [11903045 / 2 ^ 28, 297695 / 2 ^ 23, 162929 / 2 ^ 23, 307875 / 2 ^ 26, 212635 / 2 ^ 30,
     176851 / 2 ^ 39, 119385 / 2 ^ 57, 217481 / 2 ^ 95, 45107 / 2 ^ 167, 124185 / 2 ^ 317]
  c :=
    [11155537 / 2 ^ 29, 206271 / 2 ^ 24, 149973 / 2 ^ 25, 129901 / 2 ^ 28, 137379 / 2 ^ 35,
     213769 / 2 ^ 50, 197857 / 2 ^ 79, 151595 / 2 ^ 137, 175371 / 2 ^ 254, 117321 / 2 ^ 487]
  r := 141457 / 100000
  ε := 147169 / 2 ^ 278

private theorem prefix_g15 :
    directPrefixOk (59113450527 / 500000000000) (3006784263 / 100000000000)
      (chain_g15.aAt 0) (chain_g15.bAt 0) (chain_g15.cAt 0) = true := by
  decide +kernel

private theorem valid_g15 : chain_g15.Valid = true := by
  decide +kernel

/-- Seeded 2+1D spectral gap theorem at `g = 15`, `β = 47 / 200` (effective `2β = 47 / 100`):
`Δ_{L,L} > log(141457 / 100000) / (47 / 100) ≈ 0.737927` for every even `L ≥ 4`. -/
theorem seeded_g15
    (hux : 1 - (59113450527 / 500000000000 : ℝ) ≤
      Z 15 4 4 (2 * (47 / 200 : ℝ)) / Z 15 4 2 (2 * (47 / 200 : ℝ)) ^ 2)
    (hut : 1 - (3006784263 / 100000000000 : ℝ) ≤
      Z 15 4 4 (2 * (47 / 200 : ℝ)) / Z 15 4 4 (47 / 200 : ℝ) ^ 2)
    {L : ℕ} (hL : 4 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum 15 L) (Real.log (141457 / 100000 : ℝ) / (47 / 100 : ℝ)) := by
  have h := gapGT_of_direct_seeds (15 : ℝ) (β := (47 / 200 : ℝ)) (by norm_num)
    chain_g15 prefix_g15 valid_g15 (by simpa using hux) (by simpa using hut) hL hLe
  have heq : Real.log (chain_g15.r : ℝ) / (2 * (47 / 200 : ℝ)) =
      Real.log (141457 / 100000 : ℝ) / (47 / 100 : ℝ) := by
    simp only [chain_g15]; norm_num
  rwa [heq] at h

/-- Kernel-checked 9-step 3D cube chain for square-lattice TFIM at `g = 16`. -/
def chain_g16 : CubeChainCertificate where
  a :=
    [14666685 / 2 ^ 31, 115273 / 2 ^ 24, 43289 / 2 ^ 24, 196421 / 2 ^ 30, 149769 / 2 ^ 38,
     237729 / 2 ^ 56, 235849 / 2 ^ 91, 26729 / 2 ^ 158, 87217 / 2 ^ 300, 116071 / 2 ^ 581]
  b :=
    [4397511 / 2 ^ 27, 9441 / 2 ^ 19, 271767 / 2 ^ 26, 165559 / 2 ^ 30, 213957 / 2 ^ 40,
     43679 / 2 ^ 57, 232893 / 2 ^ 98, 103453 / 2 ^ 174, 40827 / 2 ^ 327, 203473 / 2 ^ 638]
  c :=
    [8948999 / 2 ^ 29, 182457 / 2 ^ 25, 266719 / 2 ^ 29, 108317 / 2 ^ 35, 108677 / 2 ^ 50,
     93359 / 2 ^ 80, 133159 / 2 ^ 141, 8455 / 2 ^ 258, 17453 / 2 ^ 501, 74367 / 2 ^ 987]
  r := 53323 / 25000
  ε := 116071 / 2 ^ 581

private theorem prefix_g16 :
    directPrefixOk (52321725231 / 500000000000) (29720509221 / 1000000000000)
      (chain_g16.aAt 0) (chain_g16.bAt 0) (chain_g16.cAt 0) = true := by
  decide +kernel

private theorem valid_g16 : chain_g16.Valid = true := by
  decide +kernel

/-- Seeded 2+1D spectral gap theorem at `g = 16`, `β = 141 / 640` (effective `2β = 141 / 320`):
`Δ_{L,L} > log(53323 / 25000) / (141 / 320) ≈ 1.719131` for every even `L ≥ 4`. -/
theorem seeded_g16
    (hux : 1 - (52321725231 / 500000000000 : ℝ) ≤
      Z 16 4 4 (2 * (141 / 640 : ℝ)) / Z 16 4 2 (2 * (141 / 640 : ℝ)) ^ 2)
    (hut : 1 - (29720509221 / 1000000000000 : ℝ) ≤
      Z 16 4 4 (2 * (141 / 640 : ℝ)) / Z 16 4 4 (141 / 640 : ℝ) ^ 2)
    {L : ℕ} (hL : 4 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum 16 L) (Real.log (53323 / 25000 : ℝ) / (141 / 320 : ℝ)) := by
  have h := gapGT_of_direct_seeds (16 : ℝ) (β := (141 / 640 : ℝ)) (by norm_num)
    chain_g16 prefix_g16 valid_g16 (by simpa using hux) (by simpa using hut) hL hLe
  have heq : Real.log (chain_g16.r : ℝ) / (2 * (141 / 640 : ℝ)) =
      Real.log (53323 / 25000 : ℝ) / (141 / 320 : ℝ) := by
    simp only [chain_g16]; norm_num
  rwa [heq] at h

/-- Kernel-checked 9-step 3D cube chain for square-lattice TFIM at `g = 18`. -/
def chain_g18 : CubeChainCertificate where
  a :=
    [18392681 / 2 ^ 32, 164897 / 2 ^ 26, 149397 / 2 ^ 29, 124297 / 2 ^ 36, 213057 / 2 ^ 52,
     27701 / 2 ^ 80, 197567 / 2 ^ 145, 37327 / 2 ^ 267, 170083 / 2 ^ 518, 220705 / 2 ^ 1016]
  b :=
    [2651983 / 2 ^ 27, 200049 / 2 ^ 25, 204565 / 2 ^ 29, 85439 / 2 ^ 36, 437 / 2 ^ 45,
     190973 / 2 ^ 87, 139125 / 2 ^ 153, 147673 / 2 ^ 286, 166377 / 2 ^ 552, 26399 / 2 ^ 1081]
  c :=
    [11400661 / 2 ^ 30, 203451 / 2 ^ 27, 53069 / 2 ^ 31, 23655 / 2 ^ 42, 68987 / 2 ^ 68,
     145255 / 2 ^ 118, 160973 / 2 ^ 216, 3089 / 2 ^ 406, 149093 / 2 ^ 803, 21199 / 2 ^ 1583]
  r := 191937 / 50000
  ε := 220705 / 2 ^ 1016

private theorem prefix_g18 :
    directPrefixOk (10588339689 / 125000000000) (13258135673 / 500000000000)
      (chain_g18.aAt 0) (chain_g18.bAt 0) (chain_g18.cAt 0) = true := by
  decide +kernel

private theorem valid_g18 : chain_g18.Valid = true := by
  decide +kernel

/-- Seeded 2+1D spectral gap theorem at `g = 18`, `β = 143 / 720` (effective `2β = 143 / 360`):
`Δ_{L,L} > log(191937 / 50000) / (143 / 360) ≈ 3.386377` for every even `L ≥ 4`. -/
theorem seeded_g18
    (hux : 1 - (10588339689 / 125000000000 : ℝ) ≤
      Z 18 4 4 (2 * (143 / 720 : ℝ)) / Z 18 4 2 (2 * (143 / 720 : ℝ)) ^ 2)
    (hut : 1 - (13258135673 / 500000000000 : ℝ) ≤
      Z 18 4 4 (2 * (143 / 720 : ℝ)) / Z 18 4 4 (143 / 720 : ℝ) ^ 2)
    {L : ℕ} (hL : 4 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum 18 L) (Real.log (191937 / 50000 : ℝ) / (143 / 360 : ℝ)) := by
  have h := gapGT_of_direct_seeds (18 : ℝ) (β := (143 / 720 : ℝ)) (by norm_num)
    chain_g18 prefix_g18 valid_g18 (by simpa using hux) (by simpa using hut) hL hLe
  have heq : Real.log (chain_g18.r : ℝ) / (2 * (143 / 720 : ℝ)) =
      Real.log (191937 / 50000 : ℝ) / (143 / 360 : ℝ) := by
    simp only [chain_g18]; norm_num
  rwa [heq] at h

/-- Kernel-checked 9-step 3D cube chain for square-lattice TFIM at `g = 20`. -/
def chain_g20 : CubeChainCertificate where
  a :=
    [6098583 / 2 ^ 31, 277365 / 2 ^ 28, 49693 / 2 ^ 30, 210177 / 2 ^ 42, 73663 / 2 ^ 61,
     207293 / 2 ^ 104, 21425 / 2 ^ 184, 224573 / 2 ^ 354, 48097 / 2 ^ 685, 70597 / 2 ^ 1352]
  b :=
    [13692637 / 2 ^ 30, 81047 / 2 ^ 25, 32395 / 2 ^ 29, 135297 / 2 ^ 42, 70031 / 2 ^ 63,
     74835 / 2 ^ 107, 170907 / 2 ^ 196, 222849 / 2 ^ 372, 189445 / 2 ^ 723, 34227 / 2 ^ 1423]
  c :=
    [15858119 / 2 ^ 31, 161823 / 2 ^ 28, 226639 / 2 ^ 36, 99859 / 2 ^ 50, 38055 / 2 ^ 79,
     176781 / 2 ^ 142, 238431 / 2 ^ 264, 6777 / 2 ^ 502, 89703 / 2 ^ 992, 61391 / 2 ^ 1964]
  r := 303163 / 50000
  ε := 70597 / 2 ^ 1352

private theorem prefix_g20 :
    directPrefixOk (70082402907 / 1000000000000) (23755739673 / 1000000000000)
      (chain_g20.aAt 0) (chain_g20.bAt 0) (chain_g20.cAt 0) = true := by
  decide +kernel

private theorem valid_g20 : chain_g20.Valid = true := by
  decide +kernel

/-- Seeded 2+1D spectral gap theorem at `g = 20`, `β = 29 / 160` (effective `2β = 29 / 80`):
`Δ_{L,L} > log(303163 / 50000) / (29 / 80) ≈ 4.971718` for every even `L ≥ 4`. -/
theorem seeded_g20
    (hux : 1 - (70082402907 / 1000000000000 : ℝ) ≤
      Z 20 4 4 (2 * (29 / 160 : ℝ)) / Z 20 4 2 (2 * (29 / 160 : ℝ)) ^ 2)
    (hut : 1 - (23755739673 / 1000000000000 : ℝ) ≤
      Z 20 4 4 (2 * (29 / 160 : ℝ)) / Z 20 4 4 (29 / 160 : ℝ) ^ 2)
    {L : ℕ} (hL : 4 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum 20 L) (Real.log (303163 / 50000 : ℝ) / (29 / 80 : ℝ)) := by
  have h := gapGT_of_direct_seeds (20 : ℝ) (β := (29 / 160 : ℝ)) (by norm_num)
    chain_g20 prefix_g20 valid_g20 (by simpa using hux) (by simpa using hut) hL hLe
  have heq : Real.log (chain_g20.r : ℝ) / (2 * (29 / 160 : ℝ)) =
      Real.log (303163 / 50000 : ℝ) / (29 / 80 : ℝ) := by
    simp only [chain_g20]; norm_num
  rwa [heq] at h

/-- Kernel-checked 9-step 3D cube chain for square-lattice TFIM at `g = 24`. -/
def chain_g24 : CubeChainCertificate where
  a :=
    [3078763 / 2 ^ 31, 264869 / 2 ^ 30, 170189 / 2 ^ 36, 147521 / 2 ^ 50, 140613 / 2 ^ 79,
     184959 / 2 ^ 138, 135449 / 2 ^ 255, 140163 / 2 ^ 490, 149885 / 2 ^ 960, 171399 / 2 ^ 1900]
  b :=
    [1670295 / 2 ^ 28, 148359 / 2 ^ 28, 105497 / 2 ^ 35, 22213 / 2 ^ 48, 241411 / 2 ^ 82,
     222319 / 2 ^ 143, 188545 / 2 ^ 265, 67805 / 2 ^ 508, 70153 / 2 ^ 997, 150191 / 2 ^ 1976]
  c :=
    [8029877 / 2 ^ 31, 140207 / 2 ^ 30, 38681 / 2 ^ 38, 91433 / 2 ^ 59, 31891 / 2 ^ 97,
     62075 / 2 ^ 177, 58797 / 2 ^ 335, 52751 / 2 ^ 651, 169841 / 2 ^ 1285, 110039 / 2 ^ 2549]
  r := 635507 / 50000
  ε := 171399 / 2 ^ 1900

private theorem prefix_g24 :
    directPrefixOk (12706447063 / 250000000000) (9144091047 / 500000000000)
      (chain_g24.aAt 0) (chain_g24.bAt 0) (chain_g24.cAt 0) = true := by
  decide +kernel

private theorem valid_g24 : chain_g24.Valid = true := by
  decide +kernel

/-- Seeded 2+1D spectral gap theorem at `g = 24`, `β = 5 / 32` (effective `2β = 5 / 16`):
`Δ_{L,L} > log(635507 / 50000) / (5 / 16) ≈ 8.13568` for every even `L ≥ 4`. -/
theorem seeded_g24
    (hux : 1 - (12706447063 / 250000000000 : ℝ) ≤
      Z 24 4 4 (2 * (5 / 32 : ℝ)) / Z 24 4 2 (2 * (5 / 32 : ℝ)) ^ 2)
    (hut : 1 - (9144091047 / 500000000000 : ℝ) ≤
      Z 24 4 4 (2 * (5 / 32 : ℝ)) / Z 24 4 4 (5 / 32 : ℝ) ^ 2)
    {L : ℕ} (hL : 4 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum 24 L) (Real.log (635507 / 50000 : ℝ) / (5 / 16 : ℝ)) := by
  have h := gapGT_of_direct_seeds (24 : ℝ) (β := (5 / 32 : ℝ)) (by norm_num)
    chain_g24 prefix_g24 valid_g24 (by simpa using hux) (by simpa using hut) hL hLe
  have heq : Real.log (chain_g24.r : ℝ) / (2 * (5 / 32 : ℝ)) =
      Real.log (635507 / 50000 : ℝ) / (5 / 16 : ℝ) := by
    simp only [chain_g24]; norm_num
  rwa [heq] at h

end Leaderboard.TwoDim.SquareTFIMSeeded
