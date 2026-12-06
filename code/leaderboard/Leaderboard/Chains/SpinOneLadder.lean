/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import CertifiedGaps.ChainCheck

/-!
# Chain certificates: `Leaderboard.Records.SpinOneLadder`

Generated from the seed defects of `data/models/spin1_ladder/certificate_*.json`. Each `x`
is the 14-step chain of `Leaderboard.Records.SpinOneLadder.x`, and `x_valid` checks it in
the kernel.
-/

namespace Leaderboard.Chains.SpinOneLadder

open CertifiedGaps

/-- Chain certificate of `Leaderboard.Records.SpinOneLadder.Jperp_16`
(Jperp = 16, seed (4, 9/16)). -/
def Jperp_16 : ChainCertificate where
  s := [96612466e-10, 90605176e-11, 42012739e-13, 57851397e-18, 80371939e-28, 13317137e-47,
      35501372e-87, 25206969e-166, 12707826e-324, 32297769e-641, 20862918e-1274, 8705227e-2540,
      15156196e-5073, 45942056e-10139, 42213451e-20270]
  t := [22025065e-9, 1081012e-9, 23538972e-13, 11082015e-18, 24562212e-29, 12066046e-50,
      29117894e-93, 16957036e-178, 57508214e-349, 66143894e-690, 87500295e-1372, 15312604e-2735,
      46895169e-5463, 43983138e-10918, 38690329e-21828]
  r := 1724545e-5
  ε := 42213451e-20270

/-- Kernel check of `Jperp_16`. -/
theorem Jperp_16_valid : Jperp_16.Valid := by decide +kernel

/-- Chain certificate of `Leaderboard.Records.SpinOneLadder.Jperp_14`
(Jperp = 14, seed (4, 5/8)). -/
def Jperp_14 : ChainCertificate where
  s := [15179766e-9, 22631756e-10, 26593063e-12, 23377858e-16, 13194729e-24, 35953321e-41,
      25878926e-74, 1339439e-139, 35881937e-273, 25750269e-538, 13261528e-1068, 35173625e-2129,
      24743678e-4250, 12244993e-8492, 29987971e-16977]
  t := [33930323e-9, 27311999e-10, 15188865e-12, 46149529e-17, 42595582e-26, 36287673e-44,
      26335905e-80, 13871598e-152, 38484247e-297, 29620746e-586, 17547772e-1164, 61584861e-2321,
      75853903e-4634, 1150763e-9258, 2648511e-18510]
  r := 10856624e-6
  ε := 29987971e-16977

/-- Kernel check of `Jperp_14`. -/
theorem Jperp_14_valid : Jperp_14.Valid := by decide +kernel

/-- Chain certificate of `Leaderboard.Records.SpinOneLadder.Jperp_12`
(Jperp = 12, seed (4, 11/16)). -/
def Jperp_12 : ChainCertificate where
  s := [2641844e-8, 72894452e-10, 29579586e-11, 30249975e-14, 22727805e-20, 10771094e-32,
      23242848e-57, 10804631e-106, 23348011e-205, 10902593e-402, 23773307e-797, 11303403e-1586,
      25553384e-3165, 13059509e-6322, 34110156e-12637]
  t := [58654054e-9, 93552518e-10, 18581829e-11, 69207924e-15, 9579507e-21, 18353391e-35,
      67369393e-63, 90772703e-118, 16479368e-227, 54313914e-447, 59000026e-886, 69620062e-1764,
      96939061e-3520, 18794364e-7031, 70645624e-14055]
  r := 58992776e-7
  ε := 34110156e-12637

/-- Kernel check of `Jperp_12`. -/
theorem Jperp_12_valid : Jperp_12.Valid := by decide +kernel

/-- Chain certificate of `Leaderboard.Records.SpinOneLadder.Jperp_10`
(Jperp = 10, seed (4, 13/16)). -/
def Jperp_10 : ChainCertificate where
  s := [47852608e-9, 25947215e-9, 44630052e-10, 7794713e-11, 16309914e-15, 57257885e-23,
      65910838e-38, 86887111e-68, 15098741e-127, 45594396e-247, 41576979e-486, 34572904e-964,
      23905714e-1920, 11429664e-3832, 26127444e-7657]
  t := [10161442e-8, 36995866e-9, 34564822e-10, 24692647e-12, 12203497e-16, 29785082e-25,
      17743023e-42, 62962974e-77, 79286722e-146, 12572769e-283, 31614905e-559, 19990045e-1110,
      7992038e-2212, 12774535e-4417, 32637749e-8827]
  r := 29298866e-7
  ε := 26127444e-7657

/-- Kernel check of `Jperp_10`. -/
theorem Jperp_10_valid : Jperp_10.Valid := by decide +kernel

/-- Chain certificate of `Leaderboard.Records.SpinOneLadder.Jperp_9`
(Jperp = 9, seed (4, 15/16)). -/
def Jperp_9 : ChainCertificate where
  s := [67351417e-9, 55176329e-9, 26277614e-9, 36198761e-10, 42664853e-12, 43316177e-16,
      38571771e-24, 29777817e-40, 17734378e-72, 62901633e-137, 79132309e-266, 12523845e-523,
      31369339e-1039, 19680709e-2070, 77466062e-4133]
  t := [1370283e-7, 88706e-6, 280023e-7, 19402319e-10, 77406146e-13, 11990409e-17, 28753991e-27,
      1653584e-45, 54686801e-85, 59812925e-162, 7155172e-315, 10239298e-623, 20968645e-1239,
      87936815e-2471, 15465767e-4933]
  r := 17853942e-7
  ε := 77466062e-4133

/-- Kernel check of `Jperp_9`. -/
theorem Jperp_9_valid : Jperp_9.Valid := by decide +kernel

end Leaderboard.Chains.SpinOneLadder
