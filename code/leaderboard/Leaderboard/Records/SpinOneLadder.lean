/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import Leaderboard.RPRing
import Leaderboard.Models.SpinOneLadder
import Leaderboard.Chains.SpinOneLadder

/-! # Records: the two-leg spin-1 Heisenberg ladder (Cartesian basis, rung cells) -/

namespace Leaderboard.Records.SpinOneLadder

open CertifiedGaps Leaderboard.Models.SpinOneLadder

/-- The two-leg spin-1 Heisenberg ladder, `J⊥ = 16`. -/
theorem Jperp_16 :
    Record.Seeded (model 16).spectrum 4 1724545e-5 (9 / 16) 4 96612466e-10 22025065e-9 :=
  RPRing.seeded (model 16) _ Chains.SpinOneLadder.Jperp_16_valid

/-- The two-leg spin-1 Heisenberg ladder, `J⊥ = 14`. -/
theorem Jperp_14 :
    Record.Seeded (model 14).spectrum 4 10856624e-6 (5 / 8) 4 15179766e-9 33930323e-9 :=
  RPRing.seeded (model 14) _ Chains.SpinOneLadder.Jperp_14_valid

/-- The two-leg spin-1 Heisenberg ladder, `J⊥ = 12`. -/
theorem Jperp_12 :
    Record.Seeded (model 12).spectrum 4 58992776e-7 (11 / 16) 4 2641844e-8 58654054e-9 :=
  RPRing.seeded (model 12) _ Chains.SpinOneLadder.Jperp_12_valid

/-- The two-leg spin-1 Heisenberg ladder, `J⊥ = 10`. -/
theorem Jperp_10 :
    Record.Seeded (model 10).spectrum 4 29298866e-7 (13 / 16) 4 47852608e-9 10161442e-8 :=
  RPRing.seeded (model 10) _ Chains.SpinOneLadder.Jperp_10_valid

/-- The two-leg spin-1 Heisenberg ladder, `J⊥ = 9`. -/
theorem Jperp_9 :
    Record.Seeded (model 9).spectrum 4 17853942e-7 (15 / 16) 4 67351417e-9 1370283e-7 :=
  RPRing.seeded (model 9) _ Chains.SpinOneLadder.Jperp_9_valid

end Leaderboard.Records.SpinOneLadder
