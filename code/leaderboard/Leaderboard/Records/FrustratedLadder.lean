/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import Leaderboard.RPRing
import Leaderboard.Models.FrustratedLadder
import Leaderboard.Chains.FrustratedLadder

/-! # Records: the frustrated two-leg spin-½ Heisenberg ladder (physical basis, rung cells) -/

namespace Leaderboard.Records.FrustratedLadder

open CertifiedGaps Leaderboard.Models.FrustratedLadder

/-- The frustrated two-leg spin-½ Heisenberg ladder, `J× = 1/4`, `J⊥ = 3`. -/
theorem Jx_1_4_Jperp_3 :
    Record.Seeded (model (1 / 4) 3).spectrum 4 67667952e-7 (5 / 2) 4 41542354e-9 36862387e-9 :=
  RPRing.seeded (model (1 / 4) 3) _ Chains.FrustratedLadder.Jx_1_4_Jperp_3_valid

/-- The frustrated two-leg spin-½ Heisenberg ladder, `J× = 1/4`, `J⊥ = 5/2`. -/
theorem Jx_1_4_Jperp_5_2 :
    Record.Seeded (model (1 / 4) (5 / 2)).spectrum 4 36430382e-7 3 4 8731401e-8 40467901e-9 :=
  RPRing.seeded (model (1 / 4) (5 / 2)) _ Chains.FrustratedLadder.Jx_1_4_Jperp_5_2_valid

/-- The frustrated two-leg spin-½ Heisenberg ladder, `J× = 1/2`, `J⊥ = 3`. -/
theorem Jx_1_2_Jperp_3 :
    Record.Seeded (model (1 / 2) 3).spectrum 4 27942866e-6 3 4 12550937e-9 77927707e-10 :=
  RPRing.seeded (model (1 / 2) 3) _ Chains.FrustratedLadder.Jx_1_2_Jperp_3_valid

/-- The frustrated two-leg spin-½ Heisenberg ladder, `J× = 1/2`, `J⊥ = 5/2`. -/
theorem Jx_1_2_Jperp_5_2 :
    Record.Seeded (model (1 / 2) (5 / 2)).spectrum 4 12068794e-6 (13 / 4) 4 27041455e-9 18715268e-9 :=
  RPRing.seeded (model (1 / 2) (5 / 2)) _ Chains.FrustratedLadder.Jx_1_2_Jperp_5_2_valid

/-- The frustrated two-leg spin-½ Heisenberg ladder, `J× = 1/2`, `J⊥ = 2`. -/
theorem Jx_1_2_Jperp_2 :
    Record.Seeded (model (1 / 2) 2).spectrum 4 43911843e-7 (15 / 4) 4 74233037e-9 36081705e-9 :=
  RPRing.seeded (model (1 / 2) 2) _ Chains.FrustratedLadder.Jx_1_2_Jperp_2_valid

/-- The frustrated two-leg spin-½ Heisenberg ladder, `J× = 1/2`, `J⊥ = 7/4`. -/
theorem Jx_1_2_Jperp_7_4 :
    Record.Seeded (model (1 / 2) (7 / 4)).spectrum 4 20772912e-7 (17 / 4) 4 14217597e-8 4120784e-8 :=
  RPRing.seeded (model (1 / 2) (7 / 4)) _ Chains.FrustratedLadder.Jx_1_2_Jperp_7_4_valid

/-- The frustrated two-leg spin-½ Heisenberg ladder, `J× = 3/4`, `J⊥ = 3`. -/
theorem Jx_3_4_Jperp_3 :
    Record.Seeded (model (3 / 4) 3).spectrum 4 2234374e-4 (7 / 2) 4 11553079e-10 14835196e-10 :=
  RPRing.seeded (model (3 / 4) 3) _ Chains.FrustratedLadder.Jx_3_4_Jperp_3_valid

/-- The frustrated two-leg spin-½ Heisenberg ladder, `J× = 3/4`, `J⊥ = 5/2`. -/
theorem Jx_3_4_Jperp_5_2 :
    Record.Seeded (model (3 / 4) (5 / 2)).spectrum 4 10773002e-5 4 4 29251869e-10 25281015e-10 :=
  RPRing.seeded (model (3 / 4) (5 / 2)) _ Chains.FrustratedLadder.Jx_3_4_Jperp_5_2_valid

/-- The frustrated two-leg spin-½ Heisenberg ladder, `J× = 3/4`, `J⊥ = 2`. -/
theorem Jx_3_4_Jperp_2 :
    Record.Seeded (model (3 / 4) 2).spectrum 4 32618879e-6 (9 / 2) 4 10205554e-9 74245535e-10 :=
  RPRing.seeded (model (3 / 4) 2) _ Chains.FrustratedLadder.Jx_3_4_Jperp_2_valid

/-- The frustrated two-leg spin-½ Heisenberg ladder, `J× = 3/4`, `J⊥ = 7/4`. -/
theorem Jx_3_4_Jperp_7_4 :
    Record.Seeded (model (3 / 4) (7 / 4)).spectrum 4 13105231e-6 (19 / 4) 4 25342635e-9 16926563e-9 :=
  RPRing.seeded (model (3 / 4) (7 / 4)) _ Chains.FrustratedLadder.Jx_3_4_Jperp_7_4_valid

/-- The frustrated two-leg spin-½ Heisenberg ladder, `J× = 3/4`, `J⊥ = 3/2`. -/
theorem Jx_3_4_Jperp_3_2 :
    Record.Seeded (model (3 / 4) (3 / 2)).spectrum 4 26940388e-7 (11 / 2) 4 12360377e-8 28631539e-9 :=
  RPRing.seeded (model (3 / 4) (3 / 2)) _ Chains.FrustratedLadder.Jx_3_4_Jperp_3_2_valid

/-- The frustrated two-leg spin-½ Heisenberg ladder, `J× = 1`, `J⊥ = 3`. -/
theorem Jx_1_Jperp_3 :
    Record.Seeded (model 1 3).spectrum 4 99999999e-2 (27 / 4) 4 6095192e-15 10143168e-14 :=
  RPRing.seeded (model 1 3) _ Chains.FrustratedLadder.Jx_1_Jperp_3_valid

/-- The frustrated two-leg spin-½ Heisenberg ladder, `J× = 1`, `J⊥ = 5/2`. -/
theorem Jx_1_Jperp_5_2 :
    Record.Seeded (model 1 (5 / 2)).spectrum 4 99999999e-2 8 4 6161614e-15 12415776e-14 :=
  RPRing.seeded (model 1 (5 / 2)) _ Chains.FrustratedLadder.Jx_1_Jperp_5_2_valid

/-- The frustrated two-leg spin-½ Heisenberg ladder, `J× = 1`, `J⊥ = 2`. -/
theorem Jx_1_Jperp_2 :
    Record.Seeded (model 1 2).spectrum 4 99999999e-2 (41 / 4) 4 8788917e-15 10513571e-14 :=
  RPRing.seeded (model 1 2) _ Chains.FrustratedLadder.Jx_1_Jperp_2_valid

/-- The frustrated two-leg spin-½ Heisenberg ladder, `J× = 1`, `J⊥ = 7/4`. -/
theorem Jx_1_Jperp_7_4 :
    Record.Seeded (model 1 (7 / 4)).spectrum 4 99999999e-2 (31 / 2) 4 38030341e-14 382135e-13 :=
  RPRing.seeded (model 1 (7 / 4)) _ Chains.FrustratedLadder.Jx_1_Jperp_7_4_valid

/-- The frustrated two-leg spin-½ Heisenberg ladder, `J× = 1`, `J⊥ = 13/8`. -/
theorem Jx_1_Jperp_13_8 :
    Record.Seeded (model 1 (13 / 8)).spectrum 4 75175174e-2 30 4 62898145e-14 68623761e-15 :=
  RPRing.seeded (model 1 (13 / 8)) _ Chains.FrustratedLadder.Jx_1_Jperp_13_8_valid

end Leaderboard.Records.FrustratedLadder
