/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import Leaderboard.RPRing
import Leaderboard.Models.BilinearBiquadratic
import Leaderboard.Chains.BilinearBiquadratic

/-! # Records: the spin-1 bilinear–biquadratic chain -/

namespace Leaderboard.Records.BilinearBiquadratic

open CertifiedGaps Leaderboard.Models.BilinearBiquadratic

/-- The spin-1 bilinear–biquadratic chain at `θ = -1/20`. The seed defects come from
`code/models/blbq_lifted_seed` (point `theta_m1_20`). -/
theorem theta_m1_20 :
    Record.Seeded (model (-1 / 20)).spectrum 84 22115096e-6 30 84 84849952e-10 16777952e-9 :=
  RPRing.seeded (model (-1 / 20)) _ Chains.BilinearBiquadratic.theta_m1_20_valid

/-- The spin-1 bilinear–biquadratic chain at `θ = -1/10`. The seed defects come from
`code/models/blbq_lifted_seed` (point `theta_m1_10`). -/
theorem theta_m1_10 :
    Record.Seeded (model (-1 / 10)).spectrum 84 40032571e-7 28 84 47310141e-9 73643754e-9 :=
  RPRing.seeded (model (-1 / 10)) _ Chains.BilinearBiquadratic.theta_m1_10_valid

end Leaderboard.Records.BilinearBiquadratic
