/-
Copyright (c) 2026 thermal-mpo-gap contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: thermal-mpo-gap contributors
-/
import Leaderboard.SpinOneLevelSeedData

/-!
# Kernel checks for the spin-1 seed at 56 sites from eigenvalue windows

Every rational and integer condition on the data of `SpinOneLevelSeedData.lean`, each by its own
`decide +kernel` so that the kernel holds one enclosure at a time:

* `next10_valid`, `next10_traceHi` and the same for `12`, `14`: the caps of the sectors and the
  bounds `upper10`, `upper12`, `upper14`;
* `mid10b3_valid`, …, `fin14_valid`: the fixed-point tail enclosures (`FixedEnclosure.Valid`);
* `seed56_valid`: the conditions `LiftedSeed.Valid` of the seed.
-/

namespace Leaderboard.SpinOneLevelSeed

open CertifiedGaps

set_option maxRecDepth 100000

theorem next10_valid : next10.Valid := by decide +kernel

theorem next10_traceHi (g : Fin 3) : OptLE (next10.traceHi g) (upper10 g) := by
  have h : ∀ g : Fin 3, decide (OptLE (next10.traceHi g) (upper10 g)) = true := by
    decide +kernel
  exact of_decide_eq_true (h g)

theorem next12_valid : next12.Valid := by decide +kernel

theorem next12_traceHi (g : Fin 3) : OptLE (next12.traceHi g) (upper12 g) := by
  have h : ∀ g : Fin 3, decide (OptLE (next12.traceHi g) (upper12 g)) = true := by
    decide +kernel
  exact of_decide_eq_true (h g)

theorem next14_valid : next14.Valid := by decide +kernel

theorem next14_traceHi (g : Fin 3) : OptLE (next14.traceHi g) (upper14 g) := by
  have h : ∀ g : Fin 3, decide (OptLE (next14.traceHi g) (upper14 g)) = true := by
    decide +kernel
  exact of_decide_eq_true (h g)

theorem mid10b3_valid0 : (mid10b3 0).Valid := by decide +kernel
theorem mid10b3_valid1 : (mid10b3 1).Valid := by decide +kernel
theorem mid10b3_valid2 : (mid10b3 2).Valid := by decide +kernel

theorem mid10b3_valid (g : Fin 3) : (mid10b3 g).Valid := by
  fin_cases g
  exacts [mid10b3_valid0, mid10b3_valid1, mid10b3_valid2]

theorem mid10b4_valid0 : (mid10b4 0).Valid := by decide +kernel
theorem mid10b4_valid1 : (mid10b4 1).Valid := by decide +kernel
theorem mid10b4_valid2 : (mid10b4 2).Valid := by decide +kernel

theorem mid10b4_valid (g : Fin 3) : (mid10b4 g).Valid := by
  fin_cases g
  exacts [mid10b4_valid0, mid10b4_valid1, mid10b4_valid2]

theorem mid12b4_valid0 : (mid12b4 0).Valid := by decide +kernel
theorem mid12b4_valid1 : (mid12b4 1).Valid := by decide +kernel
theorem mid12b4_valid2 : (mid12b4 2).Valid := by decide +kernel

theorem mid12b4_valid (g : Fin 3) : (mid12b4 g).Valid := by
  fin_cases g
  exacts [mid12b4_valid0, mid12b4_valid1, mid12b4_valid2]

theorem fin4_valid0 : (fin4 0).Valid := by decide +kernel
theorem fin4_valid1 : (fin4 1).Valid := by decide +kernel
theorem fin4_valid2 : (fin4 2).Valid := by decide +kernel

theorem fin4_valid (g : Fin 3) : (fin4 g).Valid := by
  fin_cases g
  exacts [fin4_valid0, fin4_valid1, fin4_valid2]

theorem fin6_valid0 : (fin6 0).Valid := by decide +kernel
theorem fin6_valid1 : (fin6 1).Valid := by decide +kernel
theorem fin6_valid2 : (fin6 2).Valid := by decide +kernel

theorem fin6_valid (g : Fin 3) : (fin6 g).Valid := by
  fin_cases g
  exacts [fin6_valid0, fin6_valid1, fin6_valid2]

theorem fin8_valid0 : (fin8 0).Valid := by decide +kernel
theorem fin8_valid1 : (fin8 1).Valid := by decide +kernel
theorem fin8_valid2 : (fin8 2).Valid := by decide +kernel

theorem fin8_valid (g : Fin 3) : (fin8 g).Valid := by
  fin_cases g
  exacts [fin8_valid0, fin8_valid1, fin8_valid2]

theorem fin10_valid0 : (fin10 0).Valid := by decide +kernel
theorem fin10_valid1 : (fin10 1).Valid := by decide +kernel
theorem fin10_valid2 : (fin10 2).Valid := by decide +kernel

theorem fin10_valid (g : Fin 3) : (fin10 g).Valid := by
  fin_cases g
  exacts [fin10_valid0, fin10_valid1, fin10_valid2]

theorem fin12_valid0 : (fin12 0).Valid := by decide +kernel
theorem fin12_valid1 : (fin12 1).Valid := by decide +kernel
theorem fin12_valid2 : (fin12 2).Valid := by decide +kernel

theorem fin12_valid (g : Fin 3) : (fin12 g).Valid := by
  fin_cases g
  exacts [fin12_valid0, fin12_valid1, fin12_valid2]

theorem fin14_valid0 : (fin14 0).Valid := by decide +kernel
theorem fin14_valid1 : (fin14 1).Valid := by decide +kernel
theorem fin14_valid2 : (fin14 2).Valid := by decide +kernel

theorem fin14_valid (g : Fin 3) : (fin14 g).Valid := by
  fin_cases g
  exacts [fin14_valid0, fin14_valid1, fin14_valid2]

/-! The conditions of `seed56.Valid`, each checked by its own `decide`. -/

theorem seed56_filters : ∀ s : Fin (seed56.low.scheme.m + 1), seed56.low.FilterCheck s := by
  decide +kernel
theorem seed56_masses :
    ∀ s : Fin 3, OptLE (seed56.table.hiS SectorScheme.ion s seed56.q) (seed56.mass s) := by
  decide +kernel
theorem seed56_shapeValid : seed56.ShapeValid := by decide +kernel
theorem seed56_liftValid : seed56.LiftValid := by decide +kernel
theorem seed56_spatialValid : seed56.SpatialValid := by decide +kernel
theorem seed56_thermalValid : seed56.ThermalValid := by decide +kernel

theorem seed56_valid : seed56.Valid :=
  ⟨seed56_filters, seed56_masses, seed56_shapeValid, seed56_liftValid, seed56_spatialValid,
    seed56_thermalValid⟩

end Leaderboard.SpinOneLevelSeed
