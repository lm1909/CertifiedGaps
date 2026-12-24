/-
Copyright (c) 2026 thermal-mpo-gap contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: thermal-mpo-gap contributors
-/
import Leaderboard.Records.SpinOneHeisenberg
import Leaderboard.SpinOneLevelSeedChecks

/-!
# The spin-1 gap for `L ≥ 56` from eigenvalue windows of rings of at most 14 sites

The record `Records.SpinOneHeisenberg.partial_spectra` proves `Δ_L > log(22.864973)/(667/32)
≈ 0.1501` for every even `L ≥ 56` from the two seed inequalities at `(56, 667/32)`. Here the seed
inequalities are proved from three finite hypotheses about the twisted rings (twists `1, P, C`,
shift `κ = 1401483/10⁶` per site):

* `ShortTables`: the shifted traces `e^{-bκn} Z_n(b, g)` of the rings of `n = 4, 6, 8` sites at
  `b = 2, 3, 4` lie within `10⁻⁸` of `shortCenter b n g` (27 numbers);
* `LevelCounts`: every window of `win g n`, `n = 4, …, 14`, contains at least its listed number
  of eigenvalues of the ring of `n` sites with the twist `g`;
* `Trial`: the ring of 112 sites has an eigenvalue below `-112 κ`.

The proof is a chain. At `β' = 2` the table of the rings of `4, 6, 8` sites bounds the traces of
the ring of 10 sites from above (`NextLength`), and the windows of that ring then enclose its
traces at `β = 3, 4, 29/2` (`FixedEnclosure`: the levels outside the windows weigh at most
`(U - listed')^{β/β'}`). The same two steps give the ring of 12 sites from `β' = 3` and the ring
of 14 sites from `β' = 4`. The resulting table at `β₀ = 29/2` is the table of the lifted seed
`seed56` (`CertifiedGaps.LiftedSeed`), whose conditions the kernel checks, and
`LiftedSeed.purities` gives the two seed inequalities at `β = (23/16) β₀ = 667/32`.

Nothing here checks the three hypotheses. `code/models/spin1_level_seed/check.jl` certifies them
in interval arithmetic.
-/

open Finset Real Matrix

namespace Leaderboard.SpinOneLevelSeed

open CertifiedGaps CertifiedGaps.Spectral CertifiedGaps.SpinOneHeisenberg TailEnclosure
open Leaderboard.SpinOneShortTable Leaderboard.SpinOneTraceChain

/-! ### The hypotheses -/

/-- **The traces of the complete rings.** The shifted traces of the rings of `4, 6, 8` sites at
`b = 2, 3, 4` lie within `10⁻⁸` of `shortCenter b n g`. -/
def ShortTables : Prop :=
  ∀ b ∈ ([2, 3, 4] : List ℚ), ∀ n ∈ [4, 6, 8], ∀ g : Fin 3,
    |zs kappa b g n - shortCenter b n g| ≤ 1 / 10 ^ 8

/-- **The window counts.** Every listed window of the rings of `4, …, 14` sites with the twists
`1, P, C` contains at least `m` eigenvalues of the twisted ring Hamiltonian. -/
def LevelCounts : Prop :=
  ∀ n ∈ [4, 6, 8, 10, 12, 14], ∀ g : Fin 3, ∀ w ∈ win g n,
    w.m ≤ (window (ham_isHermitian g n).eigenvalues (w.c scale) (w.ρ scale)).card

/-- **The trial state.** The ring of 112 sites has an eigenvalue below `-112 κ`. -/
def Trial : Prop := ∃ m, spectrum 112 m < -(1401483 / 10 ^ 6 * 112)

/-! ### Parameters of the enclosures -/

theorem encl_s (n bn bd bn' bd' p q : ℕ) (U T lo hi : Fin 3 → ℚ) (g : Fin 3) :
    (encl n bn bd bn' bd' p q U T lo hi g).s = kappa * n := by
  simp only [encl, FixedEnclosure.s, shiftN, scale, kappa]
  push_cast
  ring

theorem encl_β (n bn bd bn' bd' p q : ℕ) (U T lo hi : Fin 3 → ℚ) (g : Fin 3) :
    (encl n bn bd bn' bd' p q U T lo hi g).β = bn / bd := rfl

theorem encl_β' (n bn bd bn' bd' p q : ℕ) (U T lo hi : Fin 3 → ℚ) (g : Fin 3) :
    (encl n bn bd bn' bd' p q U T lo hi g).β' = bn' / bd' := rfl

/-- An enclosure `encl n …` encloses the trace of the ring of `n` sites. -/
theorem encl_mem {n bn bd bn' bd' p q : ℕ} {U T lo hi : Fin 3 → ℚ} {g : Fin 3} {b b' : ℚ}
    (hV : (encl n bn bd bn' bd' p q U T lo hi g).Valid) (hb : (bn : ℚ) / bd = b)
    (hb' : (bn' : ℚ) / bd' = b')
    (hcount : ∀ w ∈ win g n,
      w.m ≤ (window (ham_isHermitian g n).eigenvalues (w.c scale) (w.ρ scale)).card)
    (hU : zs kappa b' g n ≤ U g) :
    ((encl n bn bd bn' bd' p q U T lo hi g).lo : ℝ) ≤ zs kappa b g n ∧
      zs kappa b g n ≤ (encl n bn bd bn' bd' p q U T lo hi g).hi :=
  zs_mem_of_fixed hV (encl_s ..) ((encl_β ..).trans hb) ((encl_β' ..).trans hb') hcount hU

/-- A complete ring obeys its row. -/
theorem short_holds (hs : ShortTables) {b : ℚ} (hb : b ∈ ([2, 3, 4] : List ℚ)) {n : ℕ}
    (hn : n ∈ [4, 6, 8]) (g : Fin 3) :
    (((shortRow n (shortCenter b n) accepted).2 g).1 : ℝ) <
        zs kappa b g (shortRow n (shortCenter b n) accepted).1 ∧
      zs kappa b g (shortRow n (shortCenter b n) accepted).1 <
        ((shortRow n (shortCenter b n) accepted).2 g).2 :=
  shortRow_holds (εt := 1 / 10 ^ 8) (by norm_num [accepted]) (fun g ↦ by
    have := hs b hb n hn g
    refine this.trans (le_of_eq ?_)
    norm_num) g

theorem margin_pos : 0 < margin := by norm_num [margin]

/-! ### The ring of ten sites, from `β' = 2` -/

theorem table10_holds (hs : ShortTables) : table10.HoldsStrict (zs kappa 2) := by
  refine holdsStrict_tableOfRows fun r hr g ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact short_holds hs (by simp) (by simp) g
  · exact short_holds hs (by simp) (by simp) g
  · exact short_holds hs (by simp) (by simp) g

theorem upper10_le (hs : ShortTables) (g : Fin 3) : zs kappa 2 g 10 ≤ upper10 g := by
  obtain ⟨U, hU, hle⟩ := (next10_traceHi g).exists
  have := zs_le_of_next (N := next10) rfl next10_valid (κ := kappa) (b := 2) (by norm_num)
    (by decide) (by norm_num) (table10_holds hs) hU
  exact this.trans (by exact_mod_cast hle)

theorem mid10b3_mem (hs : ShortTables) (hl : LevelCounts) (g : Fin 3) :
    ((mid10b3 g).lo : ℝ) ≤ zs kappa 3 g 10 ∧ zs kappa 3 g 10 ≤ (mid10b3 g).hi :=
  encl_mem (mid10b3_valid g) (by norm_num) (by norm_num) (hl 10 (by simp) g) (upper10_le hs g)

theorem mid10b4_mem (hs : ShortTables) (hl : LevelCounts) (g : Fin 3) :
    ((mid10b4 g).lo : ℝ) ≤ zs kappa 4 g 10 ∧ zs kappa 4 g 10 ≤ (mid10b4 g).hi :=
  encl_mem (mid10b4_valid g) (by norm_num) (by norm_num) (hl 10 (by simp) g) (upper10_le hs g)

theorem fin10_mem (hs : ShortTables) (hl : LevelCounts) (g : Fin 3) :
    ((fin10 g).lo : ℝ) ≤ zs kappa (29 / 2) g 10 ∧ zs kappa (29 / 2) g 10 ≤ (fin10 g).hi :=
  encl_mem (fin10_valid g) (by norm_num) (by norm_num) (hl 10 (by simp) g) (upper10_le hs g)

/-! ### The ring of twelve sites, from `β' = 3` -/

theorem table12_holds (hs : ShortTables) (hl : LevelCounts) :
    table12.HoldsStrict (zs kappa 3) := by
  refine holdsStrict_tableOfRows fun r hr g ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact short_holds hs (by simp) (by simp) g
  · exact short_holds hs (by simp) (by simp) g
  · exact short_holds hs (by simp) (by simp) g
  · exact fixedRow_holds margin_pos (mid10b3_mem hs hl) g

theorem upper12_le (hs : ShortTables) (hl : LevelCounts) (g : Fin 3) :
    zs kappa 3 g 12 ≤ upper12 g := by
  obtain ⟨U, hU, hle⟩ := (next12_traceHi g).exists
  have := zs_le_of_next (N := next12) rfl next12_valid (κ := kappa) (b := 3) (by norm_num)
    (by decide) (by norm_num) (table12_holds hs hl) hU
  exact this.trans (by exact_mod_cast hle)

theorem mid12b4_mem (hs : ShortTables) (hl : LevelCounts) (g : Fin 3) :
    ((mid12b4 g).lo : ℝ) ≤ zs kappa 4 g 12 ∧ zs kappa 4 g 12 ≤ (mid12b4 g).hi :=
  encl_mem (mid12b4_valid g) (by norm_num) (by norm_num) (hl 12 (by simp) g)
    (upper12_le hs hl g)

theorem fin12_mem (hs : ShortTables) (hl : LevelCounts) (g : Fin 3) :
    ((fin12 g).lo : ℝ) ≤ zs kappa (29 / 2) g 12 ∧ zs kappa (29 / 2) g 12 ≤ (fin12 g).hi :=
  encl_mem (fin12_valid g) (by norm_num) (by norm_num) (hl 12 (by simp) g) (upper12_le hs hl g)

/-! ### The ring of fourteen sites, from `β' = 4` -/

theorem table14_holds (hs : ShortTables) (hl : LevelCounts) :
    table14.HoldsStrict (zs kappa 4) := by
  refine holdsStrict_tableOfRows fun r hr g ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact short_holds hs (by simp) (by simp) g
  · exact short_holds hs (by simp) (by simp) g
  · exact short_holds hs (by simp) (by simp) g
  · exact fixedRow_holds margin_pos (mid10b4_mem hs hl) g
  · exact fixedRow_holds margin_pos (mid12b4_mem hs hl) g

theorem upper14_le (hs : ShortTables) (hl : LevelCounts) (g : Fin 3) :
    zs kappa 4 g 14 ≤ upper14 g := by
  obtain ⟨U, hU, hle⟩ := (next14_traceHi g).exists
  have := zs_le_of_next (N := next14) rfl next14_valid (κ := kappa) (b := 4) (by norm_num)
    (by decide) (by norm_num) (table14_holds hs hl) hU
  exact this.trans (by exact_mod_cast hle)

theorem fin14_mem (hs : ShortTables) (hl : LevelCounts) (g : Fin 3) :
    ((fin14 g).lo : ℝ) ≤ zs kappa (29 / 2) g 14 ∧ zs kappa (29 / 2) g 14 ≤ (fin14 g).hi :=
  encl_mem (fin14_valid g) (by norm_num) (by norm_num) (hl 14 (by simp) g) (upper14_le hs hl g)

/-! ### The complete rings at `β₀ = 29/2`, from `β' = 4` -/

/-- The bound at `β' = 4` of a complete ring. -/
theorem short_le (hs : ShortTables) {n : ℕ} (hn : n ∈ [4, 6, 8]) (g : Fin 3) :
    zs kappa 4 g n ≤ ((shortCenter 4 n g + 1 / 10 ^ 8 : ℚ) : ℝ) := by
  have := (abs_le.1 (hs 4 (by simp) n hn g)).2
  push_cast
  linarith

theorem fin4_mem (hs : ShortTables) (hl : LevelCounts) (g : Fin 3) :
    ((fin4 g).lo : ℝ) ≤ zs kappa (29 / 2) g 4 ∧ zs kappa (29 / 2) g 4 ≤ (fin4 g).hi :=
  encl_mem (fin4_valid g) (by norm_num) (by norm_num) (hl 4 (by simp) g)
    (short_le hs (by simp) g)

theorem fin6_mem (hs : ShortTables) (hl : LevelCounts) (g : Fin 3) :
    ((fin6 g).lo : ℝ) ≤ zs kappa (29 / 2) g 6 ∧ zs kappa (29 / 2) g 6 ≤ (fin6 g).hi :=
  encl_mem (fin6_valid g) (by norm_num) (by norm_num) (hl 6 (by simp) g)
    (short_le hs (by simp) g)

theorem fin8_mem (hs : ShortTables) (hl : LevelCounts) (g : Fin 3) :
    ((fin8 g).lo : ℝ) ≤ zs kappa (29 / 2) g 8 ∧ zs kappa (29 / 2) g 8 ≤ (fin8 g).hi :=
  encl_mem (fin8_valid g) (by norm_num) (by norm_num) (hl 8 (by simp) g)
    (short_le hs (by simp) g)

/-! ### The table at `β₀ = 29/2` and the seed -/

/-- **The trace table at `β₀ = 29/2`** on the rings of `4, …, 14` sites. -/
theorem table0_holds (hs : ShortTables) (hl : LevelCounts) :
    table0.HoldsStrict (zs kappa (29 / 2)) := by
  refine holdsStrict_tableOfRows fun r hr g ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedRow_holds margin_pos (fin4_mem hs hl) g
  · exact fixedRow_holds margin_pos (fin6_mem hs hl) g
  · exact fixedRow_holds margin_pos (fin8_mem hs hl) g
  · exact fixedRow_holds margin_pos (fin10_mem hs hl) g
  · exact fixedRow_holds margin_pos (fin12_mem hs hl) g
  · exact fixedRow_holds margin_pos (fin14_mem hs hl) g

/-- The table at `β₀` in the form of the lifted seed. -/
theorem seed56_holds (hs : ShortTables) (hl : LevelCounts) :
    seed56.table.HoldsStrict
      (fun g n ↦ shiftedTrace seed56.beta seed56.kappa n
        (traces60 cTwistedPartitionFunction g n seed56.beta)) := by
  rw [show seed56.beta = 29 / 2 from rfl, show seed56.kappa = kappa from rfl,
    show seed56.table = table0 from rfl]
  exact table0_holds hs hl

/-- The lifted length `k = q r = 28`. -/
theorem seed56_k : seed56.k = 28 := rfl

/-- The lifted temperature `b = (23/16) β₀ = 667/32`. -/
theorem seed56_liftBeta : seed56.liftBeta = 667 / 32 := by
  norm_num [seed56, LiftedSeed.liftBeta]

theorem seed56_lengths₀ : ∀ n ∈ seed56.lengths₀, 2 ≤ n := by decide

theorem seed56_lengths₁ : ∀ n ∈ seed56.lengths₁, 2 ≤ n := by decide

/-- The trial energy in the form of the lifted seed. -/
theorem seed56_trial (ht : Trial) :
    ∃ m, spectrum (4 * seed56.k) m < -((seed56.kappa : ℝ) * ((4 * seed56.k : ℕ) : ℝ)) := by
  obtain ⟨m, hm⟩ := ht
  rw [show 4 * seed56.k = 112 from rfl, show seed56.kappa = kappa from rfl]
  refine ⟨m, lt_of_lt_of_eq hm ?_⟩
  norm_num [kappa]

/-- The seed inequalities of a record from the purities in the form of `LiftedSeed.purities`,
for a lifted length `k` with `2 k = n`. Stated with variables so that no numeral is compared by
unfolding. -/
theorem seedBounds_of_purities {n k : ℕ} (hk : 2 * k = n) {β s t : ℚ} {x a b : ℝ} (hx : x = β)
    (ha : a ≤ s) (hb : b ≤ t)
    (h1 : 1 - a ≤ traces60 cTwistedPartitionFunction 0 (4 * k) x /
      traces60 cTwistedPartitionFunction 0 (2 * k) x ^ 2)
    (h2 : 1 - b ≤ traces60 cTwistedPartitionFunction 0 (4 * k) (2 * x) /
      traces60 cTwistedPartitionFunction 0 (4 * k) x ^ 2) :
    SeedBounds spectrum n β s t := by
  subst hx hk
  rw [show 4 * k = 2 * (2 * k) by ring] at h1 h2
  simp only [traces60_zero] at h1 h2
  unfold SeedBounds CertifiedGaps.spatialPurity CertifiedGaps.thermalPurity
  rw [partitionFunction_spectrum]
  exact ⟨le_trans (by linarith) h1, le_trans (by linarith) h2⟩

/-- **The seed at `(56, 667/32)` from the three hypotheses.** -/
theorem seedBounds_of_levels (hs : ShortTables) (hl : LevelCounts) (ht : Trial) :
    SeedBounds spectrum 56 (667 / 32) 83823633e-10 16132177e-9 := by
  have hrep : ∀ g, BoltzmannRep (traces60 cTwistedPartitionFunction g seed56.k) := fun g ↦ by
    rw [seed56_k]
    fin_cases g
    · exact boltzmannRep_partitionFunction 28
    · exact boltzmannRep_twistedPartitionFunction 28
    · exact boltzmannRep_gibbsTrace (cTwistedHamiltonian_isHermitian 28)
  have hβ₀ : (0 : ℝ) < ((seed56.beta : ℚ) : ℝ) := by
    rw [show seed56.beta = 29 / 2 from rfl]
    norm_num
  have hβ : (0 : ℝ) < ((seed56.liftBeta : ℚ) : ℝ) := by
    rw [seed56_liftBeta]
    norm_num
  have hpos : 0 < traces60 cTwistedPartitionFunction 0 (2 * seed56.k) seed56.liftBeta := by
    simp only [traces60_zero]
    rw [partitionFunction_eq_gibbsTrace]
    exact gibbsTrace_pos (hamiltonian_isHermitian _) _
  obtain ⟨h1, h2⟩ := LiftedSeed.purities seed56_valid
    (Z := traces60 cTwistedPartitionFunction)
    (sectorApprox_traces60 (exists_ion_approx hβ₀ _ seed56_lengths₀))
    (sectorApprox_traces60 (exists_ion_approx hβ _ seed56_lengths₁))
    (seed56_holds hs hl) hrep (spectrum (4 * seed56.k))
    (fun β ↦ partitionFunction_eq_sum (4 * seed56.k) β) (seed56_trial ht) hpos
  have hs' : ((seed56.spatialDefect : ℚ) : ℝ) ≤ ((83823633e-10 : ℚ) : ℝ) := by
    have : seed56.spatialDefect ≤ 83823633e-10 := by norm_num [seed56]
    exact_mod_cast this
  have ht' : ((seed56.thermalDefect : ℚ) : ℝ) ≤ ((16132177e-9 : ℚ) : ℝ) := by
    have : seed56.thermalDefect ≤ 16132177e-9 := by norm_num [seed56]
    exact_mod_cast this
  exact seedBounds_of_purities (show 2 * seed56.k = 56 from rfl)
    (congrArg (Rat.cast (K := ℝ)) seed56_liftBeta) hs' ht' h1 h2

/-- **The spin-1 gap from eigenvalue windows.** Every even ring of `L ≥ 56` sites has a unique
ground state and `Δ_L > log(22.864973)/(667/32) ≈ 0.1501`, given the traces of the rings of
`4, 6, 8` sites at `β = 2, 3, 4`, the window counts on the rings of `4, …, 14` sites, and one
eigenvalue of the ring of 112 sites below `-112 κ`. -/
theorem gap_fiftysix_of_levels (hs : ShortTables) (hl : LevelCounts) (ht : Trial) :
    UniformGap spectrum 56 22864973e-6 (667 / 32) :=
  (Records.SpinOneHeisenberg.partial_spectra.unconditional (seedBounds_of_levels hs hl ht)).2

end Leaderboard.SpinOneLevelSeed
