/-
Copyright (c) 2026 thermal-mpo-gap contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: thermal-mpo-gap contributors
-/
import Leaderboard.FixedEnclosure
import Leaderboard.SpinOneShortTable

/-!
# Chains of trace bounds for the twisted spin-1 rings

Two steps bound the shifted twisted traces `zs κ b g n = e^{-bκn} Z_n(b, g)` of the spin-1
Heisenberg ring at a new length or a new inverse temperature:

* `zs_le_of_next`: a table at the lengths `4, …, m` and the inverse temperature `b` bounds the
  traces at one more length and the same `b` from above (`NextLength.trace_bounds`, with the
  sector representation `exists_ion_approx`);
* `zs_mem_of_enclosure`, `zs_mem_of_fixed`: eigenvalue windows of the ring of `n` sites and a
  bound at `β'` enclose the trace at `β ≥ β'` (`LevelEnclosure.gibbsTrace_mem`,
  `FixedEnclosure.gibbsTrace_mem`).

Alternating them reaches rings whose spectrum is known only in part: the bound of the first
step is the `U` of the second. The tables are built from rows (`shortRow`, `enclosureRow`,
`fixedRow`).
-/

open Finset Real Matrix

namespace Leaderboard.SpinOneTraceChain

open CertifiedGaps CertifiedGaps.Spectral CertifiedGaps.SpinOneHeisenberg TailEnclosure
open Leaderboard.SpinOneShortTable

/-- The shifted twisted trace `e^{-bκn} Z_n(b, g)`. -/
noncomputable def zs (κ b : ℚ) (g : Fin 3) (n : ℕ) : ℝ :=
  shiftedTrace b κ n (traces60 cTwistedPartitionFunction g n b)

theorem zs_eq_gibbsTrace (κ b : ℚ) (g : Fin 3) (n : ℕ) :
    zs κ b g n = Real.exp (-((b : ℝ) * ((κ * n : ℚ) : ℝ))) * gibbsTrace (ham g n) b := by
  rw [gibbsTrace_ham, zs, shiftedTrace]
  push_cast
  ring_nf

theorem zs_eq_pow (κ b : ℚ) (g : Fin 3) (n : ℕ) :
    zs κ b g n =
      Real.exp (-((b : ℝ) * κ)) ^ n * traces60 cTwistedPartitionFunction g n b :=
  shiftedTrace_eq_pow _ _ n _

/-- **A new inverse temperature.** For a valid enclosure with the shift `κ n`, window counts
of the ring of `n` sites with the twist `g`, and `zs κ β' g n ≤ U`, the trace at `β` lies in
`[lo, hi]`. -/
theorem zs_mem_of_enclosure {C : LevelEnclosure} (hC : C.Valid) {κ : ℚ} {g : Fin 3} {n : ℕ}
    (hs : C.shift = κ * n)
    (hcount : ∀ l ∈ C.levels, l.m ≤ (window (ham_isHermitian g n).eigenvalues l.c l.ρ).card)
    (hU : zs κ C.β' g n ≤ C.U) :
    (C.lo : ℝ) ≤ zs κ C.β g n ∧ zs κ C.β g n ≤ C.hi := by
  rw [zs_eq_gibbsTrace, ← hs] at hU ⊢
  exact LevelEnclosure.gibbsTrace_mem hC (ham_isHermitian g n) hcount hU

/-- **A new inverse temperature, in fixed-point arithmetic.** For a valid enclosure with the
shift `κ n`, window counts of the ring of `n` sites with the twist `g`, and `zs κ β' g n ≤ U`,
the trace at `β` lies in `[lo, hi]`. -/
theorem zs_mem_of_fixed {C : FixedEnclosure} (hC : C.Valid) {κ b b' : ℚ} {g : Fin 3} {n : ℕ}
    (hs : C.s = κ * n) (hb : C.β = b) (hb' : C.β' = b')
    (hcount : ∀ w ∈ C.windows,
      w.m ≤ (window (ham_isHermitian g n).eigenvalues (w.c C.S) (w.ρ C.S)).card)
    (hU : zs κ b' g n ≤ C.U) :
    (C.lo : ℝ) ≤ zs κ b g n ∧ zs κ b g n ≤ C.hi := by
  subst hb hb'
  rw [zs_eq_gibbsTrace, ← hs] at hU ⊢
  exact FixedEnclosure.gibbsTrace_mem hC (ham_isHermitian g n) hcount hU

/-- **A new length.** If the traces at the inverse temperature `b > 0` obey a table strictly,
they are at most `traceHi` at the length `next`. -/
theorem zs_le_of_next {N : NextLength} {table : TraceBounds 2} {next : ℕ}
    {capFilter : Fin 3 → ℕ × List ℚ} {cap : Fin 3 → ℚ} {upper : Fin 3 → ℕ × List ℚ}
    {lower : Fin 3 → Option (ℕ × List ℚ)}
    (hN : N = ⟨SectorScheme.ion, table, next, capFilter, cap, upper, lower⟩) (hV : N.Valid)
    {κ b : ℚ} (hb : 0 < b) (hlen : ∀ n ∈ table.lengths, 2 ≤ n) (hnext : 2 ≤ next)
    (htab : table.HoldsStrict (zs κ b)) {g : Fin 3} {U : ℚ}
    (hU : NextLength.traceHi ⟨SectorScheme.ion, table, next, capFilter, cap, upper, lower⟩ g =
      some U) :
    zs κ b g next ≤ U := by
  subst hN
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hns : ∀ n ∈ table.lengths.toFinset ∪ {next}, 2 ≤ n := by
    intro n hn
    rcases mem_union.1 hn with h | h
    · exact hlen n (List.mem_toFinset.1 h)
    · rw [mem_singleton.1 h]; exact hnext
  have happ : SectorApprox SectorScheme.ion (zs κ b) (table.lengths.toFinset ∪ {next}) := by
    refine (SectorApprox.scale (exists_ion_approx hb' _ hns)
      (Real.exp_pos (-((b : ℝ) * κ)))).congr fun g n _ ↦ ?_
    fin_cases g
    · exact (zs_eq_pow κ b 0 n).symm
    · exact (zs_eq_pow κ b 1 n).symm
    · exact (zs_eq_pow κ b 2 n).symm
  exact (NextLength.trace_bounds hV happ htab g U).2 hU

/-! ### Rows of tables -/

/-- The row of a complete ring: centers `c g` with the accepted error `ε`. -/
def shortRow (n : ℕ) (c : Fin 3 → ℚ) (ε : ℚ) : ℕ × (Fin 3 → ℚ × ℚ) :=
  (n, fun g ↦ (c g - ε, c g + ε))

/-- The row of a ring bounded by enclosures `C g`, widened by `μ`. -/
def enclosureRow (n : ℕ) (C : Fin 3 → LevelEnclosure) (μ : ℚ) : ℕ × (Fin 3 → ℚ × ℚ) :=
  (n, fun g ↦ ((C g).lo - μ, (C g).hi + μ))

/-- The row of a ring bounded by fixed-point enclosures `C g`, widened by `μ`. -/
def fixedRow (n : ℕ) (C : Fin 3 → FixedEnclosure) (μ : ℚ) : ℕ × (Fin 3 → ℚ × ℚ) :=
  (n, fun g ↦ ((C g).lo - μ, (C g).hi + μ))

/-- A short row holds strictly for values within `εt < ε` of the centers. -/
theorem shortRow_holds {n : ℕ} {c : Fin 3 → ℚ} {ε εt : ℚ} (hε : εt < ε) {Z : Fin 3 → ℕ → ℝ}
    (h : ∀ g, |Z g n - c g| ≤ εt) (g : Fin 3) :
    (((shortRow n c ε).2 g).1 : ℝ) < Z g (shortRow n c ε).1 ∧
      Z g (shortRow n c ε).1 < ((shortRow n c ε).2 g).2 := by
  have a := abs_le.1 (h g)
  have hε' : (εt : ℝ) < ε := by exact_mod_cast hε
  simp only [shortRow]
  push_cast
  constructor <;> linarith

/-- An enclosure row holds strictly for values in the enclosures, if `μ > 0`. -/
theorem enclosureRow_holds {n : ℕ} {C : Fin 3 → LevelEnclosure} {μ : ℚ} (hμ : 0 < μ)
    {Z : Fin 3 → ℕ → ℝ} (h : ∀ g, ((C g).lo : ℝ) ≤ Z g n ∧ Z g n ≤ (C g).hi) (g : Fin 3) :
    (((enclosureRow n C μ).2 g).1 : ℝ) < Z g (enclosureRow n C μ).1 ∧
      Z g (enclosureRow n C μ).1 < ((enclosureRow n C μ).2 g).2 := by
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  simp only [enclosureRow]
  push_cast
  constructor <;> linarith [(h g).1, (h g).2]

/-- A fixed-point row holds strictly for values in the enclosures, if `μ > 0`. -/
theorem fixedRow_holds {n : ℕ} {C : Fin 3 → FixedEnclosure} {μ : ℚ} (hμ : 0 < μ)
    {Z : Fin 3 → ℕ → ℝ} (h : ∀ g, ((C g).lo : ℝ) ≤ Z g n ∧ Z g n ≤ (C g).hi) (g : Fin 3) :
    (((fixedRow n C μ).2 g).1 : ℝ) < Z g (fixedRow n C μ).1 ∧
      Z g (fixedRow n C μ).1 < ((fixedRow n C μ).2 g).2 := by
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  simp only [fixedRow]
  push_cast
  constructor <;> linarith [(h g).1, (h g).2]

end Leaderboard.SpinOneTraceChain
