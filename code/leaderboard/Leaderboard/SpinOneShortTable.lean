/-
Copyright (c) 2026 thermal-mpo-gap contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: thermal-mpo-gap contributors
-/
import Leaderboard.SpinOneShortTableData
import SeedKernel.Heisenberg.Seed60

/-!
# The spin-1 trace table at `β = 21/2` from short rings at `β' = 3`

`CertifiedGaps.SpinOneHeisenberg.gap_sixty_chain_of_table` proves the gap of the spin-1
Heisenberg ring, `Δ_L > log(1.16321)/(105/4)` for every even `L ≥ 60`, from the hypothesis
`TraceTable60`: nine shifted traces `e^{-b₀κn} Z_n(b₀, g)` at `b₀ = 21/2` on the rings of
`n = 6, 8, 10` sites with the twists `g = 1, P, C`, each within `10⁻⁵` of a printed center.

This file replaces that hypothesis by two smaller ones and no eigenvalue count below a threshold:

* `TraceTable3`: the nine shifted traces at the higher temperature `β' = 3` on the rings of
  `n = 4, 6, 8` sites, within `10⁻⁵` of the centers `center3`;
* `LevelCounts`: for each of the nine rings `n = 6, 8, 10`, `g = 1, P, C`, every window of
  `levelRows` contains at least its listed number of eigenvalues (`51` windows, `115`
  eigenvalues in total). A window count follows from Ritz vectors and a residual bound by
  `TailEnclosure.card_le_card_window`; for the twists `1` and `P` the vectors may be given in
  the `S^z` basis, where the Hamiltonian has integer entries (`card_le_card_window_one`,
  `card_le_card_window_p`).

The proof (`traceTable60_of_short`):

1. the traces of the ring of ten sites at `β' = 3` are bounded above from `TraceTable3` by the
   sector moments of the shorter rings (`NextLength.trace_bounds`, data `next10`);
2. for each ring, the listed levels and the bound `U ≥ e^{-β'κn} Z_n(β', g)` enclose the trace
   at `β = 21/2` (`LevelEnclosure.gibbsTrace_mem`): the levels not listed weigh at most
   `(U - listed')^{7/2}`.

All rational conditions are checked by `decide +kernel`. Nothing here checks `TraceTable3` or
`LevelCounts`; they are hypotheses.
-/

open Finset Real Matrix

namespace Leaderboard.SpinOneShortTable

open CertifiedGaps CertifiedGaps.Spectral CertifiedGaps.SpinOneHeisenberg TailEnclosure

/-! ### The hypotheses -/

/-- **The trace table at `β' = 3`.** The shifted traces `e^{-3κn} Z_n(3, g)`, with
`κ = 700741/500000`, lie within `10⁻⁵` of `center3 g n` for `n = 4, 6, 8` and the twists
`g = 1, P, C`. -/
def TraceTable3 (Zc : ℕ → ℝ → ℝ) : Prop :=
  ∀ n ∈ [4, 6, 8], ∀ g : Fin 3,
    |shiftedTrace 3 (700741 / 500000) n (traces60 Zc g n 3) - center3 g n| ≤ 1 / 10 ^ 5

/-- The ring Hamiltonian with the twist `g = 1, P, C` on its closing bond. -/
noncomputable def ham (g : Fin 3) (n : ℕ) : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ :=
  ![hamiltonian n, twistedHamiltonian n, cTwistedHamiltonian n] g

theorem ham_isHermitian (g : Fin 3) (n : ℕ) : (ham g n).IsHermitian := by
  fin_cases g
  · exact hamiltonian_isHermitian n
  · exact twistedRingHamiltonian_isHermitian SpinOne.exchange_isHermitian
      twistedExchange_isHermitian n
  · exact cTwistedHamiltonian_isHermitian n

theorem gibbsTrace_ham (g : Fin 3) (n : ℕ) (b : ℝ) :
    gibbsTrace (ham g n) b = traces60 cTwistedPartitionFunction g n b := by
  fin_cases g <;> rfl

/-- The eigenvalue windows of the ring of `n ∈ {6, 8, 10}` sites with the twist `g`. -/
def levels (g : Fin 3) (n : ℕ) : List Level :=
  (levelRows.getD ((n - 6) / 2) []).getD g []

/-- **The window counts.** Every listed window `(c - ρ, c + ρ)` of the rings of `6, 8, 10`
sites with the twists `1, P, C` contains at least `m` eigenvalues of the twisted ring
Hamiltonian. -/
def LevelCounts : Prop :=
  ∀ n ∈ [6, 8, 10], ∀ g : Fin 3, ∀ l ∈ levels g n,
    l.m ≤ (window (ham_isHermitian g n).eigenvalues l.c l.ρ).card

/-! ### Window counts from vectors in the `S^z` basis -/

/-- A window count of the untwisted ring from vectors in the `S^z` basis, in which the
Hamiltonian `hamiltonianZ n` has integer entries. -/
theorem card_le_card_window_one {n : ℕ} (hn : n ≠ 1) {k : Type*} [Fintype k]
    (Z : Matrix (Fin n → Fin 3) k ℂ) {c ρ : ℝ} (hρ : 0 ≤ ρ)
    (hZ : ∀ y : k → ℂ, y ≠ 0 →
      nsq (hamiltonianZ n *ᵥ (Z *ᵥ y) - (c : ℂ) • (Z *ᵥ y)) < ρ ^ 2 * nsq (Z *ᵥ y)) :
    Fintype.card k ≤ (window (ham_isHermitian 0 n).eigenvalues c ρ).card :=
  card_le_card_window_of_conj (ham_isHermitian 0 n) (szFrame_conjTranspose_mul_self n)
    (conj_hamiltonian hn) Z hρ hZ

/-- A window count of the `P`-twisted ring from vectors in the `S^z` basis, in which the
Hamiltonian `twistedHamiltonianZ n` has integer entries. -/
theorem card_le_card_window_p {n : ℕ} (hn : n ≠ 1) {k : Type*} [Fintype k]
    (Z : Matrix (Fin n → Fin 3) k ℂ) {c ρ : ℝ} (hρ : 0 ≤ ρ)
    (hZ : ∀ y : k → ℂ, y ≠ 0 →
      nsq (twistedHamiltonianZ n *ᵥ (Z *ᵥ y) - (c : ℂ) • (Z *ᵥ y)) < ρ ^ 2 * nsq (Z *ᵥ y)) :
    Fintype.card k ≤ (window (ham_isHermitian 1 n).eigenvalues c ρ).card :=
  card_le_card_window_of_conj (ham_isHermitian 1 n) (szFrame_conjTranspose_mul_self n)
    (conj_twistedHamiltonian hn) Z hρ hZ

/-! ### The certificates -/

/-- The bound on the shifted trace at `β' = 3`: from the table for `n = 6, 8`, from the
shorter rings for `n = 10`. -/
def bound3 (g : Fin 3) (n : ℕ) : ℚ :=
  if n = 10 then upper10 g else center3 g n + 1 / 10 ^ 5

/-- The tail enclosure of the ring of `n` sites with the twist `g`. -/
def enclosure (g : Fin 3) (n : ℕ) : LevelEnclosure where
  levels := levels g n
  β := 21 / 2
  β' := 3
  p := 7
  q := 2
  shift := 700741 / 500000 * n
  U := bound3 g n
  T := (tailRows.getD ((n - 6) / 2) []).getD g 0
  lo := center60 g n - 1 / 10 ^ 5
  hi := center60 g n + 1 / 10 ^ 5

theorem next10_valid : next10.Valid := by decide +kernel

theorem next10_traceHi (g : Fin 3) : OptLE (next10.traceHi g) (upper10 g) := by
  have h : ∀ g : Fin 3, decide (OptLE (next10.traceHi g) (upper10 g)) = true := by
    decide +kernel
  exact of_decide_eq_true (h g)

theorem enclosure_valid_six (g : Fin 3) : (enclosure g 6).Valid := by
  revert g; decide +kernel

theorem enclosure_valid_eight (g : Fin 3) : (enclosure g 8).Valid := by
  revert g; decide +kernel

theorem enclosure_valid_ten (g : Fin 3) : (enclosure g 10).Valid := by
  revert g; decide +kernel

theorem enclosure_valid {n : ℕ} (hn : n ∈ [6, 8, 10]) (g : Fin 3) : (enclosure g n).Valid := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl
  · exact enclosure_valid_six g
  · exact enclosure_valid_eight g
  · exact enclosure_valid_ten g

/-! ### The reduction -/

/-- The shifted trace is the shifted Gibbs trace of `ham`. -/
theorem shiftedTrace_eq (b : ℚ) (g : Fin 3) (n : ℕ) :
    shiftedTrace b (700741 / 500000) n (traces60 cTwistedPartitionFunction g n b) =
      Real.exp (-((b : ℝ) * ((700741 / 500000 * n : ℚ) : ℝ))) * gibbsTrace (ham g n) b := by
  rw [gibbsTrace_ham, shiftedTrace]
  push_cast
  ring_nf

/-- The traces of the ring of ten sites at `β' = 3` are at most `upper10`. -/
theorem trace_ten_le (h3 : TraceTable3 cTwistedPartitionFunction) (g : Fin 3) :
    shiftedTrace 3 (700741 / 500000) 10 (traces60 cTwistedPartitionFunction g 10 3) ≤
      upper10 g := by
  set s : ℝ := Real.exp (-(3 * (700741 / 500000))) with hs
  have hsh (n : ℕ) (z : ℝ) : shiftedTrace 3 (700741 / 500000) n z = s ^ n * z :=
    shiftedTrace_eq_pow 3 _ n z
  have happ : SectorApprox SectorScheme.ion
      (fun g n ↦ s ^ n * traces60 cTwistedPartitionFunction g n 3)
      (next10.table.lengths.toFinset ∪ {next10.next}) := by
    refine (SectorApprox.scale (exists_ion_approx (by norm_num : (0 : ℝ) < 3)
      (next10.table.lengths.toFinset ∪ {next10.next}) (by decide))
      (Real.exp_pos (-(3 * (700741 / 500000))))).congr fun g n _ ↦ ?_
    fin_cases g <;> rfl
  have htab : next10.table.HoldsStrict
      (fun g n ↦ s ^ n * traces60 cTwistedPartitionFunction g n 3) :=
    TraceBounds.holdsStrict_centered (εt := 1 / 10 ^ 5) (by norm_num) fun n hn g ↦ by
      have := h3 n hn g
      rw [hsh] at this
      refine this.trans (le_of_eq ?_)
      norm_num
  obtain ⟨U, hU, hle⟩ := (next10_traceHi g).exists
  have := (NextLength.trace_bounds next10_valid happ htab g U).2 hU
  rw [hsh]
  exact this.trans (by exact_mod_cast hle)

/-- **The trace table at `β = 21/2` from the table at `β' = 3` and the window counts.** -/
theorem traceTable60_of_short (h3 : TraceTable3 cTwistedPartitionFunction)
    (hlev : LevelCounts) : TraceTable60 cTwistedPartitionFunction := by
  intro n hn g
  have hU : Real.exp (-(((enclosure g n).β' : ℝ) * (enclosure g n).shift)) *
      gibbsTrace (ham g n) (enclosure g n).β' ≤ (enclosure g n).U := by
    have e := shiftedTrace_eq 3 g n
    simp only [enclosure, bound3]
    push_cast at e ⊢
    rw [← e]
    split_ifs with h10
    · subst h10
      exact trace_ten_le h3 g
    · have h468 : n ∈ [4, 6, 8] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn ⊢
        omega
      have := abs_le.1 (h3 n h468 g)
      push_cast
      linarith [this.2]
  obtain ⟨h1, h2⟩ := LevelEnclosure.gibbsTrace_mem (enclosure_valid hn g)
    (ham_isHermitian g n) (hlev n hn g) hU
  have e := shiftedTrace_eq (21 / 2) g n
  simp only [enclosure] at h1 h2
  push_cast at e h1 h2
  rw [← e] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- **The spin-1 gap from short rings.** Every even ring of `L ≥ 60` sites has a unique ground
state and `Δ_L > log(1.16321)/(105/4) ≈ 0.00576`, given the trace table at `β' = 3` on the rings
of `4, 6, 8` sites and the window counts on the rings of `6, 8, 10` sites. -/
theorem gap_sixty_of_short (h3 : TraceTable3 cTwistedPartitionFunction) (hlev : LevelCounts)
    {L : ℕ} (hL : 60 ≤ L) (hLe : Even L) :
    GapGT (spectrum L) (log (116321 / 100000) / (105 / 4)) :=
  gap_sixty_chain_of_table (traceTable60_of_short h3 hlev) hL hLe

end Leaderboard.SpinOneShortTable
