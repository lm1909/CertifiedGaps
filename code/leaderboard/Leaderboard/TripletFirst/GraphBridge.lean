/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertifiedGaps.Heisenberg.Hamiltonian
import CertifiedGaps.Models.DimerizedHeisenbergPhysical
import CertifiedGaps.Models.HeisenbergLadderPhysical
import CertifiedGaps.Models.SpinOneDimerized
import CertifiedGaps.Ring.Conjugation
import Leaderboard.TripletFirst.TripletFirst

/-!
# Bridging `TripletFirst` to the Four Table-I Heisenberg Models

This module constructs explicit `BipartiteHeisenbergGraph` realizations for all four bipartite
Heisenberg spin models in Table I and proves unitary/basis equivalence with their Lean definitions
in `code/lean/CertifiedGaps/`, establishing `FirstExcitedMult _ 3`:

1. `spinOneHeisenberg_firstExcitedMult_three`: `SpinOneHeisenberg.spectrum L` for all even `L ≥ 2`.
2. `heisenbergLadder_firstExcitedMult_three`: `(HeisenbergLadder.model Jperp).spectrum L`
   (and `physicalSpectrum Jperp L`) for `Jperp > 0` and all even `L ≥ 2`.
3. `dimerizedHeisenberg_firstExcitedMult_three`: `(DimerizedHeisenberg.model δ).spectrum L`
   (and `physicalSpectrum δ L`) for `-1 < δ < 1` and all `L ≥ 2`.
4. `spinOneDimerized_firstExcitedMult_three`: `(SpinOneDimerized.model δ).spectrum L`
   for `-1 < δ < 1` and all `L ≥ 2`.
-/

open scoped BigOperators Matrix Kronecker
open CertifiedGaps Matrix

namespace Leaderboard.TripletFirst

/-! ### 1. Generic spectral transfer via characteristic polynomials -/

/-- Equal characteristic polynomials of two complex Hermitian matrices preserve `FirstExcitedMult`. -/
theorem firstExcitedMult_of_charpoly_eq {κ₁ κ₂ : Type*}
    [Fintype κ₁] [DecidableEq κ₁] [Nonempty κ₁]
    [Fintype κ₂] [DecidableEq κ₂] [Nonempty κ₂]
    {H₁ : Matrix κ₁ κ₁ ℂ} {H₂ : Matrix κ₂ κ₂ ℂ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    (hcp : H₁.charpoly = H₂.charpoly) {m : ℕ}
    (hmult : FirstExcitedMult h₂.eigenvalues m) :
    FirstExcitedMult h₁.eigenvalues m := by
  have hroots : (Finset.univ.val.map fun i : κ₁ ↦ (h₁.eigenvalues i : ℂ)) =
      Finset.univ.val.map fun j : κ₂ ↦ (h₂.eigenvalues j : ℂ) := by
    have hr1 := Polynomial.roots_multiset_prod_X_sub_C
      (Finset.univ.val.map fun i : κ₁ ↦ (h₁.eigenvalues i : ℂ))
    have hr2 := Polynomial.roots_multiset_prod_X_sub_C
      (Finset.univ.val.map fun j : κ₂ ↦ (h₂.eigenvalues j : ℂ))
    rw [Multiset.map_map] at hr1 hr2
    rw [← hr1, ← hr2]
    congr 1
    change (∏ i : κ₁, (Polynomial.X - Polynomial.C (h₁.eigenvalues i : ℂ))) =
      ∏ j : κ₂, (Polynomial.X - Polynomial.C (h₂.eigenvalues j : ℂ))
    rw [← h₁.charpoly_eq, ← h₂.charpoly_eq, hcp]
  have hrootsR : (Finset.univ.val.map h₁.eigenvalues) = Finset.univ.val.map h₂.eigenvalues := by
    have hmap := congrArg (Multiset.map Complex.re) hroots
    simpa [Multiset.map_map, Function.comp_def] using hmap
  have hcount : ∀ r : ℝ,
      (Finset.univ.filter fun i : κ₁ ↦ h₁.eigenvalues i = r).card =
      (Finset.univ.filter fun j : κ₂ ↦ h₂.eigenvalues j = r).card := by
    intro r
    have h := congrArg (Multiset.count r) hrootsR
    have hcard_eq : ∀ {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℝ),
        Multiset.count r (Finset.univ.val.map f) =
        (Finset.univ.filter fun i : α ↦ f i = r).card := fun f ↦ by
      rw [Multiset.count_map]
      simp only [Finset.card_def, Finset.filter_val]
      congr 1; ext i; simp [eq_comm]
    rw [← hcard_eq, ← hcard_eq, h]
  obtain ⟨i₀, hi₀, T, hTcard, hi₀T, hTmin⟩ := hmult
  have hc0 : (Finset.univ.filter fun i : κ₁ ↦ h₁.eigenvalues i = h₂.eigenvalues i₀).card = 1 := by
    rw [hcount]
    have : (Finset.univ.filter fun j : κ₂ ↦ h₂.eigenvalues j = h₂.eigenvalues i₀) = {i₀} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ by by_contra hne; linarith [hi₀ j hne], fun h ↦ by rw [h]⟩
    rw [this, Finset.card_singleton]
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hc0
  have hj₀_val : h₁.eigenvalues j₀ = h₂.eigenvalues i₀ := by
    have : j₀ ∈ Finset.univ.filter fun i : κ₁ ↦ h₁.eigenvalues i = h₂.eigenvalues i₀ := by
      rw [hj₀]; simp
    exact (Finset.mem_filter.mp this).2
  have hval_in : ∀ k : κ₁, ∃ l : κ₂, h₁.eigenvalues k = h₂.eigenvalues l := fun k ↦ by
    have hm : h₁.eigenvalues k ∈ Finset.univ.val.map h₁.eigenvalues :=
      Multiset.mem_map_of_mem _ (Finset.mem_univ k)
    rw [hrootsR, Multiset.mem_map] at hm
    obtain ⟨l, _, hl⟩ := hm
    exact ⟨l, hl.symm⟩
  have hj₀_min : ∀ k : κ₁, k ≠ j₀ → h₁.eigenvalues j₀ < h₁.eigenvalues k := by
    intro k hk
    obtain ⟨l, hl⟩ := hval_in k
    rw [hj₀_val, hl]
    refine hi₀ l ?_
    intro hli; apply hk
    have hm : k ∈ Finset.univ.filter fun i : κ₁ ↦ h₁.eigenvalues i = h₂.eigenvalues i₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hl, hli]⟩
    rw [hj₀] at hm; exact Finset.mem_singleton.mp hm
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨j₀, hj₀_min, ∅, rfl, Finset.notMem_empty _, fun j hj ↦ absurd hj (Finset.notMem_empty _)⟩
  · have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨t₀, ht₀⟩ := hTne
    set E₁ := h₂.eigenvalues t₀
    have hT_sub : T ⊆ Finset.univ.filter fun j : κ₂ ↦ h₂.eigenvalues j = E₁ := by
      intro t ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm ?_ ?_⟩
      · exact hTmin t ht t₀ (fun h ↦ hi₀T (h ▸ ht₀))
      · exact hTmin t₀ ht₀ t (fun h ↦ hi₀T (h ▸ ht))
    have hE1_card : m ≤ (Finset.univ.filter fun i : κ₁ ↦ h₁.eigenvalues i = E₁).card := by
      rw [hcount, ← hTcard]; exact Finset.card_le_card hT_sub
    obtain ⟨T', hT'_sub, hT'_card⟩ := Finset.exists_subset_card_eq hE1_card
    have hj₀_not : j₀ ∉ T' := by
      intro hm
      have h1 := (Finset.mem_filter.mp (hT'_sub hm)).2
      have hlt := hi₀ t₀ (fun h ↦ hi₀T (h ▸ ht₀))
      linarith
    refine ⟨j₀, hj₀_min, T', hT'_card, hj₀_not, fun j hj k hk ↦ ?_⟩
    have hj_eq : h₁.eigenvalues j = E₁ := (Finset.mem_filter.mp (hT'_sub hj)).2
    obtain ⟨l, hl⟩ := hval_in k
    rw [hj_eq, hl]
    refine hTmin t₀ ht₀ l ?_
    intro hli; apply hk
    have hm : k ∈ Finset.univ.filter fun i : κ₁ ↦ h₁.eigenvalues i = h₂.eigenvalues i₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hl, hli]⟩
    rw [hj₀] at hm; exact Finset.mem_singleton.mp hm

/-- Transfer `FirstExcitedMult _ 3` from a balanced `BipartiteHeisenbergGraph G` to any complex
Hermitian matrix `H` on `κ` that equals `G.dickeHPhys.map Complex.ofReal` after reindexing `e : κ ≃ G.Dicke`. -/
theorem firstExcitedMult_three_of_reindex_graph {V κ : Type*}
    [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (G : BipartiteHeisenbergGraph V)
    (hbal : (Finset.univ.filter fun x : G.Strand ↦ G.side x.1 = false).card =
      (Finset.univ.filter fun x : G.Strand ↦ G.side x.1 = true).card)
    {H : Matrix κ κ ℂ} (hH : H.IsHermitian) (e : κ ≃ G.Dicke)
    (heq : ∀ a b : κ, H a b = ((G.dickeHPhys (e a) (e b) : ℝ) : ℂ)) :
    FirstExcitedMult hH.eigenvalues 3 := by
  have : Nonempty G.Dicke := ⟨e (Classical.arbitrary κ)⟩
  have hHC : (G.dickeHPhys.map Complex.ofReal).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
    exact congrArg Complex.ofReal (G.dickeHPhys_isHermitian.apply i j)
  have hmultC : FirstExcitedMult hHC.eigenvalues 3 :=
    BipartiteHeisenbergGraph.firstExcitedMult_map_ofReal G.dickeHPhys_isHermitian
      (G.firstExcitedMult_three_of_balanced hbal)
  have hre : H = Matrix.reindex e.symm e.symm (G.dickeHPhys.map Complex.ofReal) := by
    ext a b; simp [Matrix.reindex_apply, Matrix.submatrix_apply, heq]
  have hcp : H.charpoly = (G.dickeHPhys.map Complex.ofReal).charpoly := by
    rw [hre, Matrix.charpoly_reindex]
  exact firstExcitedMult_of_charpoly_eq hH hHC hcp hmultC

/-! ### 2. Explicit Dicke-basis formulas for spin-1/2 (`n = 1`) and spin-1 (`n = 2`) -/

/-- Two-site spin-1/2 exchange `S · S` on `Fin 2 × Fin 2` matches `heisPairPhys2` under
`0 ↦ true, 1 ↦ false`. -/
lemma spinHalf_exchange_eq_heisPairPhys2 (a₁ a₂ b₁ b₂ : Fin 2) :
    (∑ α : Fin 3, SpinHalf.spinHalf α ⊗ₖ SpinHalf.spinHalf α) (a₁, a₂) (b₁, b₂) =
      (BipartiteHeisenbergGraph.heisPairPhys2
        ![decide (a₁ = 0), decide (a₂ = 0)] ![decide (b₁ = 0), decide (b₂ = 0)] : ℂ) := by
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [SpinHalf.spinHalf, BipartiteHeisenbergGraph.heisPairPhys2, Fin.sum_univ_three,
      Matrix.kroneckerMap_apply] <;>
    ring_nf <;> simp [Complex.ext_iff] <;> norm_num

/-- Two-site spin-1 exchange `S · S` in the `S^z` basis (`spinZ`). -/
noncomputable def spinOneExchangeZ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  ∑ α : Fin 3, SpinOne.spinZ α ⊗ₖ SpinOne.spinZ α

/-- Conjugating `SpinOne.exchange` by `szBasis ⊗ szBasis` gives `spinOneExchangeZ`. -/
lemma conj_spinOne_exchange :
    (SpinOne.szBasis ⊗ₖ SpinOne.szBasis)ᴴ * SpinOne.exchange *
      (SpinOne.szBasis ⊗ₖ SpinOne.szBasis) = spinOneExchangeZ := by
  unfold SpinOne.exchange spinOneExchangeZ
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, SpinOne.conj_S]

/-- Entrywise closed form of `spinOneExchangeZ`: diagonal `(x₁ - 1)(x₂ - 1)`, single-step hops
`(x₁ ± 1, x₂ ∓ 1)` equal to `1`, and `0` elsewhere. -/
lemma spinOneExchangeZ_apply (a₁ a₂ b₁ b₂ : Fin 3) :
    spinOneExchangeZ (a₁, a₂) (b₁, b₂) =
      if a₁ = b₁ ∧ a₂ = b₂ then (((a₁.val : ℝ) - 1) * ((a₂.val : ℝ) - 1) : ℂ)
      else if (a₁.val + 1 = b₁.val ∧ b₂.val + 1 = a₂.val) ∨
              (b₁.val + 1 = a₁.val ∧ a₂.val + 1 = b₂.val) then 1
      else 0 := by
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [spinOneExchangeZ, SpinOne.spinZ, Fin.sum_univ_three, Matrix.kroneckerMap_apply] <;>
    ring_nf <;> simp [SpinOne.invSqrtTwo_sq] <;> norm_num

/-- Helper: entrywise formula for a uniform spin-1/2 graph (`∀ v, G.nStrands v = 1`). -/
lemma dickeHPhys_spinHalf {V : Type*} [Fintype V] [DecidableEq V]
    (G : BipartiteHeisenbergGraph V) (hn1 : ∀ v, G.nStrands v = 1) :
    let eD : (V → Fin 2) ≃ G.Dicke :=
      { toFun := fun f ↦ ⟨fun v ↦ if f v = 0 then 1 else 0, fun v ↦ by
          change (if f v = 0 then 1 else 0) ≤ G.nStrands v; rw [hn1 v]; split_ifs <;> norm_num⟩
        invFun := fun a v ↦ if a.1 v = 1 then 0 else 1
        left_inv := fun f ↦ by ext v; generalize hx : f v = x; fin_cases x <;> simp
        right_inv := fun a ↦ by
          apply Subtype.ext; ext v
          have hle : a.1 v ≤ 1 := by simpa [hn1 v] using a.2 v
          change (if (if a.1 v = 1 then (0 : Fin 2) else 1) = 0 then 1 else 0) = a.1 v
          interval_cases (a.1 v) <;> simp }
    ∀ σ τ : V → Fin 2,
      ((G.dickeHPhys (eD σ) (eD τ) : ℝ) : ℂ) =
        ∑ e ∈ Finset.univ.filter (fun p : V × V ↦ G.side p.1 = false ∧ G.side p.2 = true ∧ 0 < G.J p.1 p.2),
          (G.J e.1 e.2 : ℂ) *
            if ∀ w : V, w ≠ e.1 → w ≠ e.2 → σ w = τ w then
              (∑ α : Fin 3, SpinHalf.spinHalf α ⊗ₖ SpinHalf.spinHalf α) (σ e.1, σ e.2) (τ e.1, τ e.2)
            else 0 := by
  intro eD σ τ
  let toStrand : (V → Fin 2) ≃ (G.Strand → Bool) :=
    { toFun := fun f x ↦ decide (f x.1 = 0)
      invFun := fun ρ v ↦ if ρ ⟨v, ⟨0, G.nStrands_pos v⟩⟩ then 0 else 1
      left_inv := fun f ↦ by ext v; generalize hx : f v = x; fin_cases x <;> simp
      right_inv := fun ρ ↦ by
        ext ⟨v, i⟩
        have hi : i = ⟨0, G.nStrands_pos v⟩ := Fin.ext (by have := i.isLt; have := hn1 v; omega)
        subst hi; cases hρ : ρ ⟨v, ⟨0, G.nStrands_pos v⟩⟩ <;> simp [hρ] }
  have hdicke_toStrand : ∀ f : V → Fin 2, G.dickeOf (toStrand f) = eD f := by
    intro f; apply Subtype.ext; ext v
    simp only [BipartiteHeisenbergGraph.dickeOf, BipartiteHeisenbergGraph.vertexWt, eD,
      Equiv.coe_fn_mk, toStrand]
    have huniq : (Finset.univ : Finset (Fin (G.nStrands v))) = {⟨0, G.nStrands_pos v⟩} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (by have := i.isLt; have := hn1 v; omega)
    rw [huniq]
    generalize hx : f v = x; fin_cases x <;> simp
  have hdicke_inj : ∀ f : V → Fin 2,
      Finset.univ.filter (fun ρ : G.Strand → Bool ↦ G.dickeOf ρ = eD f) = {toStrand f} := by
    intro f; ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      ext ⟨v, i⟩
      have hi : i = ⟨0, G.nStrands_pos v⟩ := Fin.ext (by have := i.isLt; have := hn1 v; omega)
      subst hi
      have hv := congrFun (congrArg Subtype.val h) v
      have huniq : (Finset.univ : Finset (Fin (G.nStrands v))) = {⟨0, G.nStrands_pos v⟩} := by
        ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Fin.ext (by have := j.isLt; have := hn1 v; omega)
      simp only [BipartiteHeisenbergGraph.dickeOf, BipartiteHeisenbergGraph.vertexWt, huniq,
        eD, Equiv.coe_fn_mk] at hv
      simp only [toStrand, Equiv.coe_fn_mk]
      generalize hfv : f v = x at hv ⊢
      cases hρ : ρ ⟨v, ⟨0, G.nStrands_pos v⟩⟩ <;> fin_cases x <;> simp_all
    · intro h; rw [h]; exact hdicke_toStrand f
  have hcard1 : ∀ f : V → Fin 2, G.dickeCard (eD f) = 1 := fun f ↦ by
    unfold BipartiteHeisenbergGraph.dickeCard; rw [hdicke_inj f, Finset.card_singleton]
  have hdicke_eq : G.dickeHPhys (eD σ) (eD τ) = G.strandHPhys (toStrand σ) (toStrand τ) := by
    unfold BipartiteHeisenbergGraph.dickeHPhys
    rw [Matrix.mul_apply, Finset.sum_eq_single (toStrand τ)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (toStrand σ)]
      · simp [BipartiteHeisenbergGraph.dickeIso, hdicke_toStrand, hcard1]
      · intro ρ _ hne
        have hnot : G.dickeOf ρ ≠ eD σ := fun h ↦ hne (Finset.mem_singleton.mp (hdicke_inj σ ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        simp [BipartiteHeisenbergGraph.dickeIso, hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro ρ _ hne
      have hnot : G.dickeOf ρ ≠ eD τ := fun h ↦ hne (Finset.mem_singleton.mp (hdicke_inj τ ▸
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      simp [BipartiteHeisenbergGraph.dickeIso, hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdicke_eq]
  unfold BipartiteHeisenbergGraph.strandHPhys BipartiteHeisenbergGraph.orientedPairs
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sum,
    Complex.ofReal_mul]
  refine Finset.sum_bij (fun p _ ↦ (p.1.1, p.2.1)) ?_ ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
  · intro p₁ _ p₂ _ heq
    rcases p₁ with ⟨⟨u₁, i₁⟩, ⟨v₁, j₁⟩⟩
    rcases p₂ with ⟨⟨u₂, i₂⟩, ⟨v₂, j₂⟩⟩
    have hu : u₁ = u₂ := (Prod.mk.inj heq).1
    have hv : v₁ = v₂ := (Prod.mk.inj heq).2
    subst hu; subst hv
    have hi : i₁ = i₂ := Fin.ext (by have := i₁.isLt; have := i₂.isLt; have := hn1 u₁; omega)
    have hj : j₁ = j₂ := Fin.ext (by have := j₁.isLt; have := j₂.isLt; have := hn1 v₁; omega)
    subst hi; subst hj; rfl
  · intro e he
    have h := (Finset.mem_filter.mp he).2
    refine ⟨(⟨e.1, ⟨0, G.nStrands_pos e.1⟩⟩, ⟨e.2, ⟨0, G.nStrands_pos e.2⟩⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  · intro p hp
    congr 1
    unfold liftGate
    have hrest : (∀ k : G.Strand, k ≠ p.1 → k ≠ p.2 → toStrand σ k = toStrand τ k) ↔
        (∀ w : V, w ≠ p.1.1 → w ≠ p.2.1 → σ w = τ w) := by
      constructor
      · intro h w h1 h2
        have := h ⟨w, ⟨0, G.nStrands_pos w⟩⟩ (fun heq ↦ h1 (congrArg Sigma.fst heq))
          (fun heq ↦ h2 (congrArg Sigma.fst heq))
        simp only [toStrand, Equiv.coe_fn_mk] at this
        generalize hsw : σ w = a at this ⊢
        generalize htw : τ w = b at this ⊢
        fin_cases a <;> fin_cases b <;> simp_all
      · intro h ⟨w, i⟩ h1 h2
        have hw1 : w ≠ p.1.1 := fun hw ↦ h1 (Sigma.ext hw (by
          subst w; exact heq_of_eq (Fin.ext (by have := i.isLt; have := p.1.2.isLt; have := hn1 p.1.1; omega))))
        have hw2 : w ≠ p.2.1 := fun hw ↦ h2 (Sigma.ext hw (by
          subst w; exact heq_of_eq (Fin.ext (by have := i.isLt; have := p.2.2.isLt; have := hn1 p.2.1; omega))))
        simp [toStrand, h w hw1 hw2]
    by_cases h1 : ∀ k : G.Strand, k ≠ p.1 → k ≠ p.2 → toStrand σ k = toStrand τ k
    · have h2 : ∀ w : V, w ≠ p.1.1 → w ≠ p.2.1 → σ w = τ w := hrest.mp h1
      rw [if_pos h1, if_pos h2]
      exact (spinHalf_exchange_eq_heisPairPhys2 (σ p.1.1) (σ p.2.1) (τ p.1.1) (τ p.2.1)).symm
    · have h2 : ¬ ∀ w : V, w ≠ p.1.1 → w ≠ p.2.1 → σ w = τ w := fun h ↦ h1 (hrest.mpr h)
      rw [if_neg h1, if_neg h2, Complex.ofReal_zero]

/-- Helper: entrywise formula for a uniform spin-1 graph (`∀ v, G.nStrands v = 2`). -/
lemma dickeHPhys_spinOne {V : Type*} [Fintype V] [DecidableEq V]
    (G : BipartiteHeisenbergGraph V) (hn2 : ∀ v, G.nStrands v = 2) :
    let eD : (V → Fin 3) ≃ G.Dicke :=
      { toFun := fun f ↦ ⟨fun v ↦ (f v).val, fun v ↦ by rw [hn2 v]; exact Nat.le_of_lt_succ (f v).isLt⟩
        invFun := fun a v ↦ ⟨a.1 v, by have := a.2 v; rw [hn2 v] at this; omega⟩
        left_inv := fun f ↦ by ext v; rfl
        right_inv := fun a ↦ by apply Subtype.ext; ext v; rfl }
    ∀ σ τ : V → Fin 3,
      ((G.dickeHPhys (eD σ) (eD τ) : ℝ) : ℂ) =
        ∑ e ∈ Finset.univ.filter (fun p : V × V ↦ G.side p.1 = false ∧ G.side p.2 = true ∧ 0 < G.J p.1 p.2),
          (G.J e.1 e.2 : ℂ) *
            if ∀ w : V, w ≠ e.1 → w ≠ e.2 → σ w = τ w then
              spinOneExchangeZ (σ e.1, σ e.2) (τ e.1, τ e.2)
            else 0 := by
  intro eD σ τ
  -- Compute `(W * M_uv * Wᵀ) (eD σ) (eD τ)` for any edge `u ≠ v`!
  have hsingle_edge : ∀ (u v : V), u ≠ v →
      let M : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ :=
        ∑ i : Fin (G.nStrands u), ∑ j : Fin (G.nStrands v),
          liftGate ⟨u, i⟩ ⟨v, j⟩ BipartiteHeisenbergGraph.heisPairPhys2
      (((G.dickeIso * M * G.dickeIsoᵀ) (eD σ) (eD τ) : ℝ) : ℂ) =
        if ∀ w : V, w ≠ u → w ≠ v → σ w = τ w then
          spinOneExchangeZ (σ u, σ v) (τ u, τ v)
        else 0 := by
    intro u v huv M
    -- Helper: cardinality of configurations matching Dicke label `a` at all vertices is `∏ w, choose 2 (a w)`
    have hlocal_cnt : ∀ (w : V) (m : Fin 3),
        (Finset.univ.filter fun f : Fin (G.nStrands w) → Bool ↦
          (Finset.univ.filter fun i ↦ f i = true).card = m.val).card =
        if m = 1 then 2 else 1 := by
      intro w m
      let ew : Fin (G.nStrands w) ≃ Fin 2 := finCongr (hn2 w)
      let eF : (Fin (G.nStrands w) → Bool) ≃ (Fin 2 → Bool) := Equiv.arrowCongr ew (Equiv.refl Bool)
      have hcard : (Finset.univ.filter fun f : Fin (G.nStrands w) → Bool ↦
            (Finset.univ.filter fun i ↦ f i = true).card = m.val).card =
          (Finset.univ.filter fun f : Fin 2 → Bool ↦
            (Finset.univ.filter fun i ↦ f i = true).card = m.val).card := by
        refine Finset.card_bij (fun f _ ↦ eF f) ?_ ?_ ?_
        · intro f hf
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have h1 := (Finset.mem_filter.mp hf).2
          rw [← h1]
          refine Finset.card_bij (fun i _ ↦ ew.symm i) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
          · intro _ _ _ _ h; exact ew.symm.injective h
          · intro i hi
            exact ⟨ew i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [eF] using (Finset.mem_filter.mp hi).2⟩, by simp⟩
        · intro _ _ _ _ h; exact eF.injective h
        · intro f hf
          refine ⟨eF.symm f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eF.apply_symm_apply f⟩
          have h1 := (Finset.mem_filter.mp hf).2
          rw [← h1]
          refine Finset.card_bij (fun i _ ↦ ew i) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [eF] using (Finset.mem_filter.mp hi).2⟩
          · intro _ _ _ _ h; exact ew.injective h
          · intro i hi
            exact ⟨ew.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩,
              by simp⟩
      rw [hcard]
      fin_cases m <;> decide
    -- Product formula for `dickeCard (eD f)`: `∏ w, (if f w = 1 then 2 else 1)`
    have hdickeCard_prod : ∀ f : V → Fin 3,
        G.dickeCard (eD f) = ∏ w : V, (if f w = 1 then 2 else 1) := by
      intro f
      unfold BipartiteHeisenbergGraph.dickeCard
      let eP : (G.Strand → Bool) ≃ ∀ w : V, Fin (G.nStrands w) → Bool :=
        { toFun := fun ρ w i ↦ ρ ⟨w, i⟩
          invFun := fun g x ↦ g x.1 x.2
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have h1 : (Finset.univ.filter fun ρ : G.Strand → Bool ↦ G.dickeOf ρ = eD f).card =
          (Fintype.piFinset fun w : V ↦ Finset.univ.filter fun g : Fin (G.nStrands w) → Bool ↦
            (Finset.univ.filter fun i ↦ g i = true).card = (f w).val).card := by
        refine Finset.card_bij (fun ρ _ ↦ eP ρ) ?_ ?_ ?_
        · intro ρ hρ
          have h := (Finset.mem_filter.mp hρ).2
          refine Fintype.mem_piFinset.mpr fun w ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          exact congrFun (congrArg Subtype.val h) w
        · intro _ _ _ _ h; exact eP.injective h
        · intro g hg
          refine ⟨eP.symm g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (funext fun w ↦ ?_)⟩,
            eP.apply_symm_apply g⟩
          exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hg w)).2
      rw [h1, Fintype.card_piFinset]
      refine Finset.prod_congr rfl fun w _ ↦ hlocal_cnt w (f w)
    -- Expand `(W * M * Wᵀ) (eD σ) (eD τ)` as `(√(card σ * card τ))⁻¹ * ∑_{ρ₁ ~ σ, ρ₂ ~ τ} M ρ₁ ρ₂`
    have hW_expand : (G.dickeIso * M * G.dickeIsoᵀ) (eD σ) (eD τ) =
        (Real.sqrt (G.dickeCard (eD σ) : ℝ) * Real.sqrt (G.dickeCard (eD τ) : ℝ))⁻¹ *
          ∑ ρ₁ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = eD σ),
            ∑ ρ₂ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = eD τ), M ρ₁ ρ₂ := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ₁ _ ↦ ?_
      by_cases h1 : G.dickeOf ρ₁ = eD σ
      · rw [if_pos h1]
        refine Finset.sum_congr rfl fun ρ₂ _ ↦ ?_
        simp only [BipartiteHeisenbergGraph.dickeIso, Matrix.transpose_apply, h1, ↓reduceIte]
        by_cases h2 : G.dickeOf ρ₂ = eD τ
        · simp only [h2, ↓reduceIte, mul_inv]; ring
        · simp only [h2, ↓reduceIte, mul_zero]
      · rw [if_neg h1]
        refine Finset.sum_eq_zero fun ρ₂ _ ↦ ?_
        simp only [BipartiteHeisenbergGraph.dickeIso, h1, ↓reduceIte, zero_mul]
    -- First handle the case `¬ ∀ w, w ≠ u → w ≠ v → σ w = τ w`: every `M ρ₁ ρ₂ = 0`!
    by_cases hoth : ∀ w : V, w ≠ u → w ≠ v → σ w = τ w
    · rw [if_pos hoth]
      -- Compute the row sum `∑_{ρ₂ ~ τ} M ρ₁ ρ₂` for ANY `ρ₁` with `dickeOf ρ₁ = eD σ`!
      -- Notice every term in `M ρ₁ ρ₂` requires `ρ₁` and `ρ₂` to agree on all `w ≠ u, v`,
      -- so `∑_{ρ₂ ~ τ} M ρ₁ ρ₂` depends ONLY on `σ u, σ v, τ u, τ v`!
      -- Compute it explicitly by splitting `heisPairPhys2 = diag + offdiag`!
      have hrow_val : ∀ ρ₁ : G.Strand → Bool, G.dickeOf ρ₁ = eD σ →
          (∑ ρ₂ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = eD τ), M ρ₁ ρ₂) =
            if σ u = τ u ∧ σ v = τ v then
              (((σ u).val : ℝ) - 1) * (((σ v).val : ℝ) - 1)
            else if ((σ u).val + 1 = (τ u).val ∧ (τ v).val + 1 = (σ v).val) then
              (2 - (σ u).val : ℝ) * ((σ v).val : ℝ) / 2
            else if ((τ u).val + 1 = (σ u).val ∧ (σ v).val + 1 = (τ v).val) then
              ((σ u).val : ℝ) * (2 - (σ v).val : ℝ) / 2
            else 0 := by
        intro ρ₁ hρ₁
        have hwu : G.vertexWt ρ₁ u = (σ u).val := congrFun (congrArg Subtype.val hρ₁) u
        have hwv : G.vertexWt ρ₁ v = (σ v).val := congrFun (congrArg Subtype.val hρ₁) v
        have hwf : ∀ w : V, (Finset.univ.filter fun k : Fin (G.nStrands w) ↦ ρ₁ ⟨w, k⟩ = false).card =
            2 - G.vertexWt ρ₁ w := by
          intro w
          have h := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (G.nStrands w)))) (p := fun k ↦ ρ₁ ⟨w, k⟩ = true)
          simp only [Finset.card_univ, Fintype.card_fin, hn2 w] at h
          have heq : (Finset.univ.filter fun k : Fin (G.nStrands w) ↦ ¬ ρ₁ ⟨w, k⟩ = true) =
              Finset.univ.filter fun k : Fin (G.nStrands w) ↦ ρ₁ ⟨w, k⟩ = false := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
          rw [heq] at h; unfold BipartiteHeisenbergGraph.vertexWt; omega
        -- Same term-by-term sum as in `strandHPos_comm_symProj`!
        simp only [M, Matrix.sum_apply]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := Finset.univ.filter fun ρ ↦ G.dickeOf ρ = eD τ)]
        have hterm : ∀ (i : Fin (G.nStrands u)) (j : Fin (G.nStrands v)),
            (∑ ρ₂ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = eD τ),
              liftGate ⟨u, i⟩ ⟨v, j⟩ BipartiteHeisenbergGraph.heisPairPhys2 ρ₁ ρ₂) =
            (if eD σ = eD τ then
              (if ρ₁ ⟨u, i⟩ = ρ₁ ⟨v, j⟩ then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) else 0) +
            (if ρ₁ ⟨u, i⟩ ≠ ρ₁ ⟨v, j⟩ ∧
                G.dickeOf (Function.update (Function.update ρ₁ ⟨u, i⟩ (ρ₁ ⟨v, j⟩)) ⟨v, j⟩ (ρ₁ ⟨u, i⟩)) = eD τ
             then (1 / 2 : ℝ) else 0) := by
          intro i j
          have hij : (⟨u, i⟩ : G.Strand) ≠ ⟨v, j⟩ := fun h ↦ huv (congrArg Sigma.fst h)
          let ρ₁' := Function.update (Function.update ρ₁ ⟨u, i⟩ (ρ₁ ⟨v, j⟩)) ⟨v, j⟩ (ρ₁ ⟨u, i⟩)
          have hsupp : ∀ ρ₂ : G.Strand → Bool,
              liftGate ⟨u, i⟩ ⟨v, j⟩ BipartiteHeisenbergGraph.heisPairPhys2 ρ₁ ρ₂ =
              (if ρ₂ = ρ₁ then (if ρ₁ ⟨u, i⟩ = ρ₁ ⟨v, j⟩ then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) else 0) +
              (if ρ₁ ⟨u, i⟩ ≠ ρ₁ ⟨v, j⟩ ∧ ρ₂ = ρ₁' then (1 / 2 : ℝ) else 0) := by
            intro ρ₂
            unfold liftGate BipartiteHeisenbergGraph.heisPairPhys2
            by_cases h21 : ρ₂ = ρ₁
            · subst h21
              have hnot : ¬ (ρ₁ ⟨u, i⟩ ≠ ρ₁ ⟨v, j⟩ ∧ ρ₁ = ρ₁') := by
                rintro ⟨hne, heq⟩; have := congrFun heq ⟨v, j⟩; simp [ρ₁'] at this; exact hne this
              simp [hnot]
            · simp only [h21, ↓reduceIte, zero_add]
              by_cases h21' : ρ₂ = ρ₁'
              · subst h21'
                have hrest : ∀ k, k ≠ ⟨u, i⟩ → k ≠ ⟨v, j⟩ → ρ₁ k = ρ₁' k := fun k h1 h2 ↦ by
                  simp [ρ₁', h1, h2]
                by_cases hne : ρ₁ ⟨u, i⟩ ≠ ρ₁ ⟨v, j⟩
                · have hpair_ne : (![ρ₁ ⟨u, i⟩, ρ₁ ⟨v, j⟩] : Fin 2 → Bool) ≠ ![ρ₁' ⟨u, i⟩, ρ₁' ⟨v, j⟩] := by
                    intro heq; have := congrFun heq 1; simp [ρ₁'] at this; exact hne this.symm
                  simp [hrest, hpair_ne, hne, ρ₁', hij, hne.symm]
                · push Not at hne
                  exfalso; apply h21; ext k
                  by_cases hk1 : k = ⟨u, i⟩; subst hk1; simp [ρ₁', hij, hne]
                  by_cases hk2 : k = ⟨v, j⟩; subst hk2; simp [ρ₁', hne]
                  simp [ρ₁', hk1, hk2]
              · simp only [h21', and_false, ↓reduceIte]
                split_ifs with hrest hpair hcond
                · exfalso; apply h21; ext k
                  by_cases hk1 : k = ⟨u, i⟩; subst hk1; exact (congrFun hpair 0).symm
                  by_cases hk2 : k = ⟨v, j⟩; subst hk2; exact (congrFun hpair 1).symm
                  exact (hrest k hk1 hk2).symm
                · exfalso
                  rcases Bool.eq_false_or_eq_true (ρ₁ ⟨u, i⟩) with h1 | h1 <;>
                  rcases Bool.eq_false_or_eq_true (ρ₁ ⟨v, j⟩) with h2 | h2 <;>
                  rcases Bool.eq_false_or_eq_true (ρ₂ ⟨u, i⟩) with h3 | h3 <;>
                  rcases Bool.eq_false_or_eq_true (ρ₂ ⟨v, j⟩) with h4 | h4 <;>
                  simp_all [Matrix.cons_val_zero, Matrix.cons_val_one]
                  · apply h21; ext k
                    by_cases hk1 : k = ⟨u, i⟩; subst hk1; simp [h1, h3]
                    by_cases hk2 : k = ⟨v, j⟩; subst hk2; simp [h2, h4]
                    exact (hrest k hk1 hk2).symm
                  · apply h21'; ext k
                    by_cases hk1 : k = ⟨u, i⟩; subst hk1; simp [ρ₁', hij, h2, h3]
                    by_cases hk2 : k = ⟨v, j⟩; subst hk2; simp [ρ₁', h1, h4]
                    simp [ρ₁', hk1, hk2, (hrest k hk1 hk2).symm]
                  · apply h21'; ext k
                    by_cases hk1 : k = ⟨u, i⟩; subst hk1; simp [ρ₁', hij, h2, h3]
                    by_cases hk2 : k = ⟨v, j⟩; subst hk2; simp [ρ₁', h1, h4]
                    simp [ρ₁', hk1, hk2, (hrest k hk1 hk2).symm]
                  · apply h21; ext k
                    by_cases hk1 : k = ⟨u, i⟩; subst hk1; simp [h1, h3]
                    by_cases hk2 : k = ⟨v, j⟩; subst hk2; simp [h2, h4]
                    exact (hrest k hk1 hk2).symm
                · rfl
                · rfl
          simp_rw [hsupp, Finset.sum_add_distrib, Finset.sum_filter]
          congr 1
          · rw [Finset.sum_eq_single ρ₁]
            · simp [hρ₁]
            · intro ρ₂ _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_single ρ₁']
            · by_cases hne : ρ₁ ⟨u, i⟩ ≠ ρ₁ ⟨v, j⟩ <;> simp [hne]
            · intro ρ₂ _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hterm, Finset.sum_add_distrib]
        -- Compute diagonal sum: `∑_{i, j} (if ρ₁ (u, i) = ρ₁ (v, j) then 1/4 else -1/4) = (σ u - 1)(σ v - 1)`!
        have hdiag_sum : (∑ i : Fin (G.nStrands u), ∑ j : Fin (G.nStrands v),
            if ρ₁ ⟨u, i⟩ = ρ₁ ⟨v, j⟩ then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) =
            (((σ u).val : ℝ) - 1) * (((σ v).val : ℝ) - 1) := by
          have hfac : ∀ (i : Fin (G.nStrands u)) (j : Fin (G.nStrands v)),
              (if ρ₁ ⟨u, i⟩ = ρ₁ ⟨v, j⟩ then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) =
              (if ρ₁ ⟨u, i⟩ = true then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
              (if ρ₁ ⟨v, j⟩ = true then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by
            intro i j; cases ρ₁ ⟨u, i⟩ <;> cases ρ₁ ⟨v, j⟩ <;> norm_num
          simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
          have h1d : ∀ w : V, (∑ i : Fin (G.nStrands w),
              if ρ₁ ⟨w, i⟩ = true then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) =
              (G.vertexWt ρ₁ w : ℝ) - 1 := by
            intro w
            have h := fun i : Fin (G.nStrands w) ↦
              show (if ρ₁ ⟨w, i⟩ = true then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) =
                (if ρ₁ ⟨w, i⟩ = true then (1 : ℝ) else 0) - 1 / 2 by split_ifs <;> ring
            simp_rw [h, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
              Finset.card_univ, Fintype.card_fin, hn2 w]
            unfold BipartiteHeisenbergGraph.vertexWt; push_cast; ring
          rw [h1d u, h1d v, hwu, hwv]
        -- Check `eD σ = eD τ ↔ σ u = τ u ∧ σ v = τ v` (given `hoth`)!
        have heq_iff : eD σ = eD τ ↔ σ u = τ u ∧ σ v = τ v := by
          constructor
          · intro h; have he := eD.injective h; exact ⟨congrFun he u, congrFun he v⟩
          · rintro ⟨hu, hv⟩; congr 1; ext w
            by_cases h1 : w = u; subst h1; exact hu
            by_cases h2 : w = v; subst h2; exact hv
            exact hoth w h1 h2
        -- Compute off-diagonal sum using `hdicke` shifts!
        have hoff_tf : ∀ (i : Fin (G.nStrands u)) (j : Fin (G.nStrands v)),
            ρ₁ ⟨u, i⟩ = true → ρ₁ ⟨v, j⟩ = false →
            (G.dickeOf (Function.update (Function.update ρ₁ ⟨u, i⟩ false) ⟨v, j⟩ true) = eD τ ↔
              (τ u).val + 1 = (σ u).val ∧ (σ v).val + 1 = (τ v).val) := by
          intro i j hi hj
          let x' := Function.update (Function.update ρ₁ ⟨u, i⟩ false) ⟨v, j⟩ true
          have hw_oth : ∀ w, w ≠ u → w ≠ v → G.vertexWt x' w = (τ w).val := fun w h1 h2 ↦ by
            have h0 : G.vertexWt x' w = G.vertexWt ρ₁ w := by
              unfold BipartiteHeisenbergGraph.vertexWt; congr 1; ext k
              have hn1 : (⟨w, k⟩ : G.Strand) ≠ ⟨u, i⟩ := fun h ↦ h1 (congrArg Sigma.fst h)
              have hn2 : (⟨w, k⟩ : G.Strand) ≠ ⟨v, j⟩ := fun h ↦ h2 (congrArg Sigma.fst h)
              simp [x', hn1, hn2]
            rw [h0, congrFun (congrArg Subtype.val hρ₁) w, hoth w h1 h2]; rfl
          have hwu' : G.vertexWt x' u + 1 = (σ u).val := by
            rw [← hwu]; unfold BipartiteHeisenbergGraph.vertexWt
            have hset : (Finset.univ.filter fun k : Fin (G.nStrands u) ↦ x' ⟨u, k⟩ = true) =
                (Finset.univ.filter fun k : Fin (G.nStrands u) ↦ ρ₁ ⟨u, k⟩ = true).erase i := by
              ext k
              have hn2 : (⟨u, k⟩ : G.Strand) ≠ ⟨v, j⟩ := fun h ↦ huv (congrArg Sigma.fst h)
              by_cases hki : k = i; subst hki; simp [x', hn2]
              have hn1 : (⟨u, k⟩ : G.Strand) ≠ ⟨u, i⟩ := fun h ↦ hki (eq_of_heq (Sigma.mk.inj h).2)
              simp [x', hn1, hn2, hki]
            have hmem : i ∈ Finset.univ.filter fun k : Fin (G.nStrands u) ↦ ρ₁ ⟨u, k⟩ = true :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
            rw [hset, Finset.card_erase_add_one hmem]
          have hwv' : G.vertexWt x' v = (σ v).val + 1 := by
            rw [← hwv]; unfold BipartiteHeisenbergGraph.vertexWt
            have hset : (Finset.univ.filter fun k : Fin (G.nStrands v) ↦ x' ⟨v, k⟩ = true) =
                insert j (Finset.univ.filter fun k : Fin (G.nStrands v) ↦ ρ₁ ⟨v, k⟩ = true) := by
              ext k
              have hn1 : (⟨v, k⟩ : G.Strand) ≠ ⟨u, i⟩ := fun h ↦ huv.symm (congrArg Sigma.fst h)
              by_cases hkj : k = j; subst hkj; simp [x']
              have hn2 : (⟨v, k⟩ : G.Strand) ≠ ⟨v, j⟩ := fun h ↦ hkj (eq_of_heq (Sigma.mk.inj h).2)
              simp [x', hn1, hn2, hkj]
            rw [hset, Finset.card_insert_of_notMem (by simp [hj])]
          constructor
          · intro h
            have h1 := congrFun (congrArg Subtype.val h) u
            have h2 := congrFun (congrArg Subtype.val h) v
            simp only [BipartiteHeisenbergGraph.dickeOf, eD, Equiv.coe_fn_mk] at h1 h2
            omega
          · rintro ⟨hu', hv'⟩; apply Subtype.ext; ext w
            change G.vertexWt x' w = (τ w).val
            by_cases h1 : w = u; subst h1; omega
            by_cases h2 : w = v; subst h2; omega
            exact hw_oth w h1 h2
        have hoff_ft : ∀ (i : Fin (G.nStrands u)) (j : Fin (G.nStrands v)),
            ρ₁ ⟨u, i⟩ = false → ρ₁ ⟨v, j⟩ = true →
            (G.dickeOf (Function.update (Function.update ρ₁ ⟨u, i⟩ true) ⟨v, j⟩ false) = eD τ ↔
              (σ u).val + 1 = (τ u).val ∧ (τ v).val + 1 = (σ v).val) := by
          intro i j hi hj
          let x' := Function.update (Function.update ρ₁ ⟨u, i⟩ true) ⟨v, j⟩ false
          have hw_oth : ∀ w, w ≠ u → w ≠ v → G.vertexWt x' w = (τ w).val := fun w h1 h2 ↦ by
            have h0 : G.vertexWt x' w = G.vertexWt ρ₁ w := by
              unfold BipartiteHeisenbergGraph.vertexWt; congr 1; ext k
              have hn1 : (⟨w, k⟩ : G.Strand) ≠ ⟨u, i⟩ := fun h ↦ h1 (congrArg Sigma.fst h)
              have hn2 : (⟨w, k⟩ : G.Strand) ≠ ⟨v, j⟩ := fun h ↦ h2 (congrArg Sigma.fst h)
              simp [x', hn1, hn2]
            rw [h0, congrFun (congrArg Subtype.val hρ₁) w, hoth w h1 h2]; rfl
          have hwu' : G.vertexWt x' u = (σ u).val + 1 := by
            rw [← hwu]; unfold BipartiteHeisenbergGraph.vertexWt
            have hset : (Finset.univ.filter fun k : Fin (G.nStrands u) ↦ x' ⟨u, k⟩ = true) =
                insert i (Finset.univ.filter fun k : Fin (G.nStrands u) ↦ ρ₁ ⟨u, k⟩ = true) := by
              ext k
              have hn2 : (⟨u, k⟩ : G.Strand) ≠ ⟨v, j⟩ := fun h ↦ huv (congrArg Sigma.fst h)
              by_cases hki : k = i; subst hki; simp [x', hn2]
              have hn1 : (⟨u, k⟩ : G.Strand) ≠ ⟨u, i⟩ := fun h ↦ hki (eq_of_heq (Sigma.mk.inj h).2)
              simp [x', hn1, hn2, hki]
            rw [hset, Finset.card_insert_of_notMem (by simp [hi])]
          have hwv' : G.vertexWt x' v + 1 = (σ v).val := by
            rw [← hwv]; unfold BipartiteHeisenbergGraph.vertexWt
            have hset : (Finset.univ.filter fun k : Fin (G.nStrands v) ↦ x' ⟨v, k⟩ = true) =
                (Finset.univ.filter fun k : Fin (G.nStrands v) ↦ ρ₁ ⟨v, k⟩ = true).erase j := by
              ext k
              have hn1 : (⟨v, k⟩ : G.Strand) ≠ ⟨u, i⟩ := fun h ↦ huv.symm (congrArg Sigma.fst h)
              by_cases hkj : k = j; subst hkj; simp [x']
              have hn2 : (⟨v, k⟩ : G.Strand) ≠ ⟨v, j⟩ := fun h ↦ hkj (eq_of_heq (Sigma.mk.inj h).2)
              simp [x', hn1, hn2, hkj]
            have hmem : j ∈ Finset.univ.filter fun k : Fin (G.nStrands v) ↦ ρ₁ ⟨v, k⟩ = true :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
            rw [hset, Finset.card_erase_add_one hmem]
          constructor
          · intro h
            have h1 := congrFun (congrArg Subtype.val h) u
            have h2 := congrFun (congrArg Subtype.val h) v
            simp only [BipartiteHeisenbergGraph.dickeOf, eD, Equiv.coe_fn_mk] at h1 h2
            omega
          · rintro ⟨hu', hv'⟩; apply Subtype.ext; ext w
            change G.vertexWt x' w = (τ w).val
            by_cases h1 : w = u; subst h1; omega
            by_cases h2 : w = v; subst h2; omega
            exact hw_oth w h1 h2
        -- Evaluate the two double sums cleanly!
        have hdiag_part : (∑ i : Fin (G.nStrands u), ∑ j : Fin (G.nStrands v),
            if eD σ = eD τ then (if ρ₁ ⟨u, i⟩ = ρ₁ ⟨v, j⟩ then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) else 0) =
            if σ u = τ u ∧ σ v = τ v then (((σ u).val : ℝ) - 1) * (((σ v).val : ℝ) - 1) else 0 := by
          rw [heq_iff]; split_ifs; exact hdiag_sum; simp
        have hoff_part : (∑ i : Fin (G.nStrands u), ∑ j : Fin (G.nStrands v),
            if ρ₁ ⟨u, i⟩ ≠ ρ₁ ⟨v, j⟩ ∧
               G.dickeOf (Function.update (Function.update ρ₁ ⟨u, i⟩ (ρ₁ ⟨v, j⟩)) ⟨v, j⟩ (ρ₁ ⟨u, i⟩)) = eD τ
            then (1 / 2 : ℝ) else 0) =
            (if (σ u).val + 1 = (τ u).val ∧ (τ v).val + 1 = (σ v).val then
              (2 - (σ u).val : ℝ) * ((σ v).val : ℝ) / 2 else 0) +
            (if (τ u).val + 1 = (σ u).val ∧ (σ v).val + 1 = (τ v).val then
              ((σ u).val : ℝ) * (2 - (σ v).val : ℝ) / 2 else 0) := by
          have hsplit : ∀ i j,
              (if ρ₁ ⟨u, i⟩ ≠ ρ₁ ⟨v, j⟩ ∧
                  G.dickeOf (Function.update (Function.update ρ₁ ⟨u, i⟩ (ρ₁ ⟨v, j⟩)) ⟨v, j⟩ (ρ₁ ⟨u, i⟩)) = eD τ
               then (1 / 2 : ℝ) else 0) =
              (if ρ₁ ⟨u, i⟩ = false ∧ ρ₁ ⟨v, j⟩ = true ∧
                  (σ u).val + 1 = (τ u).val ∧ (τ v).val + 1 = (σ v).val then (1 / 2 : ℝ) else 0) +
              (if ρ₁ ⟨u, i⟩ = true ∧ ρ₁ ⟨v, j⟩ = false ∧
                  (τ u).val + 1 = (σ u).val ∧ (σ v).val + 1 = (τ v).val then (1 / 2 : ℝ) else 0) := by
            intro i j
            cases hi : ρ₁ ⟨u, i⟩ <;> cases hj : ρ₁ ⟨v, j⟩
            · simp
            · simp only [ne_eq, Bool.false_eq_true, not_false_eq_true, true_and, false_and,
                ↓reduceIte, add_zero, hoff_ft i j hi hj]
            · simp only [ne_eq, Bool.true_eq_false, not_false_eq_true, true_and, false_and,
                ↓reduceIte, zero_add, hoff_tf i j hi hj]
            · simp
          simp_rw [hsplit, Finset.sum_add_distrib]
          congr 1
          · by_cases hc : (σ u).val + 1 = (τ u).val ∧ (τ v).val + 1 = (σ v).val
            · simp only [hc, and_true, ↓reduceIte]
              have h1 : ∀ i, (∑ j : Fin (G.nStrands v),
                  if ρ₁ ⟨u, i⟩ = false ∧ ρ₁ ⟨v, j⟩ = true then (1 / 2 : ℝ) else 0) =
                  if ρ₁ ⟨u, i⟩ = false then ((σ v).val : ℝ) / 2 else 0 := fun i ↦ by
                by_cases hi : ρ₁ ⟨u, i⟩ = false
                · simp only [hi, true_and, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                  change (G.vertexWt ρ₁ v : ℝ) * (1 / 2 : ℝ) = _; rw [hwv]; ring
                · simp [hi]
              simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hwf u, hwu]
              rw [Nat.cast_sub (Nat.le_of_lt_succ (σ u).isLt)]; push_cast; ring
            · simp [hc]
          · by_cases hc : (τ u).val + 1 = (σ u).val ∧ (σ v).val + 1 = (τ v).val
            · simp only [hc, and_true, ↓reduceIte]
              have h1 : ∀ i, (∑ j : Fin (G.nStrands v),
                  if ρ₁ ⟨u, i⟩ = true ∧ ρ₁ ⟨v, j⟩ = false then (1 / 2 : ℝ) else 0) =
                  if ρ₁ ⟨u, i⟩ = true then (2 - (σ v).val : ℝ) / 2 else 0 := fun i ↦ by
                by_cases hi : ρ₁ ⟨u, i⟩ = true
                · simp only [hi, true_and, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
                    hwf v, hwv]
                  rw [Nat.cast_sub (Nat.le_of_lt_succ (σ v).isLt)]; push_cast; ring
                · simp [hi]
              simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              change (G.vertexWt ρ₁ u : ℝ) * _ = _; rw [hwu]; ring
            · simp [hc]
        rw [hdiag_part, hoff_part]
        -- The 3 conditions are pairwise mutually exclusive!
        fin_cases (σ u) <;> fin_cases (σ v) <;> fin_cases (τ u) <;> fin_cases (τ v) <;>
          simp <;> norm_num
      -- Plug `hrow_val` into `hW_expand` and cancel the `w ≠ u, v` factors of `dickeCard`!
      rw [hW_expand, Finset.sum_congr rfl fun ρ₁ hρ₁ ↦ hrow_val ρ₁ (Finset.mem_filter.mp hρ₁).2,
        Finset.sum_const, nsmul_eq_mul, spinOneExchangeZ_apply]
      change (((Real.sqrt (G.dickeCard (eD σ) : ℝ) * Real.sqrt (G.dickeCard (eD τ) : ℝ))⁻¹ *
        ((G.dickeCard (eD σ) : ℝ) * _)) : ℂ) = _
      -- Compare `dickeCard (eD σ)` and `dickeCard (eD τ)`: they share `P_rest = ∏_{w ≠ u, v} c(σ w)`!
      let c : Fin 3 → ℕ := fun m ↦ if m = 1 then 2 else 1
      let P_rest : ℕ := ∏ w ∈ Finset.univ.filter (fun w : V ↦ w ≠ u ∧ w ≠ v), c (σ w)
      have hcard_fac : ∀ f : V → Fin 3, (∀ w, w ≠ u → w ≠ v → f w = σ w) →
          G.dickeCard (eD f) = c (f u) * c (f v) * P_rest := by
        intro f hf
        rw [hdickeCard_prod f]
        have huniv : (Finset.univ : Finset V) =
            insert u (insert v (Finset.univ.filter fun w : V ↦ w ≠ u ∧ w ≠ v)) := by
          ext w; by_cases h1 : w = u <;> by_cases h2 : w = v <;> simp [h1, h2]
        rw [huniv, Finset.prod_insert (by simp [huv]), Finset.prod_insert (by simp), mul_assoc]
        congr 1; refine Finset.prod_congr rfl fun w hw ↦ ?_
        have h := (Finset.mem_filter.mp hw).2; rw [hf w h.1 h.2]
      have hcσ := hcard_fac σ (fun _ _ _ ↦ rfl)
      have hcτ := hcard_fac τ (fun w h1 h2 ↦ (hoth w h1 h2).symm)
      have hP_pos : (0 : ℝ) < (P_rest : ℝ) := by
        have : 0 < P_rest := Finset.prod_pos fun w _ ↦ by simp only [c]; split_ifs <;> norm_num
        exact_mod_cast this
      have hratio : (Real.sqrt (G.dickeCard (eD σ) : ℝ) * Real.sqrt (G.dickeCard (eD τ) : ℝ))⁻¹ *
          (G.dickeCard (eD σ) : ℝ) =
          Real.sqrt ((c (σ u) * c (σ v) : ℝ)) / Real.sqrt ((c (τ u) * c (τ v) : ℝ)) := by
        rw [hcσ, hcτ]
        have hc1 : (0 : ℝ) < c (σ u) * c (σ v) := by
          have : 0 < c (σ u) * c (σ v) := by simp only [c]; split_ifs <;> norm_num
          exact_mod_cast this
        have hc2 : (0 : ℝ) < c (τ u) * c (τ v) := by
          have : 0 < c (τ u) * c (τ v) := by simp only [c]; split_ifs <;> norm_num
          exact_mod_cast this
        push_cast
        rw [Real.sqrt_mul hc1.le, Real.sqrt_mul hc2.le]
        have hs1 : Real.sqrt (c (σ u) * c (σ v) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hc1).ne'
        have hs2 : Real.sqrt (c (τ u) * c (τ v) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hc2).ne'
        have hsP : Real.sqrt (P_rest : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hP_pos).ne'
        have hsq1 : Real.sqrt (c (σ u) * c (σ v) : ℝ) ^ 2 = (c (σ u) * c (σ v) : ℝ) := Real.sq_sqrt hc1.le
        have hsqP : Real.sqrt (P_rest : ℝ) ^ 2 = (P_rest : ℝ) := Real.sq_sqrt hP_pos.le
        field_simp [hs1, hs2, hsP]
        nlinarith [hsq1, hsqP]
      rw [← mul_assoc, hratio]
      -- Finish all 81 cases of `(σ u, σ v, τ u, τ v) : Fin 3 × Fin 3 × Fin 3 × Fin 3`!
      have hreal_eq : ∀ (x₁ x₂ y₁ y₂ : Fin 3),
          Real.sqrt ((c x₁ * c x₂ : ℝ)) / Real.sqrt ((c y₁ * c y₂ : ℝ)) *
            (if x₁ = y₁ ∧ x₂ = y₂ then (((x₁.val : ℝ) - 1) * ((x₂.val : ℝ) - 1))
             else if x₁.val + 1 = y₁.val ∧ y₂.val + 1 = x₂.val then (2 - x₁.val : ℝ) * (x₂.val : ℝ) / 2
             else if y₁.val + 1 = x₁.val ∧ x₂.val + 1 = y₂.val then (x₁.val : ℝ) * (2 - x₂.val : ℝ) / 2
             else 0) =
          if x₁ = y₁ ∧ x₂ = y₂ then (((x₁.val : ℝ) - 1) * ((x₂.val : ℝ) - 1))
          else if (x₁.val + 1 = y₁.val ∧ y₂.val + 1 = x₂.val) ∨
                  (y₁.val + 1 = x₁.val ∧ x₂.val + 1 = y₂.val) then 1
          else 0 := by
        intro x₁ x₂ y₁ y₂
        have hsq2 : Real.sqrt (2 : ℝ) * Real.sqrt (2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
        have hsq4 : Real.sqrt (4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;>
          simp [c, hsq4] <;>
          try norm_num
        all_goals
          have h2pos : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
          field_simp [h2pos]
          nlinarith [hsq2]
      have hcast := congrArg Complex.ofReal (hreal_eq (σ u) (σ v) (τ u) (τ v))
      simpa using hcast
    · -- `∃ w ≠ u, v` with `σ w ≠ τ w`: every `M ρ₁ ρ₂ = 0`!
      simp only [hoth, ↓reduceIte]
      push Not at hoth
      obtain ⟨w, hwu, hwv, hne_w⟩ := hoth
      rw [hW_expand]
      have hsum0 : ∑ ρ₁ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = eD σ),
          ∑ ρ₂ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = eD τ), M ρ₁ ρ₂ = 0 := by
        refine Finset.sum_eq_zero fun ρ₁ hρ₁ ↦ Finset.sum_eq_zero fun ρ₂ hρ₂ ↦ ?_
        have h1 : G.vertexWt ρ₁ w = (σ w).val :=
          congrFun (congrArg Subtype.val (Finset.mem_filter.mp hρ₁).2) w
        have h2 : G.vertexWt ρ₂ w = (τ w).val :=
          congrFun (congrArg Subtype.val (Finset.mem_filter.mp hρ₂).2) w
        have hdiff : ∃ k : Fin (G.nStrands w), ρ₁ ⟨w, k⟩ ≠ ρ₂ ⟨w, k⟩ := by
          by_contra hall; push Not at hall
          have hwt_eq : G.vertexWt ρ₁ w = G.vertexWt ρ₂ w := by
            unfold BipartiteHeisenbergGraph.vertexWt; congr 1; ext k; simp [hall k]
          exact hne_w (Fin.ext (by omega))
        obtain ⟨k, hk⟩ := hdiff
        simp only [M, Matrix.sum_apply]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        unfold liftGate
        have hnot : ¬ ∀ x : G.Strand, x ≠ ⟨u, i⟩ → x ≠ ⟨v, j⟩ → ρ₁ x = ρ₂ x := fun hall ↦
          hk (hall ⟨w, k⟩ (fun h ↦ hwu (congrArg Sigma.fst h)) (fun h ↦ hwv (congrArg Sigma.fst h)))
        simp [hnot]
      rw [hsum0, mul_zero, Complex.ofReal_zero]
  -- Group `G.dickeHPhys` by oriented vertex edges `e ∈ E`!
  let E := Finset.univ.filter fun p : V × V ↦ G.side p.1 = false ∧ G.side p.2 = true ∧ 0 < G.J p.1 p.2
  have hH_group : G.strandHPhys = ∑ e ∈ E, G.J e.1 e.2 •
      (∑ i : Fin (G.nStrands e.1), ∑ j : Fin (G.nStrands e.2),
        liftGate ⟨e.1, i⟩ ⟨e.2, j⟩ BipartiteHeisenbergGraph.heisPairPhys2) := by
    unfold BipartiteHeisenbergGraph.strandHPhys BipartiteHeisenbergGraph.orientedPairs
    simp_rw [Finset.smul_sum]
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    let f : G.Strand × G.Strand → ℝ :=
      fun p ↦ G.J p.1.1 p.2.1 * liftGate p.1 p.2 BipartiteHeisenbergGraph.heisPairPhys2 x y
    change ∑ p ∈ Finset.univ.filter _, f p =
      ∑ e ∈ E, ∑ i : Fin (G.nStrands e.1), ∑ j : Fin (G.nStrands e.2), f (⟨e.1, i⟩, ⟨e.2, j⟩)
    let s1 : Finset (Σ e : V × V, Fin (G.nStrands e.1)) := E.sigma fun e ↦ Finset.univ
    let s2 : Finset (Σ q : (Σ e : V × V, Fin (G.nStrands e.1)), Fin (G.nStrands q.1.2)) :=
      s1.sigma fun _ ↦ Finset.univ
    have hsig : (∑ e ∈ E, ∑ i : Fin (G.nStrands e.1), ∑ j : Fin (G.nStrands e.2),
        f (⟨e.1, i⟩, ⟨e.2, j⟩)) =
        ∑ q ∈ s2, f (⟨q.1.1.1, q.1.2⟩, ⟨q.1.1.2, q.2⟩) := by
      rw [Finset.sum_sigma, Finset.sum_sigma]
    rw [hsig]
    refine Finset.sum_bij (fun p _ ↦ ⟨⟨(p.1.1, p.2.1), p.1.2⟩, p.2.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _⟩,
        Finset.mem_univ _⟩
    · intro p₁ _ p₂ _ heq
      rcases p₁ with ⟨⟨u₁, i₁⟩, ⟨v₁, j₁⟩⟩; rcases p₂ with ⟨⟨u₂, i₂⟩, ⟨v₂, j₂⟩⟩; cases heq; rfl
    · intro ⟨⟨⟨u, v⟩, i⟩, j⟩ hm
      have hE := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hm).1).1).2
      exact ⟨(⟨u, i⟩, ⟨v, j⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩, rfl⟩
    · intro _ _; rfl
  have hW_sum : G.dickeHPhys = ∑ e ∈ E, G.J e.1 e.2 •
      (G.dickeIso * (∑ i : Fin (G.nStrands e.1), ∑ j : Fin (G.nStrands e.2),
        liftGate ⟨e.1, i⟩ ⟨e.2, j⟩ BipartiteHeisenbergGraph.heisPairPhys2) * G.dickeIsoᵀ) := by
    unfold BipartiteHeisenbergGraph.dickeHPhys
    rw [hH_group, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hW_sum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sum,
    Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hE := (Finset.mem_filter.mp he).2
  have huv : e.1 ≠ e.2 := fun h ↦ by rw [h, hE.2.1] at hE; cases hE.1
  rw [hsingle_edge e.1 e.2 huv]

/-! ### 3. Ring walk helper for graph connectivity -/

/-- On `Fin L` (`L ≥ 2`), every vertex `u` is connected to `v` by steps `x ↦ finRotate L x`. -/
lemma finRotate_walk {L : ℕ} (hL : 2 ≤ L) (u v : Fin L) :
    ∃ p : List (Fin L), p ≠ [] ∧ p.head? = some u ∧ p.getLast? = some v ∧
      List.IsChain (fun x y ↦ finRotate L x = y) p := by
  -- Step `(v.val + L - u.val) % L` times via `finRotate L`!
  have haux : ∀ (n : ℕ) (x : Fin L),
      ∃ p : List (Fin L), p ≠ [] ∧ p.head? = some x ∧
        p.getLast? = some ((finRotate L)^[n] x) ∧
        List.IsChain (fun a b ↦ finRotate L a = b) p := by
    intro n
    induction n with
    | zero => intro x; exact ⟨[x], List.cons_ne_nil _ _, rfl, rfl, List.IsChain.singleton _⟩
    | succ n ih =>
      intro x
      obtain ⟨p, hp_ne, hp_head, hp_last, hp_ch⟩ := ih (finRotate L x)
      rcases p with _ | ⟨y, rest⟩
      · exact absurd rfl hp_ne
      simp only [List.head?_cons, Option.some.injEq] at hp_head; subst hp_head
      refine ⟨x :: finRotate L x :: rest, List.cons_ne_nil _ _, rfl, ?_,
        List.isChain_cons_cons.mpr ⟨rfl, hp_ch⟩⟩
      simpa [Function.iterate_succ_apply] using hp_last
  have hiter : ∀ (n : ℕ) (x : Fin L), ((finRotate L)^[n] x).val = (x.val + n) % L := by
    intro n
    induction n with
    | zero => intro x; simp [Nat.mod_eq_of_lt x.isLt]
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', CertifiedGaps.val_finRotate]
      have h := ih x
      split_ifs with hlt
      · rw [h]
        have hlt' : (x.val + n) % L + 1 < L := by omega
        rw [← Nat.mod_eq_of_lt hlt', Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      · have heq : (x.val + n) % L + 1 = L := by
          have : (x.val + n) % L < L := Nat.mod_lt _ (by omega)
          omega
        symm
        rw [show x.val + (n + 1) = (x.val + n) + 1 by omega, Nat.add_mod (x.val + n) 1,
          Nat.mod_eq_of_lt (by omega : 1 < L), heq, Nat.mod_self]
  set steps := (v.val + L - u.val) % L
  obtain ⟨p, hp_ne, hp_head, hp_last, hp_ch⟩ := haux steps u
  have hend : (finRotate L)^[steps] u = v := by
    apply Fin.ext
    rw [hiter steps u]
    have h1 : (u.val + (v.val + L - u.val) % L) % L = (u.val + (v.val + L - u.val)) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1, show u.val + (v.val + L - u.val) = v.val + L by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt v.isLt]
  rw [hend] at hp_last
  exact ⟨p, hp_ne, hp_head, hp_last, hp_ch⟩

/-- Parity flips under `finRotate L` when `Even L`. -/
lemma even_finRotate_iff {L : ℕ} (hLe : Even L) (j : Fin L) :
    Even (finRotate L j).val ↔ ¬ Even j.val := by
  have hodd := CertifiedGaps.odd_finRotate_iff hLe j
  rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd] at hodd
  tauto

/-! ### 4. Model 1: Spin-1 Heisenberg chain (`SpinOneHeisenberg`) -/

/-- The periodic spin-1 Heisenberg ring of even length `L ≥ 2` as a `BipartiteHeisenbergGraph`. -/
def spinOneRingGraph {L : ℕ} (hL : 2 ≤ L) (hLe : Even L) : BipartiteHeisenbergGraph (Fin L) where
  nStrands _ := 2
  nStrands_pos _ := by omega
  side j := decide (Even j.val)
  J u v := (if finRotate L u = v then (1 : ℝ) else 0) + (if finRotate L v = u then (1 : ℝ) else 0)
  J_nonneg u v := by split_ifs <;> norm_num
  J_symm u v := by ring
  J_bipartite u v hJ := by
    have hne : finRotate L u = v ∨ finRotate L v = u := by
      by_contra h
      push Not at h
      rw [if_neg h.1, if_neg h.2, add_zero] at hJ
      exact lt_irrefl _ hJ
    rcases hne with rfl | rfl
    · have h := even_finRotate_iff hLe u
      by_cases hu : Even u.val
      · simp [decide_eq_true hu, decide_eq_false (mt h.mp (not_not.mpr hu))]
      · simp [decide_eq_false hu, decide_eq_true (h.mpr hu)]
    · have h := even_finRotate_iff hLe v
      by_cases hv : Even v.val
      · simp [decide_eq_true hv, decide_eq_false (mt h.mp (not_not.mpr hv))]
      · simp [decide_eq_false hv, decide_eq_true (h.mpr hv)]
  has_edge := ⟨⟨0, by omega⟩, finRotate L ⟨0, by omega⟩, by
    rw [if_pos rfl]; split_ifs <;> norm_num⟩
  connected u v := by
    obtain ⟨p, hp_ne, hp_head, hp_last, hp_ch⟩ := finRotate_walk hL u v
    refine ⟨p, hp_ne, hp_head, hp_last, hp_ch.imp fun a b hab ↦ ?_⟩
    simp only [hab, ↓reduceIte]; split_ifs <;> norm_num

/-- **Spin-1 Heisenberg chain:** for every even `L ≥ 2`, `SpinOneHeisenberg.spectrum L` has unique
singlet ground state and first excited state multiplicity at least `3`! -/
theorem spinOneHeisenberg_firstExcitedMult_three {L : ℕ} (hL : 2 ≤ L) (hLe : Even L) :
    FirstExcitedMult (SpinOneHeisenberg.spectrum L) 3 := by
  let G := spinOneRingGraph hL hLe
  -- 1. Balanced sublattices: `finRotate L` bijects `{j | Even j}` with `{j | ¬ Even j}`!
  have hbal : (Finset.univ.filter fun x : G.Strand ↦ G.side x.1 = false).card =
      (Finset.univ.filter fun x : G.Strand ↦ G.side x.1 = true).card := by
    refine Finset.card_bij (fun x _ ↦ ⟨finRotate L x.1, x.2⟩) ?_ ?_ ?_
    · intro x hx
      have h := (Finset.mem_filter.mp hx).2
      have hf := even_finRotate_iff hLe x.1
      simp only [G, spinOneRingGraph, decide_eq_false_iff_not] at h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [G, spinOneRingGraph, decide_eq_true_eq]; exact hf.mpr h⟩
    · intro x₁ _ x₂ _ heq
      have h1 : finRotate L x₁.1 = finRotate L x₂.1 := congrArg Sigma.fst heq
      have hu : x₁.1 = x₂.1 := (finRotate L).injective h1
      exact Sigma.ext hu (by cases x₁; cases x₂; simp at hu; subst hu; exact (Sigma.mk.inj heq).2)
    · intro x hx
      have h := (Finset.mem_filter.mp hx).2
      have hf := even_finRotate_iff hLe ((finRotate L).symm x.1)
      simp only [Equiv.apply_symm_apply] at hf
      simp only [G, spinOneRingGraph, decide_eq_true_eq] at h
      refine ⟨⟨(finRotate L).symm x.1, x.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp only [G, spinOneRingGraph, decide_eq_false_iff_not]; exact hf.mp h
      · exact Sigma.ext (Equiv.apply_symm_apply _ _) HEq.rfl
  -- 2. Conjugate `SpinOneHeisenberg.hamiltonian L` by `piTensor (fun _ ↦ SpinOne.szBasis)`!
  let Hz : Matrix (Fin L → Fin 3) (Fin L → Fin 3) ℂ := ringHamiltonian spinOneExchangeZ L
  have hHz_herm : Hz.IsHermitian := by
    refine ringHamiltonian_isHermitian ?_ L
    rw [← conj_spinOne_exchange]
    change ((SpinOne.szBasis ⊗ₖ SpinOne.szBasis)ᴴ * SpinOne.exchange *
      (SpinOne.szBasis ⊗ₖ SpinOne.szBasis))ᴴ = _
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      SpinOne.exchange_isHermitian.eq, Matrix.mul_assoc]
  have hconj : Hz = (piTensor fun _ : Fin L ↦ SpinOne.szBasis)ᴴ *
      SpinOneHeisenberg.hamiltonian L * piTensor (fun _ : Fin L ↦ SpinOne.szBasis) := by
    symm
    have h1 := conj_ringHamiltonian SpinOne.szBasis SpinOne.szBasis_conjTranspose_mul_self
      (by omega : L ≠ 1) SpinOne.exchange
    rwa [conj_spinOne_exchange] at h1
  have hspec_eq : hHz_herm.eigenvalues = SpinOneHeisenberg.spectrum L := by
    refine eigenvalues_eq_of_conj (SpinOneHeisenberg.hamiltonian_isHermitian L) hHz_herm
      (U := (piTensor fun _ : Fin L ↦ SpinOne.szBasis)ᴴ) ?_ ?_
    · rw [conjTranspose_conjTranspose, conjTranspose_piTensor, piTensor_mul]
      simp [SpinOne.szBasis_mul_conjTranspose_self, piTensor_one]
    · rw [conjTranspose_conjTranspose]; exact hconj
  rw [← hspec_eq]
  -- 3. Identify `Hz` with `G.dickeHPhys.map Complex.ofReal` via `dickeHPhys_spinOne`!
  let eD : (Fin L → Fin 3) ≃ G.Dicke :=
    { toFun := fun f ↦ ⟨fun v ↦ (f v).val, fun v ↦ Nat.le_of_lt_succ (f v).isLt⟩
      invFun := fun a v ↦ ⟨a.1 v, by have := a.2 v; change a.1 v ≤ 2 at this; omega⟩
      left_inv := fun f ↦ by ext v; rfl
      right_inv := fun a ↦ by apply Subtype.ext; ext v; rfl }
  refine firstExcitedMult_three_of_reindex_graph G hbal hHz_herm eD fun σ τ ↦ ?_
  rw [dickeHPhys_spinOne G (fun _ ↦ rfl) σ τ]
  -- Show `Hz σ τ = ∑_{e ∈ E} J e * (bond e)`!
  -- Each bond `j → finRotate L j` has either `Even j` (so `(finRotate L j, j) ∈ E`) or
  -- `Odd j` (so `(j, finRotate L j) ∈ E`)!
  have hsym_Z : ∀ a₁ a₂ b₁ b₂, spinOneExchangeZ (a₁, a₂) (b₁, b₂) = spinOneExchangeZ (a₂, a₁) (b₂, b₁) := by
    intro a₁ a₂ b₁ b₂
    simp only [spinOneExchangeZ_apply]
    split_ifs <;> simp_all <;> try ring
    all_goals omega
  -- Split `∑ j : Fin L, bondOp j (finRotate L j) spinOneExchangeZ σ τ` into odd `j` and even `j`!
  unfold Hz ringHamiltonian
  simp only [Matrix.sum_apply, bondOp, Matrix.of_apply]
  let E := Finset.univ.filter fun p : Fin L × Fin L ↦
    G.side p.1 = false ∧ G.side p.2 = true ∧ 0 < G.J p.1 p.2
  have hJ_split : ∀ p ∈ E,
      (G.J p.1 p.2 : ℂ) *
        (if ∀ w : Fin L, w ≠ p.1 → w ≠ p.2 → σ w = τ w then
          spinOneExchangeZ (σ p.1, σ p.2) (τ p.1, τ p.2) else 0) =
      (if finRotate L p.1 = p.2 then
        (if ∀ w : Fin L, w ≠ p.1 → w ≠ p.2 → σ w = τ w then
          spinOneExchangeZ (σ p.1, σ p.2) (τ p.1, τ p.2) else 0) else 0) +
      (if finRotate L p.2 = p.1 then
        (if ∀ w : Fin L, w ≠ p.2 → w ≠ p.1 → σ w = τ w then
          spinOneExchangeZ (σ p.2, σ p.1) (τ p.2, τ p.1) else 0) else 0) := by
    intro p _
    simp only [G, spinOneRingGraph, Complex.ofReal_add]
    have h1 : (∀ w : Fin L, w ≠ p.2 → w ≠ p.1 → σ w = τ w) ↔
        (∀ w : Fin L, w ≠ p.1 → w ≠ p.2 → σ w = τ w) :=
      ⟨fun h w h1 h2 ↦ h w h2 h1, fun h w h1 h2 ↦ h w h2 h1⟩
    simp only [h1, hsym_Z (σ p.2) (σ p.1) (τ p.2) (τ p.1)]
    split_ifs <;> simp <;> ring
  change (∑ j : Fin L, if ∀ i, i ≠ j → i ≠ finRotate L j → σ i = τ i then
      spinOneExchangeZ (σ j, σ (finRotate L j)) (τ j, τ (finRotate L j)) else 0) =
    ∑ p ∈ E, (G.J p.1 p.2 : ℂ) *
      (if ∀ w : Fin L, w ≠ p.1 → w ≠ p.2 → σ w = τ w then
        spinOneExchangeZ (σ p.1, σ p.2) (τ p.1, τ p.2) else 0)
  rw [Finset.sum_congr rfl hJ_split, Finset.sum_add_distrib]
  -- First sum equals `∑_{j : Odd j} bondOp j (finRotate L j)`, second equals `∑_{j : Even j} bondOp j (finRotate L j)`!
  have hodd_sum : (∑ p ∈ E, if finRotate L p.1 = p.2 then
        (if ∀ w : Fin L, w ≠ p.1 → w ≠ p.2 → σ w = τ w then
          spinOneExchangeZ (σ p.1, σ p.2) (τ p.1, τ p.2) else 0) else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ ¬ Even j.val),
        if ∀ w : Fin L, w ≠ j → w ≠ finRotate L j → σ w = τ w then
          spinOneExchangeZ (σ j, σ (finRotate L j)) (τ j, τ (finRotate L j)) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
    · intro p hp
      have h1 := (Finset.mem_filter.mp hp).1
      have hside := (Finset.mem_filter.mp h1).2.1
      simp only [G, spinOneRingGraph, decide_eq_false_iff_not] at hside
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hside⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext heq (by rw [← h1, ← h2, heq])
    · intro j hj
      have hnot : ¬ Even j.val := (Finset.mem_filter.mp hj).2
      have hrot : Even (finRotate L j).val := (even_finRotate_iff hLe j).mpr hnot
      refine ⟨(j, finRotate L j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [G, spinOneRingGraph, hnot], by simp [G, spinOneRingGraph, hrot],
        by simp [G, spinOneRingGraph]; split_ifs <;> norm_num⟩, rfl⟩, rfl⟩
    · intro p hp
      have hrot := (Finset.mem_filter.mp hp).2
      rw [hrot]
  have heven_sum : (∑ p ∈ E, if finRotate L p.2 = p.1 then
        (if ∀ w : Fin L, w ≠ p.2 → w ≠ p.1 → σ w = τ w then
          spinOneExchangeZ (σ p.2, σ p.1) (τ p.2, τ p.1) else 0) else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ Even j.val),
        if ∀ w : Fin L, w ≠ j → w ≠ finRotate L j → σ w = τ w then
          spinOneExchangeZ (σ j, σ (finRotate L j)) (τ j, τ (finRotate L j)) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
    · intro p hp
      have h1 := (Finset.mem_filter.mp hp).1
      have hside := (Finset.mem_filter.mp h1).2.2.1
      simp only [G, spinOneRingGraph, decide_eq_true_eq] at hside
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hside⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext (by rw [← h1, ← h2, heq]) heq
    · intro j hj
      have hev : Even j.val := (Finset.mem_filter.mp hj).2
      have hrot : ¬ Even (finRotate L j).val := fun h ↦ (even_finRotate_iff hLe j).mp h hev
      refine ⟨(finRotate L j, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [G, spinOneRingGraph, hrot], by simp [G, spinOneRingGraph, hev],
        by simp [G, spinOneRingGraph]; split_ifs <;> norm_num⟩, rfl⟩, rfl⟩
    · intro p hp
      have hrot := (Finset.mem_filter.mp hp).2
      rw [hrot]
  rw [hodd_sum, heven_sum, add_comm]
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin L ↦ Even j.val) _).symm

/-! ### 5. Model 2: Two-leg spin-1/2 Heisenberg ladder (`HeisenbergLadder`) -/

/-- The periodic two-leg spin-1/2 Heisenberg ladder of even length `L ≥ 2` rungs (`Jperp > 0`). -/
def heisenbergLadderGraph {L : ℕ} (hL : 2 ≤ L) (hLe : Even L) {Jperp : ℝ} (hJ : 0 < Jperp) :
    BipartiteHeisenbergGraph (Fin L × Fin 2) where
  nStrands _ := 1
  nStrands_pos _ := le_rfl
  side p := decide (Even p.1.val ↔ p.2 = 0)
  J u v :=
    (if u.2 = v.2 ∧ finRotate L u.1 = v.1 then (1 : ℝ) else 0) +
    (if u.2 = v.2 ∧ finRotate L v.1 = u.1 then (1 : ℝ) else 0) +
    (if u.1 = v.1 ∧ u.2 ≠ v.2 then Jperp else 0)
  J_nonneg u v := by split_ifs <;> linarith
  J_symm u v := by
    have h1 : (u.2 = v.2 ∧ finRotate L u.1 = v.1) ↔ (v.2 = u.2 ∧ finRotate L u.1 = v.1) := by
      simp [eq_comm]
    have h2 : (u.2 = v.2 ∧ finRotate L v.1 = u.1) ↔ (v.2 = u.2 ∧ finRotate L v.1 = u.1) := by
      simp [eq_comm]
    have h3 : (u.1 = v.1 ∧ u.2 ≠ v.2) ↔ (v.1 = u.1 ∧ v.2 ≠ u.2) := by
      simp [eq_comm, ne_comm]
    simp only [h1, h2, h3]; ring
  J_bipartite u v hpos := by
    have hcases : (u.2 = v.2 ∧ finRotate L u.1 = v.1) ∨
        (u.2 = v.2 ∧ finRotate L v.1 = u.1) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2) := by
      by_contra h; push Not at h
      have h1 : ¬ (u.2 = v.2 ∧ finRotate L u.1 = v.1) := fun ⟨a, b⟩ ↦ h.1 a b
      have h2 : ¬ (u.2 = v.2 ∧ finRotate L v.1 = u.1) := fun ⟨a, b⟩ ↦ h.2.1 a b
      have h3 : ¬ (u.1 = v.1 ∧ u.2 ≠ v.2) := fun ⟨a, b⟩ ↦ b (h.2.2 a)
      rw [if_neg h1, if_neg h2, if_neg h3] at hpos; linarith
    rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
    rcases hcases with ⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hr, hl⟩
    · have hf := even_finRotate_iff hLe u1; rw [hr] at hf
      by_cases hu : Even u1.val <;> fin_cases u2 <;> fin_cases v2 <;> simp_all
    · have hf := even_finRotate_iff hLe v1; rw [hr] at hf
      by_cases hv : Even v1.val <;> fin_cases u2 <;> fin_cases v2 <;> simp_all
    · rw [hr]; by_cases hv : Even v1.val <;> fin_cases u2 <;> fin_cases v2 <;> simp_all
  has_edge := ⟨(⟨0, by omega⟩, 0), (⟨0, by omega⟩, 1), by simp [hJ]⟩
  connected u v := by
    obtain ⟨p, hp_ne, hp_head, hp_last, hp_ch⟩ := finRotate_walk hL u.1 v.1
    let pLeg : List (Fin L × Fin 2) := p.map fun j ↦ (j, u.2)
    have hpLeg_ne : pLeg ≠ [] := by simpa [pLeg] using hp_ne
    have hpLeg_ch : List.IsChain (fun x y ↦ 0 <
        (if x.2 = y.2 ∧ finRotate L x.1 = y.1 then (1 : ℝ) else 0) +
        (if x.2 = y.2 ∧ finRotate L y.1 = x.1 then (1 : ℝ) else 0) +
        (if x.1 = y.1 ∧ x.2 ≠ y.2 then Jperp else 0)) pLeg := by
      rw [List.isChain_map]
      refine hp_ch.imp fun a b hab ↦ ?_
      simp only [hab, and_self, ↓reduceIte]; split_ifs <;> linarith
    by_cases hleg : u.2 = v.2
    · refine ⟨pLeg, hpLeg_ne, by simp [pLeg, hp_head],
        by simp [pLeg, hp_last, hleg], hpLeg_ch⟩
    · refine ⟨pLeg ++ [v], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
        by simp [pLeg, List.head?_append_of_ne_nil _ hpLeg_ne, hp_head],
        by simp, ?_⟩
      rw [List.isChain_append]
      refine ⟨hpLeg_ch, List.IsChain.singleton _, fun x hx y hy ↦ ?_⟩
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy; subst hy
      have hx_eq : x = (v.1, u.2) := by
        have hlast : pLeg.getLast? = some (v.1, u.2) := by simp [pLeg, hp_last]
        rw [hlast] at hx; exact (Option.some.inj hx).symm
      subst hx_eq
      simp only [hleg, false_and, ↓reduceIte, zero_add, ne_eq, not_false_eq_true, and_self]
      exact hJ

/-- **Two-leg spin-1/2 Heisenberg ladder:** for `Jperp > 0` and every even `L ≥ 2`, both
`HeisenbergLadder.physicalSpectrum Jperp L` and `(HeisenbergLadder.model Jperp).spectrum L` have
unique singlet ground state and first excited state multiplicity at least `3`! -/
theorem heisenbergLadder_firstExcitedMult_three {Jperp : ℝ} (hJ : 0 < Jperp)
    {L : ℕ} (hL : 2 ≤ L) (hLe : Even L) :
    FirstExcitedMult ((HeisenbergLadder.model Jperp).spectrum L) 3 := by
  rw [← HeisenbergLadder.physicalSpectrum_eq Jperp hLe]
  let G := heisenbergLadderGraph hL hLe hJ
  have hbal : (Finset.univ.filter fun x : G.Strand ↦ G.side x.1 = false).card =
      (Finset.univ.filter fun x : G.Strand ↦ G.side x.1 = true).card := by
    refine Finset.card_bij (fun x _ ↦ ⟨(x.1.1, if x.1.2 = 0 then 1 else 0), x.2⟩) ?_ ?_ ?_
    · intro x hx
      have h := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases x with ⟨⟨j, l⟩, i⟩
      by_cases hj : Even j.val <;> fin_cases l <;> simp_all [G, heisenbergLadderGraph]
    · intro x₁ _ x₂ _ heq
      rcases x₁ with ⟨⟨j₁, l₁⟩, i₁⟩; rcases x₂ with ⟨⟨j₂, l₂⟩, i₂⟩
      have hp := congrArg Sigma.fst heq
      have hj : j₁ = j₂ := (Prod.mk.inj hp).1
      have hl : l₁ = l₂ := by
        have := (Prod.mk.inj hp).2; fin_cases l₁ <;> fin_cases l₂ <;> simp_all
      subst hj; subst hl
      have h1 : i₁.val < 1 := i₁.isLt; have h2 : i₂.val < 1 := i₂.isLt
      have hi : i₁ = i₂ := Fin.ext (by omega)
      subst hi; rfl
    · intro x hx
      have h := (Finset.mem_filter.mp hx).2
      rcases x with ⟨⟨j, l⟩, i⟩
      refine ⟨⟨(j, if l = 0 then 1 else 0), i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · by_cases hj : Even j.val <;> fin_cases l <;> simp_all [G, heisenbergLadderGraph]
      · refine Sigma.ext (Prod.ext rfl ?_) HEq.rfl; fin_cases l <;> simp
  -- Equivalence `(Fin L → Fin 2 × Fin 2) ≃ (Fin L × Fin 2 → Fin 2) ≃ G.Dicke`
  let eC : (Fin L → Fin 2 × Fin 2) ≃ (Fin L × Fin 2 → Fin 2) :=
    { toFun := fun σ p ↦ if p.2 = 0 then (σ p.1).1 else (σ p.1).2
      invFun := fun f j ↦ (f (j, 0), f (j, 1))
      left_inv := fun σ ↦ by ext j <;> simp
      right_inv := fun f ↦ by ext ⟨j, l⟩; fin_cases l <;> simp }
  let eD0 : (Fin L × Fin 2 → Fin 2) ≃ G.Dicke :=
    { toFun := fun f ↦ ⟨fun v ↦ if f v = 0 then 1 else 0, fun v ↦ by
        change (if f v = 0 then 1 else 0) ≤ 1; split_ifs <;> norm_num⟩
      invFun := fun a v ↦ if a.1 v = 1 then 0 else 1
      left_inv := fun f ↦ by ext v; generalize hx : f v = x; fin_cases x <;> simp
      right_inv := fun a ↦ by
        apply Subtype.ext; ext v
        have hle : a.1 v ≤ 1 := a.2 v
        change (if (if a.1 v = 1 then (0 : Fin 2) else 1) = 0 then 1 else 0) = a.1 v
        interval_cases (a.1 v) <;> simp }
  refine firstExcitedMult_three_of_reindex_graph G hbal
    (HeisenbergLadder.physicalHamiltonian_isHermitian Jperp L) (eC.trans eD0) fun σ τ ↦ ?_
  rw [Equiv.trans_apply, Equiv.trans_apply, dickeHPhys_spinHalf G (fun _ ↦ rfl) (eC σ) (eC τ)]
  -- Match every oriented edge of `G` with the leg and rung terms of `physicalHamiltonian Jperp L`!
  set S2 := ∑ α : Fin 3, SpinHalf.spinHalf α ⊗ₖ SpinHalf.spinHalf α
  have hS2_sym : ∀ a₁ a₂ b₁ b₂, S2 (a₁, a₂) (b₁, b₂) = S2 (a₂, a₁) (b₂, b₁) := fun a₁ a₂ b₁ b₂ ↦ by
    simp only [S2, Matrix.sum_apply, Matrix.kroneckerMap_apply]
    refine Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
  let E := Finset.univ.filter fun p : (Fin L × Fin 2) × (Fin L × Fin 2) ↦
    G.side p.1 = false ∧ G.side p.2 = true ∧ 0 < G.J p.1 p.2
  have hJ_split : ∀ p ∈ E,
      (G.J p.1 p.2 : ℂ) *
        (if ∀ w : Fin L × Fin 2, w ≠ p.1 → w ≠ p.2 → eC σ w = eC τ w then
          S2 (eC σ p.1, eC σ p.2) (eC τ p.1, eC τ p.2) else 0) =
      (if p.1.2 = p.2.2 ∧ finRotate L p.1.1 = p.2.1 then
        (if ∀ w, w ≠ p.1 → w ≠ p.2 → eC σ w = eC τ w then
          S2 (eC σ p.1, eC σ p.2) (eC τ p.1, eC τ p.2) else 0) else 0) +
      (if p.1.2 = p.2.2 ∧ finRotate L p.2.1 = p.1.1 then
        (if ∀ w, w ≠ p.2 → w ≠ p.1 → eC σ w = eC τ w then
          S2 (eC σ p.2, eC σ p.1) (eC τ p.2, eC τ p.1) else 0) else 0) +
      (if p.1.1 = p.2.1 ∧ p.1.2 ≠ p.2.2 then
        (Jperp : ℂ) * (if ∀ w, w ≠ p.1 → w ≠ p.2 → eC σ w = eC τ w then
          S2 (eC σ p.1, eC σ p.2) (eC τ p.1, eC τ p.2) else 0) else 0) := by
    intro p _
    simp only [G, heisenbergLadderGraph, Complex.ofReal_add]
    have h1 : (∀ w, w ≠ p.2 → w ≠ p.1 → eC σ w = eC τ w) ↔
        (∀ w, w ≠ p.1 → w ≠ p.2 → eC σ w = eC τ w) :=
      ⟨fun h w a b ↦ h w b a, fun h w a b ↦ h w b a⟩
    simp only [h1, hS2_sym (eC σ p.2) (eC σ p.1) (eC τ p.2) (eC τ p.1)]
    split_ifs <;> simp <;> ring
  rw [Finset.sum_congr rfl hJ_split, Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- Evaluate `physicalHamiltonian Jperp L σ τ`!
  unfold HeisenbergLadder.physicalHamiltonian
  simp only [Matrix.add_apply, Matrix.sum_apply, bondOp, Matrix.of_apply, siteOp_apply]
  -- Match the leg sum (sum of first two terms) and the rung sum (third term)!
  have hleg_eq :
      (∑ j : Fin L, ∑ α : Fin 2 × Fin 3,
        if ∀ k : Fin L, k ≠ j → k ≠ finRotate L j → σ k = τ k then
          (HeisenbergLadder.legS α ⊗ₖ HeisenbergLadder.legS α) (σ j, σ (finRotate L j))
            (τ j, τ (finRotate L j)) else 0) =
      (∑ p ∈ E, if p.1.2 = p.2.2 ∧ finRotate L p.1.1 = p.2.1 then
        (if ∀ w, w ≠ p.1 → w ≠ p.2 → eC σ w = eC τ w then
          S2 (eC σ p.1, eC σ p.2) (eC τ p.1, eC τ p.2) else 0) else 0) +
      (∑ p ∈ E, if p.1.2 = p.2.2 ∧ finRotate L p.2.1 = p.1.1 then
        (if ∀ w, w ≠ p.2 → w ≠ p.1 → eC σ w = eC τ w then
          S2 (eC σ p.2, eC σ p.1) (eC τ p.2, eC τ p.1) else 0) else 0) := by
    -- Rewrite LHS as `∑ j : Fin L, ∑ l : Fin 2, legBond(j, l)`!
    have hlhs : ∀ j : Fin L,
        (∑ α : Fin 2 × Fin 3,
          if ∀ k : Fin L, k ≠ j → k ≠ finRotate L j → σ k = τ k then
            (HeisenbergLadder.legS α ⊗ₖ HeisenbergLadder.legS α) (σ j, σ (finRotate L j))
              (τ j, τ (finRotate L j)) else 0) =
        ∑ l : Fin 2,
          if ∀ w : Fin L × Fin 2, w ≠ (j, l) → w ≠ (finRotate L j, l) → eC σ w = eC τ w then
            S2 (eC σ (j, l), eC σ (finRotate L j, l)) (eC τ (j, l), eC τ (finRotate L j, l))
          else 0 := by
      intro j
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hne_rot : j ≠ finRotate L j := ne_finRotate hL j
      have hcond_iff : (∀ w : Fin L × Fin 2, w ≠ (j, l) → w ≠ (finRotate L j, l) → eC σ w = eC τ w) ↔
          (∀ k : Fin L, k ≠ j → k ≠ finRotate L j → σ k = τ k) ∧
            (if l = 0 then (σ j).2 = (τ j).2 ∧ (σ (finRotate L j)).2 = (τ (finRotate L j)).2
             else (σ j).1 = (τ j).1 ∧ (σ (finRotate L j)).1 = (τ (finRotate L j)).1) := by
        fin_cases l <;> constructor
        · intro h
          refine ⟨fun k hk1 hk2 ↦ Prod.ext (h (k, 0) (by simp [hk1]) (by simp [hk2]))
            (h (k, 1) (by simp) (by simp)), h (j, 1) (by simp) (by simp),
            h (finRotate L j, 1) (by simp) (by simp)⟩
        · rintro ⟨hk, hj1, hr1⟩ ⟨k, m⟩ hm1 hm2
          fin_cases m
          · have hk1 : k ≠ j := fun heq ↦ hm1 (by simp [heq])
            have hk2 : k ≠ finRotate L j := fun heq ↦ hm2 (by simp [heq])
            simp [eC, hk k hk1 hk2]
          · by_cases hk1 : k = j; subst hk1; simp [eC, hj1]
            by_cases hk2 : k = finRotate L j; subst hk2; simp [eC, hr1]
            simp [eC, hk k hk1 hk2]
        · intro h
          refine ⟨fun k hk1 hk2 ↦ Prod.ext (h (k, 0) (by simp) (by simp))
            (h (k, 1) (by simp [hk1]) (by simp [hk2])), h (j, 0) (by simp) (by simp),
            h (finRotate L j, 0) (by simp) (by simp)⟩
        · rintro ⟨hk, hj0, hr0⟩ ⟨k, m⟩ hm1 hm2
          fin_cases m
          · by_cases hk1 : k = j; subst hk1; simp [eC, hj0]
            by_cases hk2 : k = finRotate L j; subst hk2; simp [eC, hr0]
            simp [eC, hk k hk1 hk2]
          · have hk1 : k ≠ j := fun heq ↦ hm1 (by simp [heq])
            have hk2 : k ≠ finRotate L j := fun heq ↦ hm2 (by simp [heq])
            simp [eC, hk k hk1 hk2]
      rw [hcond_iff]
      fin_cases l <;>
        (by_cases hk : ∀ k : Fin L, k ≠ j → k ≠ finRotate L j → σ k = τ k
         · simp only [hk, ↓reduceIte, true_and, HeisenbergLadder.legS, S2, Matrix.sum_apply,
             Matrix.kroneckerMap_apply, Matrix.one_apply, eC]
           split_ifs <;> simp_all
         · simp [hk])
    simp_rw [hlhs, ← Fintype.sum_prod_type']
    -- Split `Fin L × Fin 2` into `side = false` (matches first RHS sum) and `side = true` (matches second)!
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun q : Fin L × Fin 2 ↦ G.side q = false)]
    congr 1
    · rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext heq (Prod.ext (by rw [← h1.2, ← h2.2, heq]) (by rw [← h1.1, ← h2.1, heq]))
      · intro q hq
        have hs1 : G.side q = false := (Finset.mem_filter.mp hq).2
        have hs2 : G.side (finRotate L q.1, q.2) = true := by
          have hf := even_finRotate_iff hLe q.1
          by_cases hj : Even q.1.val <;> fin_cases q.2 <;> simp_all [G, heisenbergLadderGraph]
        refine ⟨(q, (finRotate L q.1, q.2)), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hs1, hs2, by simp only [G, heisenbergLadderGraph]; split_ifs <;> linarith⟩, rfl, rfl⟩, rfl⟩
      · intro p hp
        have h := (Finset.mem_filter.mp hp).2
        have hp2 : p.2 = (finRotate L p.1.1, p.1.2) := Prod.ext h.2.symm h.1.symm
        rw [hp2]
    · rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
      · intro p hp
        have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hs]⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext (Prod.ext (by rw [← h1.2, ← h2.2, heq]) (by rw [h1.1, h2.1, heq])) heq
      · intro q hq
        have hs2 : G.side q = true := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hq).2
        have hs1 : G.side (finRotate L q.1, q.2) = false := by
          have hf := even_finRotate_iff hLe q.1
          by_cases hj : Even q.1.val <;> fin_cases q.2 <;> simp_all [G, heisenbergLadderGraph]
        refine ⟨((finRotate L q.1, q.2), q), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hs1, hs2, by simp only [G, heisenbergLadderGraph]; split_ifs <;> linarith⟩, rfl, rfl⟩, rfl⟩
      · intro p hp
        have h := (Finset.mem_filter.mp hp).2
        have hp1 : p.1 = (finRotate L p.2.1, p.2.2) := Prod.ext h.2.symm h.1
        rw [hp1]
  have hrung_eq :
      (∑ j : Fin L, if ∀ k : Fin L, k ≠ j → σ k = τ k then
        ((Jperp : ℂ) • S2) (σ j) (τ j) else 0) =
      ∑ p ∈ E, if p.1.1 = p.2.1 ∧ p.1.2 ≠ p.2.2 then
        (Jperp : ℂ) * (if ∀ w, w ≠ p.1 → w ≠ p.2 → eC σ w = eC τ w then
          S2 (eC σ p.1, eC σ p.2) (eC τ p.1, eC τ p.2) else 0) else 0 := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun p _ ↦ p.1.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1E := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
      have h2E := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
      have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
      rcases p₁ with ⟨⟨j₁, l₁⟩, ⟨j₁', l₁'⟩⟩; rcases p₂ with ⟨⟨j₂, l₂⟩, ⟨j₂', l₂'⟩⟩
      simp only at heq h1 h2 h1E h2E
      subst heq
      have hj1 : j₁' = j₁ := h1.1.symm; have hj2 : j₂' = j₁ := h2.1.symm; subst hj1; subst hj2
      by_cases hj : Even j₁.val <;>
        fin_cases l₁ <;> fin_cases l₁' <;> fin_cases l₂ <;> fin_cases l₂' <;>
        simp_all [G, heisenbergLadderGraph]
    · intro j _
      by_cases hj : Even j.val
      · refine ⟨((j, 1), (j, 0)), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simp [G, heisenbergLadderGraph, hj], by simp [G, heisenbergLadderGraph, hj],
          by simp [G, heisenbergLadderGraph, hJ]⟩, rfl, by decide⟩, rfl⟩
      · refine ⟨((j, 0), (j, 1)), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simp [G, heisenbergLadderGraph, hj], by simp [G, heisenbergLadderGraph, hj],
          by simp [G, heisenbergLadderGraph, hJ]⟩, rfl, by decide⟩, rfl⟩
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      have hcond : (∀ w : Fin L × Fin 2, w ≠ p.1 → w ≠ p.2 → eC σ w = eC τ w) ↔
          (∀ k : Fin L, k ≠ p.1.1 → σ k = τ k) := by
        rcases p with ⟨⟨j, l₁⟩, ⟨j', l₂⟩⟩; simp only at h; rcases h with ⟨rfl, hne⟩
        constructor
        · intro hall k hk
          exact Prod.ext (hall (k, 0) (by simp [hk]) (by simp [hk]))
            (hall (k, 1) (by simp [hk]) (by simp [hk]))
        · intro hall ⟨k, m⟩ hm1 hm2
          have hk : k ≠ j := by
            intro heq; subst heq
            fin_cases l₁ <;> fin_cases l₂ <;> fin_cases m <;> simp_all
          simp [eC, hall k hk]
      rw [hcond]
      rcases p with ⟨⟨j, l₁⟩, ⟨j', l₂⟩⟩; simp only at h; rcases h with ⟨rfl, hne⟩
      by_cases hall : ∀ k : Fin L, k ≠ j → σ k = τ k
      · simp only [hall, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, eC]
        congr 1
        fin_cases l₁ <;> fin_cases l₂ <;> simp_all [hS2_sym]
      · simp [hall]
  rw [hleg_eq, hrung_eq]

/-! ### 6. Model 3: Dimerized spin-1/2 Heisenberg chain (`DimerizedHeisenberg`) -/

/-- The periodic dimerized spin-1/2 chain of `L ≥ 2` two-spin cells (`-1 < δ < 1`). -/
def dimerizedSpinHalfGraph {L : ℕ} (hL : 2 ≤ L) {δ : ℝ} (hδ1 : -1 < δ) (hδ2 : δ < 1) :
    BipartiteHeisenbergGraph (Fin L × Fin 2) where
  nStrands _ := 1
  nStrands_pos _ := le_rfl
  side p := decide (p.2 = 1)
  J u v :=
    (if u.1 = v.1 ∧ u.2 ≠ v.2 then 1 + δ else 0) +
    (if (u.2 = 1 ∧ v.2 = 0 ∧ finRotate L u.1 = v.1) ∨
        (v.2 = 1 ∧ u.2 = 0 ∧ finRotate L v.1 = u.1) then 1 - δ else 0)
  J_nonneg u v := by split_ifs <;> linarith
  J_symm u v := by
    have h1 : (u.1 = v.1 ∧ u.2 ≠ v.2) ↔ (v.1 = u.1 ∧ v.2 ≠ u.2) := by simp [eq_comm, ne_comm]
    have h2 : ((u.2 = 1 ∧ v.2 = 0 ∧ finRotate L u.1 = v.1) ∨ (v.2 = 1 ∧ u.2 = 0 ∧ finRotate L v.1 = u.1)) ↔
        ((v.2 = 1 ∧ u.2 = 0 ∧ finRotate L v.1 = u.1) ∨ (u.2 = 1 ∧ v.2 = 0 ∧ finRotate L u.1 = v.1)) :=
      or_comm
    simp only [h1, h2]
  J_bipartite u v hpos := by
    have hcases : (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.2 = 1 ∧ v.2 = 0 ∧ finRotate L u.1 = v.1) ∨
        (v.2 = 1 ∧ u.2 = 0 ∧ finRotate L v.1 = u.1) := by
      by_contra h; push Not at h
      have h1 : ¬ (u.1 = v.1 ∧ u.2 ≠ v.2) := fun ⟨a, b⟩ ↦ b (h.1 a)
      have h2 : ¬ ((u.2 = 1 ∧ v.2 = 0 ∧ finRotate L u.1 = v.1) ∨
          (v.2 = 1 ∧ u.2 = 0 ∧ finRotate L v.1 = u.1)) := by
        rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
        · exact h.2.1 a b c
        · exact h.2.2 a b c
      rw [if_neg h1, if_neg h2] at hpos; linarith
    rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
    rcases hcases with ⟨_, hne⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;>
      fin_cases u2 <;> fin_cases v2 <;> simp_all
  has_edge := ⟨(⟨0, by omega⟩, 0), (⟨0, by omega⟩, 1), by simp; split_ifs <;> linarith⟩
  connected u v := by
    -- Walk cell-by-cell: `(j, 0) → (j, 1) → (finRotate L j, 0)`!
    have hcell_step : ∀ (j : Fin L),
        0 < ((if j = j ∧ (0 : Fin 2) ≠ 1 then 1 + δ else 0) +
          if ((0 : Fin 2) = 1 ∧ (1 : Fin 2) = 0 ∧ finRotate L j = j) ∨
             ((1 : Fin 2) = 1 ∧ (0 : Fin 2) = 0 ∧ finRotate L j = j) then 1 - δ else 0) ∧
        0 < ((if j = finRotate L j ∧ (1 : Fin 2) ≠ 0 then 1 + δ else 0) +
          if ((1 : Fin 2) = 1 ∧ (0 : Fin 2) = 0 ∧ finRotate L j = finRotate L j) ∨
             ((0 : Fin 2) = 1 ∧ (1 : Fin 2) = 0 ∧ finRotate L (finRotate L j) = j) then 1 - δ else 0) := by
      intro j
      constructor
      · rw [if_pos ⟨rfl, by decide⟩]; split_ifs <;> linarith
      · rw [if_pos (Or.inl ⟨rfl, rfl, rfl⟩)]; split_ifs <;> linarith
    let adj : (Fin L × Fin 2) → (Fin L × Fin 2) → Prop := fun x y ↦
      0 < (if x.1 = y.1 ∧ x.2 ≠ y.2 then 1 + δ else 0) +
        if (x.2 = 1 ∧ y.2 = 0 ∧ finRotate L x.1 = y.1) ∨
           (y.2 = 1 ∧ x.2 = 0 ∧ finRotate L y.1 = x.1) then 1 - δ else 0
    have h00 : ∀ a b : Fin L, ∃ q : List (Fin L × Fin 2),
        q ≠ [] ∧ q.head? = some (a, 0) ∧ q.getLast? = some (b, 0) ∧ List.IsChain adj q := by
      intro a b
      obtain ⟨p, hp_ne, hp_head, hp_last, hp_ch⟩ := finRotate_walk hL a b
      induction p generalizing a with
      | nil => exact absurd rfl hp_ne
      | cons x rest ih =>
        simp only [List.head?_cons, Option.some.injEq] at hp_head; subst hp_head
        cases rest with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hp_last; subst hp_last
          exact ⟨[(x, 0)], List.cons_ne_nil _ _, rfl, rfl, List.IsChain.singleton _⟩
        | cons y rest' =>
          have hxy : finRotate L x = y := (List.isChain_cons_cons.mp hp_ch).1
          obtain ⟨q, hq_ne, hq_head, hq_last, hq_ch⟩ :=
            ih y (List.cons_ne_nil _ _) rfl (by simpa using hp_last)
              (List.isChain_cons_cons.mp hp_ch).2
          rcases q with _ | ⟨z, q'⟩
          · exact absurd rfl hq_ne
          simp only [List.head?_cons, Option.some.injEq] at hq_head; subst hq_head
          refine ⟨(x, 0) :: (x, 1) :: (y, 0) :: q', List.cons_ne_nil _ _, rfl,
            by simpa using hq_last, List.isChain_cons_cons.mpr ⟨(hcell_step x).1,
              List.isChain_cons_cons.mpr ⟨by rw [← hxy]; exact (hcell_step x).2, hq_ch⟩⟩⟩
    obtain ⟨q, hq_ne, hq_head, hq_last, hq_ch⟩ := h00 u.1 v.1
    -- Prepend `(u.1, 1)` if `u.2 = 1`, append `(v.1, 1)` if `v.2 = 1`!
    have hadj_sym : ∀ j : Fin L, adj (j, 1) (j, 0) := fun j ↦ by
      simp only [adj]; rw [if_pos ⟨rfl, by decide⟩]; split_ifs <;> linarith
    have hadj_01 : ∀ j : Fin L, adj (j, 0) (j, 1) := fun j ↦ (hcell_step j).1
    have hpre : ∃ q₁ : List (Fin L × Fin 2),
        q₁ ≠ [] ∧ q₁.head? = some u ∧ q₁.getLast? = some (v.1, 0) ∧ List.IsChain adj q₁ := by
      rcases u with ⟨uj, ul⟩; fin_cases ul
      · exact ⟨q, hq_ne, hq_head, hq_last, hq_ch⟩
      · rcases q with _ | ⟨z, q'⟩
        · exact absurd rfl hq_ne
        simp only [List.head?_cons, Option.some.injEq] at hq_head; subst hq_head
        exact ⟨(uj, 1) :: (uj, 0) :: q', List.cons_ne_nil _ _, rfl, by simpa using hq_last,
          List.isChain_cons_cons.mpr ⟨hadj_sym uj, hq_ch⟩⟩
    obtain ⟨q₁, hq₁_ne, hq₁_head, hq₁_last, hq₁_ch⟩ := hpre
    rcases v with ⟨vj, vl⟩; fin_cases vl
    · exact ⟨q₁, hq₁_ne, hq₁_head, hq₁_last, hq₁_ch⟩
    · refine ⟨q₁ ++ [(vj, 1)], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
        by rw [List.head?_append_of_ne_nil _ hq₁_ne]; exact hq₁_head, by simp, ?_⟩
      rw [List.isChain_append]
      refine ⟨hq₁_ch, List.IsChain.singleton _, fun x hx y hy ↦ ?_⟩
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy; subst hy
      rw [hq₁_last] at hx; cases Option.some.inj hx; exact hadj_01 vj

/-- **Dimerized spin-1/2 Heisenberg chain:** for `-1 < δ < 1` and every `L ≥ 2`,
`(DimerizedHeisenberg.model δ).spectrum L` has unique singlet ground state and first excited state
multiplicity at least `3`! -/
theorem dimerizedHeisenberg_firstExcitedMult_three {δ : ℝ} (hδ1 : -1 < δ) (hδ2 : δ < 1)
    {L : ℕ} (hL : 2 ≤ L) :
    FirstExcitedMult ((DimerizedHeisenberg.model δ).spectrum L) 3 := by
  rw [← DimerizedHeisenberg.physicalSpectrum_eq hδ2.le hL]
  let G := dimerizedSpinHalfGraph hL hδ1 hδ2
  have hbal : (Finset.univ.filter fun x : G.Strand ↦ G.side x.1 = false).card =
      (Finset.univ.filter fun x : G.Strand ↦ G.side x.1 = true).card := by
    refine Finset.card_bij (fun x _ ↦ ⟨(x.1.1, 1), x.2⟩) ?_ ?_ ?_
    · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [G, dimerizedSpinHalfGraph]⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      rcases x₁ with ⟨⟨j₁, l₁⟩, i₁⟩; rcases x₂ with ⟨⟨j₂, l₂⟩, i₂⟩
      have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2
      have hj : j₁ = j₂ := (Prod.mk.inj (congrArg Sigma.fst heq)).1; subst hj
      have hl : l₁ = l₂ := by fin_cases l₁ <;> fin_cases l₂ <;> simp_all [G, dimerizedSpinHalfGraph]
      subst hl
      have h1i : i₁.val < 1 := i₁.isLt; have h2i : i₂.val < 1 := i₂.isLt
      have hi : i₁ = i₂ := Fin.ext (by omega)
      subst hi; rfl
    · intro x hx
      rcases x with ⟨⟨j, l⟩, i⟩
      have hl : l = 1 := by simpa [G, dimerizedSpinHalfGraph] using (Finset.mem_filter.mp hx).2
      subst hl
      exact ⟨⟨(j, 0), i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [G, dimerizedSpinHalfGraph]⟩, rfl⟩
  let eC : (Fin L → Fin 2 × Fin 2) ≃ (Fin L × Fin 2 → Fin 2) :=
    { toFun := fun σ p ↦ if p.2 = 0 then (σ p.1).1 else (σ p.1).2
      invFun := fun f j ↦ (f (j, 0), f (j, 1))
      left_inv := fun σ ↦ by ext j <;> simp
      right_inv := fun f ↦ by ext ⟨j, l⟩; fin_cases l <;> simp }
  let eD0 : (Fin L × Fin 2 → Fin 2) ≃ G.Dicke :=
    { toFun := fun f ↦ ⟨fun v ↦ if f v = 0 then 1 else 0, fun v ↦ by
        change (if f v = 0 then 1 else 0) ≤ 1; split_ifs <;> norm_num⟩
      invFun := fun a v ↦ if a.1 v = 1 then 0 else 1
      left_inv := fun f ↦ by ext v; generalize hx : f v = x; fin_cases x <;> simp
      right_inv := fun a ↦ by
        apply Subtype.ext; ext v
        have hle : a.1 v ≤ 1 := a.2 v
        change (if (if a.1 v = 1 then (0 : Fin 2) else 1) = 0 then 1 else 0) = a.1 v
        interval_cases (a.1 v) <;> simp }
  refine firstExcitedMult_three_of_reindex_graph G hbal
    (DimerizedHeisenberg.physicalHamiltonian_isHermitian δ L) (eC.trans eD0) fun σ τ ↦ ?_
  rw [Equiv.trans_apply, Equiv.trans_apply, dickeHPhys_spinHalf G (fun _ ↦ rfl) (eC σ) (eC τ)]
  set S2 := ∑ α : Fin 3, SpinHalf.spinHalf α ⊗ₖ SpinHalf.spinHalf α
  have hS2_sym : ∀ a₁ a₂ b₁ b₂, S2 (a₁, a₂) (b₁, b₂) = S2 (a₂, a₁) (b₂, b₁) := fun a₁ a₂ b₁ b₂ ↦ by
    simp only [S2, Matrix.sum_apply, Matrix.kroneckerMap_apply]
    refine Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
  let E := Finset.univ.filter fun p : (Fin L × Fin 2) × (Fin L × Fin 2) ↦
    G.side p.1 = false ∧ G.side p.2 = true ∧ 0 < G.J p.1 p.2
  have hJ_split : ∀ p ∈ E,
      (G.J p.1 p.2 : ℂ) *
        (if ∀ w : Fin L × Fin 2, w ≠ p.1 → w ≠ p.2 → eC σ w = eC τ w then
          S2 (eC σ p.1, eC σ p.2) (eC τ p.1, eC τ p.2) else 0) =
      (if p.2.2 = 1 ∧ p.1.2 = 0 ∧ finRotate L p.2.1 = p.1.1 then
        ((1 - δ : ℝ) : ℂ) * (if ∀ w, w ≠ p.2 → w ≠ p.1 → eC σ w = eC τ w then
          S2 (eC σ p.2, eC σ p.1) (eC τ p.2, eC τ p.1) else 0) else 0) +
      (if p.1.1 = p.2.1 ∧ p.1.2 = 0 ∧ p.2.2 = 1 then
        ((1 + δ : ℝ) : ℂ) * (if ∀ w, w ≠ p.1 → w ≠ p.2 → eC σ w = eC τ w then
          S2 (eC σ p.1, eC σ p.2) (eC τ p.1, eC τ p.2) else 0) else 0) := by
    intro p hp
    have hE := (Finset.mem_filter.mp hp).2
    have hp1 : p.1.2 = 0 := by
      have := hE.1; simp only [G, dimerizedSpinHalfGraph, decide_eq_false_iff_not] at this
      fin_cases p.1.2; rfl; exact absurd rfl this
    have hp2 : p.2.2 = 1 := by simpa [G, dimerizedSpinHalfGraph] using hE.2.1
    have h1 : (∀ w, w ≠ p.2 → w ≠ p.1 → eC σ w = eC τ w) ↔
        (∀ w, w ≠ p.1 → w ≠ p.2 → eC σ w = eC τ w) :=
      ⟨fun h w a b ↦ h w b a, fun h w a b ↦ h w b a⟩
    simp only [h1, hS2_sym (eC σ p.2) (eC σ p.1) (eC τ p.2) (eC τ p.1), G, dimerizedSpinHalfGraph,
      hp1, hp2, Complex.ofReal_add]
    split_ifs <;> simp <;> ring
  rw [Finset.sum_congr rfl hJ_split, Finset.sum_add_distrib]
  unfold DimerizedHeisenberg.physicalHamiltonian
  simp only [Matrix.add_apply, Matrix.sum_apply, bondOp, Matrix.of_apply, siteOp_apply]
  congr 1
  · -- Between-cell bonds `(j, 1) ~ (finRotate L j, 0)`
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun p _ ↦ p.2.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext (Prod.ext (by rw [← h1.2.2, ← h2.2.2, heq]) (by rw [h1.2.1, h2.2.1]))
        (Prod.ext heq (by rw [h1.1, h2.1]))
    · intro j _
      refine ⟨((finRotate L j, 0), (j, 1)), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [G, dimerizedSpinHalfGraph], by simp [G, dimerizedSpinHalfGraph],
        by simp [G, dimerizedSpinHalfGraph]; split_ifs <;> linarith⟩, rfl, rfl, rfl⟩, rfl⟩
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      set j := p.2.1
      have hp1 : p.1 = (finRotate L j, 0) := Prod.ext h.2.2.symm h.2.1
      have hp2 : p.2 = (j, 1) := Prod.ext rfl h.1
      rw [hp1, hp2]
      have hne_rot : j ≠ finRotate L j := ne_finRotate hL j
      have hcond : (∀ w : Fin L × Fin 2, w ≠ (j, 1) → w ≠ (finRotate L j, 0) → eC σ w = eC τ w) ↔
          (∀ k : Fin L, k ≠ j → k ≠ finRotate L j → σ k = τ k) ∧
            (σ j).1 = (τ j).1 ∧ (σ (finRotate L j)).2 = (τ (finRotate L j)).2 := by
        constructor
        · intro hall
          refine ⟨fun k hk1 hk2 ↦ Prod.ext (hall (k, 0) (by simp) (by simp [hk2]))
            (hall (k, 1) (by simp [hk1]) (by simp)), hall (j, 0) (by simp) (by simp [hne_rot]),
            hall (finRotate L j, 1) (by simp [hne_rot.symm]) (by simp)⟩
        · rintro ⟨hk, hj0, hr1⟩ ⟨k, m⟩ hm1 hm2
          fin_cases m
          · by_cases hk1 : k = j; subst hk1; simp [eC, hj0]
            have hk2 : k ≠ finRotate L j := fun heq ↦ hm2 (by simp [heq])
            simp [eC, hk k hk1 hk2]
          · by_cases hk2 : k = finRotate L j; subst hk2; simp [eC, hr1]
            have hk1 : k ≠ j := fun heq ↦ hm1 (by simp [heq])
            simp [eC, hk k hk1 hk2]
      rw [hcond]
      by_cases hk : ∀ k : Fin L, k ≠ j → k ≠ finRotate L j → σ k = τ k
      · simp only [hk, ↓reduceIte, true_and, Matrix.smul_apply, smul_eq_mul, S2, Matrix.sum_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply, eC, Finset.mul_sum]
        split_ifs <;> simp_all
      · simp [hk]
  · -- Within-cell bonds `(j, 0) ~ (j, 1)`
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun p _ ↦ p.1.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext (Prod.ext heq (by rw [h1.2.1, h2.2.1]))
        (Prod.ext (by rw [← h1.1, ← h2.1, heq]) (by rw [h1.2.2, h2.2.2]))
    · intro j _
      refine ⟨((j, 0), (j, 1)), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [G, dimerizedSpinHalfGraph], by simp [G, dimerizedSpinHalfGraph],
        by simp [G, dimerizedSpinHalfGraph]; split_ifs <;> linarith⟩, rfl, rfl, rfl⟩, rfl⟩
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      set j := p.1.1
      have hp1 : p.1 = (j, 0) := Prod.ext rfl h.2.1
      have hp2 : p.2 = (j, 1) := Prod.ext h.1.symm h.2.2
      rw [hp1, hp2]
      have hcond : (∀ w : Fin L × Fin 2, w ≠ (j, 0) → w ≠ (j, 1) → eC σ w = eC τ w) ↔
          (∀ k : Fin L, k ≠ j → σ k = τ k) := by
        constructor
        · intro hall k hk
          exact Prod.ext (hall (k, 0) (by simp [hk]) (by simp [hk]))
            (hall (k, 1) (by simp [hk]) (by simp [hk]))
        · intro hall ⟨k, m⟩ hm1 hm2
          have hk : k ≠ j := by intro heq; subst heq; fin_cases m <;> simp_all
          simp [eC, hall k hk]
      rw [hcond]
      by_cases hall : ∀ k : Fin L, k ≠ j → σ k = τ k
      · simp only [hall, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, S2, eC]
      · simp [hall]

/-! ### 7. Model 4: Dimerized spin-1 Heisenberg chain (`SpinOneDimerized`) -/

/-- The periodic dimerized spin-1 chain of `L ≥ 2` two-spin cells (`-1 < δ < 1`).
Note `SpinOneDimerized.model δ` has within-cell coupling `1 - δ` and between-cell coupling `1 + δ`. -/
def dimerizedSpinOneGraph {L : ℕ} (hL : 2 ≤ L) {δ : ℝ} (hδ1 : -1 < δ) (hδ2 : δ < 1) :
    BipartiteHeisenbergGraph (Fin L × Fin 2) where
  nStrands _ := 2
  nStrands_pos _ := by omega
  side p := decide (p.2 = 1)
  J u v :=
    (if u.1 = v.1 ∧ u.2 ≠ v.2 then 1 - δ else 0) +
    (if (u.2 = 1 ∧ v.2 = 0 ∧ finRotate L u.1 = v.1) ∨
        (v.2 = 1 ∧ u.2 = 0 ∧ finRotate L v.1 = u.1) then 1 + δ else 0)
  J_nonneg u v := by split_ifs <;> linarith
  J_symm u v := by
    have h1 : (u.1 = v.1 ∧ u.2 ≠ v.2) ↔ (v.1 = u.1 ∧ v.2 ≠ u.2) := by simp [eq_comm, ne_comm]
    have h2 : ((u.2 = 1 ∧ v.2 = 0 ∧ finRotate L u.1 = v.1) ∨ (v.2 = 1 ∧ u.2 = 0 ∧ finRotate L v.1 = u.1)) ↔
        ((v.2 = 1 ∧ u.2 = 0 ∧ finRotate L v.1 = u.1) ∨ (u.2 = 1 ∧ v.2 = 0 ∧ finRotate L u.1 = v.1)) :=
      or_comm
    simp only [h1, h2]
  J_bipartite u v hpos := by
    have hcases : (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.2 = 1 ∧ v.2 = 0 ∧ finRotate L u.1 = v.1) ∨
        (v.2 = 1 ∧ u.2 = 0 ∧ finRotate L v.1 = u.1) := by
      by_contra h; push Not at h
      have h1 : ¬ (u.1 = v.1 ∧ u.2 ≠ v.2) := fun ⟨a, b⟩ ↦ b (h.1 a)
      have h2 : ¬ ((u.2 = 1 ∧ v.2 = 0 ∧ finRotate L u.1 = v.1) ∨
          (v.2 = 1 ∧ u.2 = 0 ∧ finRotate L v.1 = u.1)) := by
        rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
        · exact h.2.1 a b c
        · exact h.2.2 a b c
      rw [if_neg h1, if_neg h2] at hpos; linarith
    rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
    rcases hcases with ⟨_, hne⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;>
      fin_cases u2 <;> fin_cases v2 <;> simp_all
  has_edge := ⟨(⟨0, by omega⟩, 0), (⟨0, by omega⟩, 1), by simp; split_ifs <;> linarith⟩
  connected u v := (dimerizedSpinHalfGraph hL (δ := -δ) (by linarith) (by linarith)).connected u v |> fun ⟨p, h1, h2, h3, h4⟩ ↦
    ⟨p, h1, h2, h3, h4.imp fun a b hab ↦ by simpa [dimerizedSpinHalfGraph, sub_eq_add_neg] using hab⟩

/-- **Dimerized spin-1 Heisenberg chain:** for `-1 < δ < 1` and every `L ≥ 2` (even OR odd!),
`(SpinOneDimerized.model δ).spectrum L` has unique singlet ground state and first excited state
multiplicity at least `3`! -/
theorem spinOneDimerized_firstExcitedMult_three {δ : ℝ} (hδ1 : -1 < δ) (hδ2 : δ < 1)
    {L : ℕ} (hL : 2 ≤ L) :
    FirstExcitedMult ((SpinOneDimerized.model δ).spectrum L) 3 := by
  let G := dimerizedSpinOneGraph hL hδ1 hδ2
  have hbal : (Finset.univ.filter fun x : G.Strand ↦ G.side x.1 = false).card =
      (Finset.univ.filter fun x : G.Strand ↦ G.side x.1 = true).card := by
    refine Finset.card_bij (fun x _ ↦ ⟨(x.1.1, 1), x.2⟩) ?_ ?_ ?_
    · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [G, dimerizedSpinOneGraph]⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      rcases x₁ with ⟨⟨j₁, l₁⟩, i₁⟩; rcases x₂ with ⟨⟨j₂, l₂⟩, i₂⟩
      have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2
      have hj : j₁ = j₂ := (Prod.mk.inj (congrArg Sigma.fst heq)).1; subst hj
      have hl : l₁ = l₂ := by fin_cases l₁ <;> fin_cases l₂ <;> simp_all [G, dimerizedSpinOneGraph]
      subst hl
      exact Sigma.ext rfl (Sigma.mk.inj heq).2
    · intro x hx
      rcases x with ⟨⟨j, l⟩, i⟩
      have hl : l = 1 := by simpa [G, dimerizedSpinOneGraph] using (Finset.mem_filter.mp hx).2
      subst hl
      exact ⟨⟨(j, 0), i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [G, dimerizedSpinOneGraph]⟩, rfl⟩
  -- Conjugate `(SpinOneDimerized.model δ).hamiltonian L` by `piTensor (fun _ ↦ szBasisᴴ ⊗ szBasisᴴ)`!
  let Ucell : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ := SpinOne.szBasisᴴ ⊗ₖ SpinOne.szBasisᴴ
  have hUcell : Ucell * Ucellᴴ = 1 := by
    unfold Ucell
    rw [conjTranspose_kronecker, conjTranspose_conjTranspose, ← mul_kronecker_mul,
      SpinOne.szBasis_conjTranspose_mul_self, one_kronecker_one]
  let Hz : Matrix (Fin L → Fin 3 × Fin 3) (Fin L → Fin 3 × Fin 3) ℂ :=
    piTensor (fun _ : Fin L ↦ Ucell) * (SpinOneDimerized.model δ).hamiltonian L *
      piTensor (fun _ : Fin L ↦ Ucellᴴ)
  have hHz_herm : Hz.IsHermitian := by
    change (piTensor (fun _ : Fin L ↦ Ucell) * (SpinOneDimerized.model δ).hamiltonian L *
      piTensor (fun _ : Fin L ↦ Ucellᴴ))ᴴ = _
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_piTensor, conjTranspose_piTensor,
      Matrix.mul_assoc]
    simp only [conjTranspose_conjTranspose, ((SpinOneDimerized.model δ).hamiltonian_isHermitian L).eq]
  have hspec_eq : hHz_herm.eigenvalues = (SpinOneDimerized.model δ).spectrum L :=
    (SpinOneDimerized.model δ).eigenvalues_eq_spectrum _ (fun _ ↦ hUcell) hHz_herm rfl
  rw [← hspec_eq]
  -- Evaluate `Hz` explicitly in terms of `SpinOne.spinZ` using `RPRing.conj_hamiltonian`!
  have hHz_eq : Hz =
      ∑ j : Fin L, ∑ α : Fin 3, bondOp j (finRotate L j)
          (((1 + δ : ℝ) : ℂ) • ((1 ⊗ₖ SpinOne.spinZ α) ⊗ₖ (SpinOne.spinZ α ⊗ₖ 1))) +
        ∑ j : Fin L, siteOp j (((1 - δ : ℝ) : ℂ) • spinOneExchangeZ) := by
    unfold Hz
    rw [(SpinOneDimerized.model δ).conj_hamiltonian _ (fun _ ↦ hUcell) (by omega)]
    have hCc : ∀ α : Fin 3, (SpinOneDimerized.model δ).Cc α =
        ((Real.sqrt (1 + δ) : ℝ) : ℂ) • (1 ⊗ₖ (SpinOne.G α).map Complex.ofReal) := fun α ↦ by
      ext ⟨a, b⟩ ⟨c, e⟩
      by_cases hac : a = c <;> simp [RPRing.Cc, SpinOneDimerized.model, kroneckerMap_apply,
        one_apply, hac]
    have hDc : ∀ α : Fin 3, (SpinOneDimerized.model δ).Dc α =
        ((Real.sqrt (1 + δ) : ℝ) : ℂ) • ((SpinOne.G α).map Complex.ofReal ⊗ₖ 1) := fun α ↦ by
      have h : (SpinOneDimerized.model δ).Dc α =
          Complex.ofRealHom.mapMatrix ((SpinOneDimerized.model δ).refl *
            (SpinOneDimerized.model δ).C α * (SpinOneDimerized.model δ).refl) := by
        rw [map_mul, map_mul]; rfl
      rw [h]
      change Complex.ofRealHom.mapMatrix
        (cellSwap * (Real.sqrt (1 + δ) • (1 ⊗ₖ SpinOne.G α)) * cellSwap) = _
      rw [Matrix.mul_smul, Matrix.smul_mul, cellSwap_mul_kronecker_mul_cellSwap]
      ext ⟨a, b⟩ ⟨c, e⟩
      by_cases hbe : b = e <;> simp [kroneckerMap_apply, one_apply, hbe]
    have hoc : (SpinOneDimerized.model δ).oc =
        ((-(1 - δ) : ℝ) : ℂ) • ∑ α : Fin 3, (SpinOne.G α).map Complex.ofReal ⊗ₖ
          (SpinOne.G α).map Complex.ofReal := by
      ext ⟨a, b⟩ ⟨c, e⟩
      simp [RPRing.oc, SpinOneDimerized.model, kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    have hsqrt_sq : ((Real.sqrt (1 + δ) : ℝ) : ℂ) * ((Real.sqrt (1 + δ) : ℝ) : ℂ) =
        ((1 + δ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
      rw [hCc, hDc]
      congr 1
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_kronecker, kronecker_smul, smul_smul, hsqrt_sq, neg_smul, ← smul_neg]
      congr 1
      -- Show `-((Ucell * (1 ⊗ G α) * Ucellᴴ) ⊗ (Ucell * (G α ⊗ 1) * Ucellᴴ)) = (1 ⊗ spinZ α) ⊗ (spinZ α ⊗ 1)`!
      have hG_S : (SpinOne.G α).map Complex.ofReal = Complex.I • SpinOne.S α := by
        ext a b; simp [SpinOne.G, SpinOne.S, Complex.ofReal_intCast]
        ring_nf; rw [Complex.I_sq]; ring
      rw [hG_S, kronecker_smul, smul_kronecker, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, smul_kronecker, kronecker_smul, smul_smul, Complex.I_sq,
        neg_one_smul, neg_neg]
      unfold Ucell
      rw [kronecker_conj, kronecker_conj, conjTranspose_conjTranspose,
        Matrix.mul_one, SpinOne.szBasis_conjTranspose_mul_self, SpinOne.conj_S]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hoc]
      congr 1
      rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
      have hsum_eq : ∑ α : Fin 3, Ucell * ((SpinOne.G α).map Complex.ofReal ⊗ₖ
            (SpinOne.G α).map Complex.ofReal) * Ucellᴴ = -spinOneExchangeZ := by
        simp_rw [SpinOne.map_G_kronecker, Matrix.mul_neg, Matrix.neg_mul, Finset.sum_neg_distrib]
        congr 1
        unfold spinOneExchangeZ Ucell
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [kronecker_conj, conjTranspose_conjTranspose, SpinOne.conj_S]
      rw [hsum_eq, smul_neg, ← neg_smul]; push_cast; simp
  -- Reindex `(Fin L → Fin 3 × Fin 3) ≃ (Fin L × Fin 2 → Fin 3) ≃ G.Dicke`!
  let eC : (Fin L → Fin 3 × Fin 3) ≃ (Fin L × Fin 2 → Fin 3) :=
    { toFun := fun σ p ↦ if p.2 = 0 then (σ p.1).1 else (σ p.1).2
      invFun := fun f j ↦ (f (j, 0), f (j, 1))
      left_inv := fun σ ↦ by ext j <;> simp
      right_inv := fun f ↦ by ext ⟨j, l⟩; fin_cases l <;> simp }
  let eD0 : (Fin L × Fin 2 → Fin 3) ≃ G.Dicke :=
    { toFun := fun f ↦ ⟨fun v ↦ (f v).val, fun v ↦ Nat.le_of_lt_succ (f v).isLt⟩
      invFun := fun a v ↦ ⟨a.1 v, by have := a.2 v; change a.1 v ≤ 2 at this; omega⟩
      left_inv := fun f ↦ by ext v; rfl
      right_inv := fun a ↦ by apply Subtype.ext; ext v; rfl }
  refine firstExcitedMult_three_of_reindex_graph G hbal hHz_herm (eC.trans eD0) fun σ τ ↦ ?_
  rw [Equiv.trans_apply, Equiv.trans_apply, dickeHPhys_spinOne G (fun _ ↦ rfl) (eC σ) (eC τ), hHz_eq]
  have hS2_sym : ∀ a₁ a₂ b₁ b₂, spinOneExchangeZ (a₁, a₂) (b₁, b₂) = spinOneExchangeZ (a₂, a₁) (b₂, b₁) := by
    intro a₁ a₂ b₁ b₂; simp only [spinOneExchangeZ_apply]; split_ifs <;> simp_all <;> try ring
    all_goals omega
  let E := Finset.univ.filter fun p : (Fin L × Fin 2) × (Fin L × Fin 2) ↦
    G.side p.1 = false ∧ G.side p.2 = true ∧ 0 < G.J p.1 p.2
  have hJ_split : ∀ p ∈ E,
      (G.J p.1 p.2 : ℂ) *
        (if ∀ w : Fin L × Fin 2, w ≠ p.1 → w ≠ p.2 → eC σ w = eC τ w then
          spinOneExchangeZ (eC σ p.1, eC σ p.2) (eC τ p.1, eC τ p.2) else 0) =
      (if p.2.2 = 1 ∧ p.1.2 = 0 ∧ finRotate L p.2.1 = p.1.1 then
        ((1 + δ : ℝ) : ℂ) * (if ∀ w, w ≠ p.2 → w ≠ p.1 → eC σ w = eC τ w then
          spinOneExchangeZ (eC σ p.2, eC σ p.1) (eC τ p.2, eC τ p.1) else 0) else 0) +
      (if p.1.1 = p.2.1 ∧ p.1.2 = 0 ∧ p.2.2 = 1 then
        ((1 - δ : ℝ) : ℂ) * (if ∀ w, w ≠ p.1 → w ≠ p.2 → eC σ w = eC τ w then
          spinOneExchangeZ (eC σ p.1, eC σ p.2) (eC τ p.1, eC τ p.2) else 0) else 0) := by
    intro p hp
    have hE := (Finset.mem_filter.mp hp).2
    have hp1 : p.1.2 = 0 := by
      have := hE.1; simp only [G, dimerizedSpinOneGraph, decide_eq_false_iff_not] at this
      fin_cases p.1.2; rfl; exact absurd rfl this
    have hp2 : p.2.2 = 1 := by simpa [G, dimerizedSpinOneGraph] using hE.2.1
    have h1 : (∀ w, w ≠ p.2 → w ≠ p.1 → eC σ w = eC τ w) ↔
        (∀ w, w ≠ p.1 → w ≠ p.2 → eC σ w = eC τ w) :=
      ⟨fun h w a b ↦ h w b a, fun h w a b ↦ h w b a⟩
    simp only [h1, hS2_sym (eC σ p.2) (eC σ p.1) (eC τ p.2) (eC τ p.1), G, dimerizedSpinOneGraph,
      hp1, hp2, Complex.ofReal_add]
    split_ifs <;> simp <;> ring
  rw [Finset.sum_congr rfl hJ_split, Finset.sum_add_distrib]
  simp only [Matrix.add_apply, Matrix.sum_apply, bondOp, Matrix.of_apply, siteOp_apply]
  congr 1
  · rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun p _ ↦ p.2.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext (Prod.ext (by rw [← h1.2.2, ← h2.2.2, heq]) (by rw [h1.2.1, h2.2.1]))
        (Prod.ext heq (by rw [h1.1, h2.1]))
    · intro j _
      refine ⟨((finRotate L j, 0), (j, 1)), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [G, dimerizedSpinOneGraph], by simp [G, dimerizedSpinOneGraph],
        by simp [G, dimerizedSpinOneGraph]; split_ifs <;> linarith⟩, rfl, rfl, rfl⟩, rfl⟩
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      set j := p.2.1
      have hp1 : p.1 = (finRotate L j, 0) := Prod.ext h.2.2.symm h.2.1
      have hp2 : p.2 = (j, 1) := Prod.ext rfl h.1
      rw [hp1, hp2]
      have hne_rot : j ≠ finRotate L j := ne_finRotate hL j
      have hcond : (∀ w : Fin L × Fin 2, w ≠ (j, 1) → w ≠ (finRotate L j, 0) → eC σ w = eC τ w) ↔
          (∀ k : Fin L, k ≠ j → k ≠ finRotate L j → σ k = τ k) ∧
            (σ j).1 = (τ j).1 ∧ (σ (finRotate L j)).2 = (τ (finRotate L j)).2 := by
        constructor
        · intro hall
          refine ⟨fun k hk1 hk2 ↦ Prod.ext (hall (k, 0) (by simp) (by simp [hk2]))
            (hall (k, 1) (by simp [hk1]) (by simp)), hall (j, 0) (by simp) (by simp [hne_rot]),
            hall (finRotate L j, 1) (by simp [hne_rot.symm]) (by simp)⟩
        · rintro ⟨hk, hj0, hr1⟩ ⟨k, m⟩ hm1 hm2
          fin_cases m
          · by_cases hk1 : k = j; subst hk1; simp [eC, hj0]
            have hk2 : k ≠ finRotate L j := fun heq ↦ hm2 (by simp [heq])
            simp [eC, hk k hk1 hk2]
          · by_cases hk2 : k = finRotate L j; subst hk2; simp [eC, hr1]
            have hk1 : k ≠ j := fun heq ↦ hm1 (by simp [heq])
            simp [eC, hk k hk1 hk2]
      rw [hcond]
      by_cases hk : ∀ k : Fin L, k ≠ j → k ≠ finRotate L j → σ k = τ k
      · simp only [hk, ↓reduceIte, true_and, Matrix.smul_apply, smul_eq_mul, spinOneExchangeZ,
          Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, eC, Finset.mul_sum]
        split_ifs <;> simp_all
      · simp [hk]
  · rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun p _ ↦ p.1.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext (Prod.ext heq (by rw [h1.2.1, h2.2.1]))
        (Prod.ext (by rw [← h1.1, ← h2.1, heq]) (by rw [h1.2.2, h2.2.2]))
    · intro j _
      refine ⟨((j, 0), (j, 1)), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [G, dimerizedSpinOneGraph], by simp [G, dimerizedSpinOneGraph],
        by simp [G, dimerizedSpinOneGraph]; split_ifs <;> linarith⟩, rfl, rfl, rfl⟩, rfl⟩
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      set j := p.1.1
      have hp1 : p.1 = (j, 0) := Prod.ext rfl h.2.1
      have hp2 : p.2 = (j, 1) := Prod.ext h.1.symm h.2.2
      rw [hp1, hp2]
      have hcond : (∀ w : Fin L × Fin 2, w ≠ (j, 0) → w ≠ (j, 1) → eC σ w = eC τ w) ↔
          (∀ k : Fin L, k ≠ j → σ k = τ k) := by
        constructor
        · intro hall k hk
          exact Prod.ext (hall (k, 0) (by simp [hk]) (by simp [hk]))
            (hall (k, 1) (by simp [hk]) (by simp [hk]))
        · intro hall ⟨k, m⟩ hm1 hm2
          have hk : k ≠ j := by intro heq; subst heq; fin_cases m <;> simp_all
          simp [eC, hall k hk]
      rw [hcond]
      by_cases hall : ∀ k : Fin L, k ≠ j → σ k = τ k
      · simp only [hall, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, eC]
      · simp [hall]

end Leaderboard.TripletFirst
