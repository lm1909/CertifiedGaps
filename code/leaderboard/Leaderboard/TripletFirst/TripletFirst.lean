/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertifiedGaps.Transfer.ProductLimit
import Leaderboard.TripletFirst.MultiplicityBootstrap
import Leaderboard.TripletFirst.Perron
import Leaderboard.TripletFirst.Stability

/-!
# Theorem 1 (Triplet First) for Bipartite Arbitrary-Spin Heisenberg Graphs

This module formalizes **Theorem 1 (Triplet first)** of
`supplementary/general-spin/general-spin-gap.tex`:

> Let `G` be a finite connected bipartite graph with at least one edge, spins `s_v = n_v / 2 ≥ 1/2`
> on its vertices (`n_v ≥ 1` spin-1/2 strands per vertex), and strictly positive antiferromagnetic
> couplings `J u v > 0` on its edges, with Hamiltonian `H = ∑_{u ~ v} J_{uv} S_u · S_v`.
> Let `ε_k ≤ ε_{k, 2}` be the two lowest eigenvalues of `H` in the sector of `k` up-strands
> (`S^z = k - N / 2`). Then:
> 1. For every `1 ≤ k ≤ N - 1`, `ε_{k, 2} ≥ (ε_{k - 1} + ε_{k + 1}) / 2`
>    (`triplet_first_sector_ineq`).
> 2. If the two sublattices have equal total spin (`∑_{side v = false} n_v = ∑_{side v = true} n_v`),
>    then `H` has a unique singlet ground state and its first excited energy is attained with
>    multiplicity at least `3` (`firstExcitedMult_three_of_balanced`).

Every step is completely elementary and uses only standard Lean axioms.
-/

open scoped BigOperators Matrix
open Filter Topology

namespace Leaderboard.TripletFirst

/-! ### 1. Bipartite arbitrary-spin Heisenberg graph and strand operators -/

/-- A finite connected bipartite graph with `nStrands v ≥ 1` spin-1/2 strands per vertex
(`s_v = nStrands v / 2`) and symmetric nonnegative couplings `J u v ≥ 0` supported on edges
between opposite sublattices. -/
structure BipartiteHeisenbergGraph (V : Type*) [Fintype V] [DecidableEq V] where
  nStrands : V → ℕ
  nStrands_pos : ∀ v, 1 ≤ nStrands v
  side : V → Bool
  J : V → V → ℝ
  J_nonneg : ∀ u v, 0 ≤ J u v
  J_symm : ∀ u v, J u v = J v u
  J_bipartite : ∀ u v, 0 < J u v → side u ≠ side v
  has_edge : ∃ u v, 0 < J u v
  connected : ∀ u v : V, ∃ p : List V,
    p ≠ [] ∧ p.head? = some u ∧ p.getLast? = some v ∧ List.IsChain (fun x y ↦ 0 < J x y) p

namespace BipartiteHeisenbergGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : BipartiteHeisenbergGraph V)

/-- The spin-1/2 strands of `G`: `nStrands v` strands at each vertex `v`. -/
abbrev Strand := Σ v : V, Fin (G.nStrands v)

/-- Total number of spin-1/2 strands `N = ∑ v, nStrands v`. -/
abbrev totalStrands : ℕ := Fintype.card G.Strand

/-- The Dicke basis labels for the symmetric subspace `⨂_v Sym^{n_v}(ℂ²)`: the number `a v ≤ n_v`
of up-strands at each vertex `v`. -/
abbrev Dicke := {a : V → ℕ // ∀ v, a v ≤ G.nStrands v}

/-- Equivalence between Dicke labels and the finite dependent product `∀ v, Fin (n_v + 1)`. -/
def dickeEquiv : G.Dicke ≃ (∀ v : V, Fin (G.nStrands v + 1)) where
  toFun a v := ⟨a.1 v, Nat.lt_succ_of_le (a.2 v)⟩
  invFun f := ⟨fun v ↦ (f v).val, fun v ↦ Nat.le_of_lt_succ (f v).isLt⟩
  left_inv a := Subtype.ext (funext fun _ ↦ rfl)
  right_inv f := funext fun _ ↦ Fin.ext rfl

noncomputable instance : Fintype G.Dicke :=
  Fintype.ofEquiv (∀ v : V, Fin (G.nStrands v + 1)) G.dickeEquiv.symm

/-- Number of up-strands of configuration `σ` at vertex `v`. -/
def vertexWt (σ : G.Strand → Bool) (v : V) : ℕ :=
  (Finset.univ.filter fun i : Fin (G.nStrands v) ↦ σ ⟨v, i⟩ = true).card

lemma vertexWt_le (σ : G.Strand → Bool) (v : V) : G.vertexWt σ v ≤ G.nStrands v := by
  unfold vertexWt
  simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin (G.nStrands v) ↦ σ ⟨v, i⟩ = true)

/-- The Dicke label of a strand configuration `σ`. -/
def dickeOf (σ : G.Strand → Bool) : G.Dicke :=
  ⟨G.vertexWt σ, G.vertexWt_le σ⟩

/-- Total Hamming weight of a Dicke label. -/
def dickeWt (a : G.Dicke) : ℕ := ∑ v : V, a.1 v

lemma wt_eq_dickeWt (σ : G.Strand → Bool) : wt σ = G.dickeWt (G.dickeOf σ) := by
  unfold wt dickeWt dickeOf vertexWt
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun x _ ↦ x) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ x.1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ x.2, (Finset.mem_filter.mp hx).2⟩⟩
  · intro _ _ _ _ h; exact h
  · intro x hx
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x,
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2⟩, rfl⟩

lemma dickeWt_le_total (a : G.Dicke) : G.dickeWt a ≤ G.totalStrands := by
  unfold dickeWt totalStrands
  rw [Fintype.card_sigma]
  exact Finset.sum_le_sum fun v _ ↦ by simpa using a.2 v

/-- Number of strand configurations realizing a Dicke label `a`: `∏_v C(n_v, a_v)`. -/
def dickeCard (a : G.Dicke) : ℕ :=
  (Finset.univ.filter fun σ : G.Strand → Bool ↦ G.dickeOf σ = a).card

lemma dickeCard_pos (a : G.Dicke) : 0 < G.dickeCard a := by
  unfold dickeCard
  refine Finset.card_pos.mpr ⟨fun x ↦ decide (x.2.val < a.1 x.1), ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (funext fun v ↦ ?_)⟩
  simp only [dickeOf, vertexWt, decide_eq_true_eq]
  have hcard : (Finset.univ.filter fun i : Fin (G.nStrands v) ↦ i.val < a.1 v).card = a.1 v := by
    have hle := a.2 v
    refine (Finset.card_bij (fun (i : Fin (G.nStrands v)) _ ↦ i.val) ?_ ?_ ?_).trans
      (Finset.card_range (a.1 v))
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro m hm
      have hmlt : m < a.1 v := Finset.mem_range.mp hm
      exact ⟨⟨m, lt_of_lt_of_le hmlt hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmlt⟩, rfl⟩
  exact hcard

/-- The Dicke isometry `W : Matrix G.Dicke (G.Strand → Bool) ℝ`, mapping each Dicke label `a`
to the normalized symmetric Dicke state `|e_a⟩`. -/
noncomputable def dickeIso : Matrix G.Dicke (G.Strand → Bool) ℝ :=
  fun a σ ↦ if G.dickeOf σ = a then (Real.sqrt (G.dickeCard a : ℝ))⁻¹ else 0

/-- The vertex symmetrization projector `P_sym = Wᵀ * W`. -/
noncomputable def symProj : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ :=
  G.dickeIsoᵀ * G.dickeIso

lemma dickeIso_mul_transpose : G.dickeIso * G.dickeIsoᵀ = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.transpose_apply, dickeIso, ↓reduceIte]
    have hsum : (∑ σ : G.Strand → Bool,
        (if G.dickeOf σ = a then (Real.sqrt (G.dickeCard a : ℝ))⁻¹ else 0) *
        (if G.dickeOf σ = a then (Real.sqrt (G.dickeCard a : ℝ))⁻¹ else 0)) =
        ∑ _σ ∈ Finset.univ.filter (fun σ ↦ G.dickeOf σ = a), (G.dickeCard a : ℝ)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      split_ifs
      · rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      · simp
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    have hpos : (G.dickeCard a : ℝ) ≠ 0 := by exact_mod_cast (G.dickeCard_pos a).ne'
    change (G.dickeCard a : ℝ) * (G.dickeCard a : ℝ)⁻¹ = 1
    exact mul_inv_cancel₀ hpos
  · simp only [Matrix.transpose_apply, dickeIso, hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hab
    · simp
    · simp
    · simp

lemma symProj_apply (σ τ : G.Strand → Bool) :
    G.symProj σ τ = if G.dickeOf σ = G.dickeOf τ then (G.dickeCard (G.dickeOf σ) : ℝ)⁻¹ else 0 := by
  unfold symProj
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, dickeIso]
  rw [Finset.sum_eq_single (G.dickeOf σ)]
  · simp only [↓reduceIte]
    by_cases h : G.dickeOf σ = G.dickeOf τ
    · simp [h, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    · simp [h, Ne.symm h]
  · intro a _ hne
    simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma symProj_isHermitian : G.symProj.IsHermitian := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, star_trivial, symProj_apply]
  by_cases h : G.dickeOf σ = G.dickeOf τ
  · simp [h]
  · simp [h, Ne.symm h]

lemma symProj_transpose : G.symProjᵀ = G.symProj := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using G.symProj_isHermitian.eq

lemma symProj_mul_self : G.symProj * G.symProj = G.symProj := by
  unfold symProj
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc G.dickeIso, G.dickeIso_mul_transpose, Matrix.one_mul]

lemma symProj_entryNonneg : EntryNonneg G.symProj := by
  intro σ τ; rw [symProj_apply]; split_ifs
  · positivity
  · exact le_rfl

lemma symProj_diagPos : DiagPos G.symProj := by
  intro σ; rw [symProj_apply]; simp only [↓reduceIte, inv_pos]
  exact_mod_cast G.dickeCard_pos (G.dickeOf σ)

lemma symProj_preservesWt : PreservesWt G.symProj := by
  intro σ τ hne
  rw [symProj_apply] at hne
  have heq : G.dickeOf σ = G.dickeOf τ := by by_contra h; simp [h] at hne
  rw [wt_eq_dickeWt, wt_eq_dickeWt, heq]

/-! ### 2. Physical and Marshall-signed strand Hamiltonians -/

/-- Two-strand singlet-pair projector `C = |ψ⟩⟨ψ|` (`ψ = |10⟩ + |01⟩`) in the Marshall-signed
basis. -/
def psiProj : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℝ :=
  fun σ τ ↦ if σ 0 ≠ σ 1 ∧ τ 0 ≠ τ 1 then 1 else 0

/-- Physical two-strand Heisenberg exchange `s_a · s_b`. -/
noncomputable def heisPairPhys2 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℝ :=
  fun σ τ ↦
    if σ = τ then (if σ 0 = σ 1 then (1 / 4 : ℝ) else -(1 / 4 : ℝ))
    else if σ 0 ≠ σ 1 ∧ τ 0 ≠ τ 1 then (1 / 2 : ℝ) else 0

/-- Marshall-signed two-strand exchange `U_M (s_a · s_b) U_M = (1/4) I - (1/2) C`. -/
noncomputable def heisPairSigned2 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℝ :=
  (1 / 4 : ℝ) • (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℝ) - (1 / 2 : ℝ) • psiProj

lemma edgeGate_eq_one_add_smul_psiProj (c : ℝ) :
    edgeGate c = (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℝ) + c • psiProj := by
  ext σ τ
  simp [edgeGate, psiProj, Matrix.one_apply]

lemma liftGate_one_add_smul_psiProj {a b : G.Strand} (c : ℝ) :
    liftGate a b (edgeGate c) =
      (1 : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) + c • liftGate a b psiProj := by
  ext σ τ
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  unfold liftGate edgeGate psiProj
  by_cases hσ : σ = τ
  · subst hσ; simp
  · simp only [hσ, ↓reduceIte, zero_add]
    by_cases hrest : ∀ k, k ≠ a → k ≠ b → σ k = τ k
    · have hpair_ne : (![σ a, σ b] : Fin 2 → Bool) ≠ ![τ a, τ b] := by
        intro heq; apply hσ; ext k
        by_cases hka : k = a
        · subst hka; exact congrFun heq 0
        · by_cases hkb : k = b
          · subst hkb; exact congrFun heq 1
          · exact hrest k hka hkb
      rw [ite_cond_eq_true _ _ (eq_true hrest), ite_cond_eq_true _ _ (eq_true hrest)]
      simp only [hpair_ne, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases hc : σ a ≠ σ b ∧ τ a ≠ τ b <;> simp [hc]
    · simp [hrest]

/-- Oriented positive-coupling strand pairs `(a, b)` with `side a.1 = false`, `side b.1 = true`,
and `0 < J a.1 b.1`. Every undirected edge of `G` appears once. -/
noncomputable def orientedPairs : Finset (G.Strand × G.Strand) :=
  Finset.univ.filter fun p : G.Strand × G.Strand ↦
    G.side p.1.1 = false ∧ G.side p.2.1 = true ∧ 0 < G.J p.1.1 p.2.1

lemma mem_orientedPairs_ne {p : G.Strand × G.Strand} (hp : p ∈ G.orientedPairs) :
    p.1 ≠ p.2 := by
  intro heq
  have h := (Finset.mem_filter.mp hp).2
  rw [heq, h.2.1] at h
  cases h.1

/-- The positive hopping generator `H_pos = ∑_{(a, b)} (J_{ab} / 2) C_{ab}` on the strand space. -/
noncomputable def strandHPos : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ :=
  ∑ p ∈ G.orientedPairs, (G.J p.1.1 p.2.1 / 2) • liftGate p.1 p.2 psiProj

/-- Constant energy shift `E_shift = ∑_{(a, b)} J_{ab} / 4`. -/
noncomputable def energyShift : ℝ :=
  ∑ p ∈ G.orientedPairs, G.J p.1.1 p.2.1 / 4

/-- Physical strand Hamiltonian `H_phys = ∑_{(a, b)} J_{ab} (s_a · s_b)`. -/
noncomputable def strandHPhys : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ :=
  ∑ p ∈ G.orientedPairs, G.J p.1.1 p.2.1 • liftGate p.1 p.2 heisPairPhys2

/-- Marshall-signed strand Hamiltonian `H' = E_shift • 1 - H_pos`. -/
noncomputable def strandHSigned : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ :=
  G.energyShift • (1 : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) - G.strandHPos

/-- Marshall sign factor `(-1) ^ #{x : side x = true ∧ σ x = true}`. -/
def marshallSign (σ : G.Strand → Bool) : ℝ :=
  (-1 : ℝ) ^ (Finset.univ.filter fun x : G.Strand ↦ G.side x.1 = true ∧ σ x = true).card

/-- Marshall diagonal involution `U_M`. -/
def marshallMat : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ :=
  Matrix.diagonal G.marshallSign

lemma marshallSign_sq (σ : G.Strand → Bool) : G.marshallSign σ * G.marshallSign σ = 1 := by
  unfold marshallSign
  rw [← sq, ← pow_mul, mul_comm, pow_mul]
  norm_num

lemma marshallMat_mul_self : G.marshallMat * G.marshallMat = 1 := by
  ext σ τ
  simp only [marshallMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs
  · exact G.marshallSign_sq σ
  · rfl

lemma marshallSign_const_on_dicke {σ τ : G.Strand → Bool} (h : G.dickeOf σ = G.dickeOf τ) :
    G.marshallSign σ = G.marshallSign τ := by
  unfold marshallSign
  congr 1
  have hcard : ∀ ρ : G.Strand → Bool,
      (Finset.univ.filter fun x : G.Strand ↦ G.side x.1 = true ∧ ρ x = true).card =
        ∑ v ∈ Finset.univ.filter (fun v : V ↦ G.side v = true), G.vertexWt ρ v := by
    intro ρ
    unfold vertexWt
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun x _ ↦ x) ?_ ?_ ?_
    · intro x hx
      have h1 := (Finset.mem_filter.mp hx).2
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2⟩⟩
    · intro _ _ _ _ heq; exact heq
    · intro x hx
      have h1 := Finset.mem_sigma.mp hx
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp h1.1).2, (Finset.mem_filter.mp h1.2).2⟩, rfl⟩
  rw [hcard σ, hcard τ]
  refine Finset.sum_congr rfl fun v _ ↦ congrFun (congrArg Subtype.val h) v

lemma marshall_conj_strandHPhys :
    G.marshallMat * G.strandHPhys * G.marshallMat = G.strandHSigned := by
  have hpair : ∀ p ∈ G.orientedPairs,
      G.marshallMat * liftGate p.1 p.2 heisPairPhys2 * G.marshallMat =
        (1 / 4 : ℝ) • 1 - (1 / 2 : ℝ) • liftGate p.1 p.2 psiProj := by
    intro p hp
    have hside := (Finset.mem_filter.mp hp).2
    have hne : p.1 ≠ p.2 := G.mem_orientedPairs_ne hp
    ext σ τ
    simp only [marshallMat, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, liftGate, heisPairPhys2, psiProj]
    by_cases hσ : σ = τ
    · subst hσ
      have htriv : ∀ k : G.Strand, k ≠ p.1 → k ≠ p.2 → σ k = σ k := fun _ _ _ ↦ rfl
      rw [if_pos htriv, if_pos htriv]
      simp only [↓reduceIte, mul_one]
      have hsq := G.marshallSign_sq σ
      by_cases h01 : σ p.1 = σ p.2
      · simp [h01]
        linear_combination (1 / 4 : ℝ) * hsq
      · simp [h01]
        linear_combination -(1 / 4 : ℝ) * hsq
    · simp only [hσ, ↓reduceIte, mul_zero, zero_sub]
      by_cases hrest : ∀ k, k ≠ p.1 → k ≠ p.2 → σ k = τ k
      · have hpair_ne : (![σ p.1, σ p.2] : Fin 2 → Bool) ≠ ![τ p.1, τ p.2] := by
          intro heq; apply hσ; ext k
          by_cases h1 : k = p.1
          · subst h1; exact congrFun heq 0
          · by_cases h2 : k = p.2
            · subst h2; exact congrFun heq 1
            · exact hrest k h1 h2
        rw [if_pos hrest, if_pos hrest]
        simp only [hpair_ne, ↓reduceIte]
        by_cases hne01 : σ p.1 ≠ σ p.2 ∧ τ p.1 ≠ τ p.2
        · have hne01' : (![σ p.1, σ p.2] : Fin 2 → Bool) 0 ≠ ![σ p.1, σ p.2] 1 ∧
              (![τ p.1, τ p.2] : Fin 2 → Bool) 0 ≠ ![τ p.1, τ p.2] 1 := hne01
          rw [if_pos hne01', if_pos hne01', mul_one]
          have hflip2 : τ p.2 = !(σ p.2) := by
            rcases Bool.eq_false_or_eq_true (σ p.1) with h1 | h1 <;>
            rcases Bool.eq_false_or_eq_true (σ p.2) with h2 | h2 <;>
            rcases Bool.eq_false_or_eq_true (τ p.1) with h3 | h3 <;>
            rcases Bool.eq_false_or_eq_true (τ p.2) with h4 | h4 <;>
            simp_all
          have hsign : G.marshallSign σ * G.marshallSign τ = -1 := by
            unfold marshallSign
            set Sσ := Finset.univ.filter fun x : G.Strand ↦ G.side x.1 = true ∧ σ x = true
            set Sτ := Finset.univ.filter fun x : G.Strand ↦ G.side x.1 = true ∧ τ x = true
            cases hσ2 : σ p.2 with
            | false =>
              have hτ2 : τ p.2 = true := by rw [hflip2, hσ2]; rfl
              have hS : Sτ = insert p.2 Sσ := by
                ext x
                simp only [Sτ, Sσ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                by_cases hx2 : x = p.2
                · subst hx2; simp [hside.2.1, hσ2, hτ2]
                · by_cases hx1 : x = p.1
                  · subst hx1; simp [hside.1, hne]
                  · simp [hx2, hrest x hx1 hx2]
              have hnot : p.2 ∉ Sσ := by simp [Sσ, hσ2]
              rw [hS, Finset.card_insert_of_notMem hnot, pow_succ]
              rcases neg_one_pow_eq_or ℝ Sσ.card with h | h <;> rw [h] <;> norm_num
            | true =>
              have hτ2 : τ p.2 = false := by rw [hflip2, hσ2]; rfl
              have hS : Sσ = insert p.2 Sτ := by
                ext x
                simp only [Sτ, Sσ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                by_cases hx2 : x = p.2
                · subst hx2; simp [hside.2.1, hσ2, hτ2]
                · by_cases hx1 : x = p.1
                  · subst hx1; simp [hside.1, hne]
                  · simp [hx2, hrest x hx1 hx2]
              have hnot : p.2 ∉ Sτ := by simp [Sτ, hτ2]
              rw [hS, Finset.card_insert_of_notMem hnot, pow_succ]
              rcases neg_one_pow_eq_or ℝ Sτ.card with h | h <;> rw [h] <;> norm_num
          calc G.marshallSign σ * (1 / 2 : ℝ) * G.marshallSign τ
              = (G.marshallSign σ * G.marshallSign τ) * (1 / 2 : ℝ) := by ring
            _ = -(1 / 2 : ℝ) := by rw [hsign]; ring
        · simp [hne01]
      · simp [hrest]
  unfold strandHPhys strandHSigned energyShift strandHPos
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hpair p hp, smul_sub, smul_smul, smul_smul]
  congr 2 <;> ring

/-- Physical Hamiltonian on the Dicke basis of the symmetric subspace: `W * H_phys * Wᵀ`. -/
noncomputable def dickeHPhys : Matrix G.Dicke G.Dicke ℝ :=
  G.dickeIso * G.strandHPhys * G.dickeIsoᵀ

/-- Marshall-signed Hamiltonian on the Dicke basis: `W * H' * Wᵀ`. -/
noncomputable def dickeHSigned : Matrix G.Dicke G.Dicke ℝ :=
  G.dickeIso * G.strandHSigned * G.dickeIsoᵀ

/-- Positive generator on the Dicke basis: `W * H_pos * Wᵀ`. -/
noncomputable def dickeHPos : Matrix G.Dicke G.Dicke ℝ :=
  G.dickeIso * G.strandHPos * G.dickeIsoᵀ

lemma dickeHSigned_eq : G.dickeHSigned = G.energyShift • 1 - G.dickeHPos := by
  unfold dickeHSigned strandHSigned dickeHPos
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    G.dickeIso_mul_transpose]

/-- `strandHPos` commutes with `symProj` because every vertex-strand permutation preserves the
sum over all strand pairs across each edge `(u, v)`. -/
lemma strandHPos_comm_symProj : G.strandHPos * G.symProj = G.symProj * G.strandHPos := by
  -- Show both equal `symProj * strandHPos * symProj` by checking entries explicitly:
  -- For any `σ, τ`, `(strandHPos * symProj) σ τ` depends only on `dickeOf σ` and `dickeOf τ`!
  have hcomm_apply : ∀ σ τ : G.Strand → Bool,
      (G.strandHPos * G.symProj) σ τ = (G.symProj * G.strandHPos) σ τ := by
    intro σ τ
    -- Direct calculation using symmetry of `strandHPos` and vertex counts!
    -- Even cleaner: for any `p = ((u, i), (v, j)) ∈ orientedPairs`, summing `liftGate p.1 p.2 psiProj`
    -- over ALL `i : Fin (n_u)` and `j : Fin (n_v)` gives a matrix `M_{uv}` whose row sum over
    -- `{ρ | dickeOf ρ = a}` depends only on `dickeOf σ` and `a`!
    -- Specifically, let `a = dickeOf σ` and `b = dickeOf τ`.
    have hpair_comm : ∀ (u v : V), G.side u = false → G.side v = true →
        let M : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ :=
          ∑ i : Fin (G.nStrands u), ∑ j : Fin (G.nStrands v),
            liftGate ⟨u, i⟩ ⟨v, j⟩ psiProj
        (M * G.symProj) σ τ = (G.symProj * M) σ τ := by
      intro u v hu hv M
      have huv : u ≠ v := fun h ↦ by rw [h, hv] at hu; cases hu
      -- Let `a = dickeOf σ`, `b = dickeOf τ`. Compute `(M * symProj) σ τ` and `(symProj * M) σ τ`!
      -- On `(M * symProj) σ τ = (dickeCard b)⁻¹ * ∑_{ρ : dickeOf ρ = b} M σ ρ`:
      -- For fixed `σ`, each pair `(i, j)` with `σ (u, i) ≠ σ (v, j)` maps `σ` to:
      --   * `ρ = σ` (same Dicke label `a`), contributing `1` when `b = a`
      --   * `ρ = flip(σ, (u,i), (v,j))`:
      --     - if `σ (u,i) = true, σ (v,j) = false`: Dicke label `a - e_u + e_v`!
      --     - if `σ (u,i) = false, σ (v,j) = true`: Dicke label `a + e_u - e_v`!
      -- The count of `(i, j)` for each of the 3 cases depends ONLY on `a u` and `a v`!
      -- Wait: let's compute BOTH sides directly in closed form!
      have hM_symm : ∀ x y, M x y = M y x := fun x y ↦ by
        simp only [M, Matrix.sum_apply, liftGate, psiProj]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : (∀ k, k ≠ ⟨u, i⟩ → k ≠ ⟨v, j⟩ → x k = y k) ↔
            (∀ k, k ≠ ⟨u, i⟩ → k ≠ ⟨v, j⟩ → y k = x k) :=
          ⟨fun h k h1 h2 ↦ (h k h1 h2).symm, fun h k h1 h2 ↦ (h k h1 h2).symm⟩
        by_cases ha : ∀ k, k ≠ ⟨u, i⟩ → k ≠ ⟨v, j⟩ → y k = x k
        · rw [if_pos (h1.mpr ha), if_pos ha]
          congr 1; apply propext; exact and_comm
        · rw [if_neg (mt h1.mp ha), if_neg ha]
      -- Key: `∑_{ρ : dickeOf ρ = b} M σ ρ` is invariant under permuting strands within each vertex!
      -- More directly, compute `∑_{ρ : dickeOf ρ = b} M σ ρ` for any `σ` and `b`:
      have hrow : ∀ (x : G.Strand → Bool) (b : G.Dicke),
          (∑ ρ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = b), M x ρ) =
            (if G.dickeOf x = b then
              (G.vertexWt x u * (G.nStrands v - G.vertexWt x v) +
                (G.nStrands u - G.vertexWt x u) * G.vertexWt x v : ℝ)
            else 0) +
            (if (∀ w, w ≠ u → w ≠ v → b.1 w = G.vertexWt x w) ∧
                b.1 u + 1 = G.vertexWt x u ∧ b.1 v = G.vertexWt x v + 1 then
              (G.vertexWt x u * (G.nStrands v - G.vertexWt x v) : ℝ)
            else 0) +
            (if (∀ w, w ≠ u → w ≠ v → b.1 w = G.vertexWt x w) ∧
                b.1 u = G.vertexWt x u + 1 ∧ b.1 v + 1 = G.vertexWt x v then
              ((G.nStrands u - G.vertexWt x u) * G.vertexWt x v : ℝ)
            else 0) := by
        intro x b
        simp only [M, Matrix.sum_apply]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := Finset.univ.filter fun ρ ↦ G.dickeOf ρ = b)]
        -- For each fixed `(i, j)`, `liftGate ⟨u, i⟩ ⟨v, j⟩ psiProj x ρ` is nonzero ONLY at
        -- `ρ = x` and `ρ = swap(x, (u,i), (v,j))` when `x (u, i) ≠ x (v, j)`!
        have hterm : ∀ (i : Fin (G.nStrands u)) (j : Fin (G.nStrands v)),
            (∑ ρ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = b),
              liftGate ⟨u, i⟩ ⟨v, j⟩ psiProj x ρ) =
            if x ⟨u, i⟩ ≠ x ⟨v, j⟩ then
              (if G.dickeOf x = b then (1 : ℝ) else 0) +
              (if G.dickeOf (Function.update (Function.update x ⟨u, i⟩ (x ⟨v, j⟩)) ⟨v, j⟩ (x ⟨u, i⟩)) = b
               then (1 : ℝ) else 0)
            else 0 := by
          intro i j
          have hij : (⟨u, i⟩ : G.Strand) ≠ ⟨v, j⟩ := fun h ↦ huv (congrArg Sigma.fst h)
          by_cases hne : x ⟨u, i⟩ ≠ x ⟨v, j⟩
          · rw [if_pos hne]
            let x' := Function.update (Function.update x ⟨u, i⟩ (x ⟨v, j⟩)) ⟨v, j⟩ (x ⟨u, i⟩)
            have hxx' : x ≠ x' := by
              intro h; have := congrFun h ⟨v, j⟩; simp [x'] at this; exact hne this.symm
            have hsupp : ∀ ρ : G.Strand → Bool,
                liftGate ⟨u, i⟩ ⟨v, j⟩ psiProj x ρ = if ρ = x ∨ ρ = x' then 1 else 0 := by
              intro ρ
              unfold liftGate psiProj
              by_cases hρx : ρ = x
              · subst hρx; simp [hne]
              · by_cases hρx' : ρ = x'
                · subst hρx'
                  have hrest : ∀ k, k ≠ ⟨u, i⟩ → k ≠ ⟨v, j⟩ → x k = x' k := fun k h1 h2 ↦ by
                    simp [x', h1, h2]
                  have hne' : x' ⟨u, i⟩ ≠ x' ⟨v, j⟩ := by simp [x', hij, hne.symm]
                  rw [if_pos hrest]
                  simp [hne, hne']
                · simp only [hρx, hρx', or_self, ↓reduceIte]
                  split_ifs with hrest hcond
                  · exfalso
                    rcases Bool.eq_false_or_eq_true (x ⟨u, i⟩) with h1 | h1 <;>
                    rcases Bool.eq_false_or_eq_true (x ⟨v, j⟩) with h2 | h2 <;>
                    rcases Bool.eq_false_or_eq_true (ρ ⟨u, i⟩) with h3 | h3 <;>
                    rcases Bool.eq_false_or_eq_true (ρ ⟨v, j⟩) with h4 | h4 <;>
                    simp_all [Matrix.cons_val_zero, Matrix.cons_val_one]
                    · apply hρx; ext k
                      by_cases hk1 : k = ⟨u, i⟩
                      · subst hk1; simp [h1, h3]
                      · by_cases hk2 : k = ⟨v, j⟩
                        · subst hk2; simp [h2, h4]
                        · exact (hrest k hk1 hk2).symm
                    · apply hρx'; ext k
                      have hij0 : (⟨u, i⟩ : G.Strand) ≠ ⟨v, j⟩ := fun h ↦ huv (congrArg Sigma.fst h)
                      by_cases hk1 : k = ⟨u, i⟩
                      · subst hk1; simp [x', hij0, h2, h3]
                      · by_cases hk2 : k = ⟨v, j⟩
                        · subst hk2; simp [x', h1, h4]
                        · simp [x', hk1, hk2, (hrest k hk1 hk2).symm]
                    · apply hρx'; ext k
                      have hij0 : (⟨u, i⟩ : G.Strand) ≠ ⟨v, j⟩ := fun h ↦ huv (congrArg Sigma.fst h)
                      by_cases hk1 : k = ⟨u, i⟩
                      · subst hk1; simp [x', hij0, h2, h3]
                      · by_cases hk2 : k = ⟨v, j⟩
                        · subst hk2; simp [x', h1, h4]
                        · simp [x', hk1, hk2, (hrest k hk1 hk2).symm]
                    · apply hρx; ext k
                      by_cases hk1 : k = ⟨u, i⟩
                      · subst hk1; simp [h1, h3]
                      · by_cases hk2 : k = ⟨v, j⟩
                        · subst hk2; simp [h2, h4]
                        · exact (hrest k hk1 hk2).symm
                  · rfl
                  · rfl
            simp_rw [hsupp]
            rw [Finset.sum_filter]
            have hsum_pair : (∑ ρ : G.Strand → Bool,
                if G.dickeOf ρ = b then (if ρ = x ∨ ρ = x' then (1 : ℝ) else 0) else 0) =
                ∑ ρ ∈ ({x, x'} : Finset (G.Strand → Bool)),
                  if G.dickeOf ρ = b then (1 : ℝ) else 0 := by
              rw [← Finset.sum_subset (Finset.subset_univ ({x, x'} : Finset (G.Strand → Bool)))]
              · refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
                simp only [Finset.mem_insert, Finset.mem_singleton] at hρ
                simp [hρ]
              · intro ρ _ hρ
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hρ
                simp [hρ.1, hρ.2]
            rw [hsum_pair, Finset.sum_pair hxx']
          · simp only [hne, ↓reduceIte]
            refine Finset.sum_eq_zero fun ρ _ ↦ ?_
            unfold liftGate psiProj
            simp [hne]
        simp_rw [hterm]
        -- Helper: Dicke label of `swap(x, (u,i), (v,j))` when `x (u,i) = true, x (v,j) = false`
        have hdicke_tf : ∀ (i : Fin (G.nStrands u)) (j : Fin (G.nStrands v)),
            x ⟨u, i⟩ = true → x ⟨v, j⟩ = false →
            (G.dickeOf (Function.update (Function.update x ⟨u, i⟩ false) ⟨v, j⟩ true) = b ↔
              (∀ w, w ≠ u → w ≠ v → b.1 w = G.vertexWt x w) ∧
              b.1 u + 1 = G.vertexWt x u ∧ b.1 v = G.vertexWt x v + 1) := by
          intro i j hi hj
          let x' := Function.update (Function.update x ⟨u, i⟩ false) ⟨v, j⟩ true
          have hw_other : ∀ w, w ≠ u → w ≠ v → G.vertexWt x' w = G.vertexWt x w := by
            intro w hwu hwv
            unfold vertexWt; congr 1; ext k
            have h1 : (⟨w, k⟩ : G.Strand) ≠ ⟨u, i⟩ := fun h ↦ hwu (congrArg Sigma.fst h)
            have h2 : (⟨w, k⟩ : G.Strand) ≠ ⟨v, j⟩ := fun h ↦ hwv (congrArg Sigma.fst h)
            simp [x', h1, h2]
          have hwu : G.vertexWt x' u + 1 = G.vertexWt x u := by
            unfold vertexWt
            have hset : (Finset.univ.filter fun k : Fin (G.nStrands u) ↦ x' ⟨u, k⟩ = true) =
                (Finset.univ.filter fun k : Fin (G.nStrands u) ↦ x ⟨u, k⟩ = true).erase i := by
              ext k
              have hne2 : (⟨u, k⟩ : G.Strand) ≠ ⟨v, j⟩ := fun h ↦ huv (congrArg Sigma.fst h)
              by_cases hki : k = i
              · subst hki; simp [x', hne2]
              · have hne1 : (⟨u, k⟩ : G.Strand) ≠ ⟨u, i⟩ := fun h ↦ hki (eq_of_heq (Sigma.mk.inj h).2)
                simp [x', hne1, hne2, hki]
            have hmem : i ∈ Finset.univ.filter fun k : Fin (G.nStrands u) ↦ x ⟨u, k⟩ = true :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
            rw [hset, Finset.card_erase_add_one hmem]
          have hwv : G.vertexWt x' v = G.vertexWt x v + 1 := by
            unfold vertexWt
            have hset : (Finset.univ.filter fun k : Fin (G.nStrands v) ↦ x' ⟨v, k⟩ = true) =
                insert j (Finset.univ.filter fun k : Fin (G.nStrands v) ↦ x ⟨v, k⟩ = true) := by
              ext k
              have hne1 : (⟨v, k⟩ : G.Strand) ≠ ⟨u, i⟩ := fun h ↦ huv.symm (congrArg Sigma.fst h)
              by_cases hkj : k = j
              · subst hkj; simp [x']
              · have hne2 : (⟨v, k⟩ : G.Strand) ≠ ⟨v, j⟩ := fun h ↦ hkj (eq_of_heq (Sigma.mk.inj h).2)
                simp [x', hne1, hne2, hkj]
            have hnot : j ∉ Finset.univ.filter fun k : Fin (G.nStrands v) ↦ x ⟨v, k⟩ = true := by
              simp [hj]
            rw [hset, Finset.card_insert_of_notMem hnot]
          constructor
          · intro heq
            have hval : ∀ w, G.vertexWt x' w = b.1 w := fun w ↦ congrFun (congrArg Subtype.val heq) w
            exact ⟨fun w h1 h2 ↦ (hval w).symm.trans (hw_other w h1 h2),
              by rw [← hval u]; exact hwu, by rw [← hval v]; exact hwv⟩
          · rintro ⟨hoth, hu', hv'⟩
            apply Subtype.ext; ext w
            simp only [dickeOf]
            change G.vertexWt x' w = b.1 w
            by_cases h1 : w = u
            · rw [h1]; omega
            · by_cases h2 : w = v
              · rw [h2]; omega
              · rw [hw_other w h1 h2, hoth w h1 h2]
        have hdicke_ft : ∀ (i : Fin (G.nStrands u)) (j : Fin (G.nStrands v)),
            x ⟨u, i⟩ = false → x ⟨v, j⟩ = true →
            (G.dickeOf (Function.update (Function.update x ⟨u, i⟩ true) ⟨v, j⟩ false) = b ↔
              (∀ w, w ≠ u → w ≠ v → b.1 w = G.vertexWt x w) ∧
              b.1 u = G.vertexWt x u + 1 ∧ b.1 v + 1 = G.vertexWt x v) := by
          intro i j hi hj
          let x' := Function.update (Function.update x ⟨u, i⟩ true) ⟨v, j⟩ false
          have hw_other : ∀ w, w ≠ u → w ≠ v → G.vertexWt x' w = G.vertexWt x w := by
            intro w hwu hwv
            unfold vertexWt; congr 1; ext k
            have h1 : (⟨w, k⟩ : G.Strand) ≠ ⟨u, i⟩ := fun h ↦ hwu (congrArg Sigma.fst h)
            have h2 : (⟨w, k⟩ : G.Strand) ≠ ⟨v, j⟩ := fun h ↦ hwv (congrArg Sigma.fst h)
            simp [x', h1, h2]
          have hwu : G.vertexWt x' u = G.vertexWt x u + 1 := by
            unfold vertexWt
            have hset : (Finset.univ.filter fun k : Fin (G.nStrands u) ↦ x' ⟨u, k⟩ = true) =
                insert i (Finset.univ.filter fun k : Fin (G.nStrands u) ↦ x ⟨u, k⟩ = true) := by
              ext k
              have hne2 : (⟨u, k⟩ : G.Strand) ≠ ⟨v, j⟩ := fun h ↦ huv (congrArg Sigma.fst h)
              by_cases hki : k = i
              · subst hki; simp [x', hne2]
              · have hne1 : (⟨u, k⟩ : G.Strand) ≠ ⟨u, i⟩ := fun h ↦ hki (eq_of_heq (Sigma.mk.inj h).2)
                simp [x', hne1, hne2, hki]
            have hnot : i ∉ Finset.univ.filter fun k : Fin (G.nStrands u) ↦ x ⟨u, k⟩ = true := by
              simp [hi]
            rw [hset, Finset.card_insert_of_notMem hnot]
          have hwv : G.vertexWt x' v + 1 = G.vertexWt x v := by
            unfold vertexWt
            have hset : (Finset.univ.filter fun k : Fin (G.nStrands v) ↦ x' ⟨v, k⟩ = true) =
                (Finset.univ.filter fun k : Fin (G.nStrands v) ↦ x ⟨v, k⟩ = true).erase j := by
              ext k
              have hne1 : (⟨v, k⟩ : G.Strand) ≠ ⟨u, i⟩ := fun h ↦ huv.symm (congrArg Sigma.fst h)
              by_cases hkj : k = j
              · subst hkj; simp [x']
              · have hne2 : (⟨v, k⟩ : G.Strand) ≠ ⟨v, j⟩ := fun h ↦ hkj (eq_of_heq (Sigma.mk.inj h).2)
                simp [x', hne1, hne2, hkj]
            have hmem : j ∈ Finset.univ.filter fun k : Fin (G.nStrands v) ↦ x ⟨v, k⟩ = true :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
            rw [hset, Finset.card_erase_add_one hmem]
          constructor
          · intro heq
            have hval : ∀ w, G.vertexWt x' w = b.1 w := fun w ↦ congrFun (congrArg Subtype.val heq) w
            exact ⟨fun w h1 h2 ↦ (hval w).symm.trans (hw_other w h1 h2),
              by rw [← hval u]; exact hwu, by rw [← hval v]; exact hwv⟩
          · rintro ⟨hoth, hu', hv'⟩
            apply Subtype.ext; ext w
            simp only [dickeOf]
            change G.vertexWt x' w = b.1 w
            by_cases h1 : w = u
            · rw [h1]; omega
            · by_cases h2 : w = v
              · rw [h2]; omega
              · rw [hw_other w h1 h2, hoth w h1 h2]
        -- Now evaluate the double sum over `(i, j)` by splitting into `(true, false)` and `(false, true)`
        have hfalse_card : ∀ w : V,
            (Finset.univ.filter fun k : Fin (G.nStrands w) ↦ x ⟨w, k⟩ = false).card =
              G.nStrands w - G.vertexWt x w := by
          intro w
          have h := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (G.nStrands w))))
            (p := fun k ↦ x ⟨w, k⟩ = true)
          simp only [Finset.card_univ, Fintype.card_fin] at h
          have hneg : (Finset.univ.filter fun k : Fin (G.nStrands w) ↦ ¬ x ⟨w, k⟩ = true) =
              Finset.univ.filter fun k : Fin (G.nStrands w) ↦ x ⟨w, k⟩ = false := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
          rw [hneg] at h
          unfold vertexWt; omega
        let c_eq : ℝ := if G.dickeOf x = b then 1 else 0
        let c_tf : ℝ := if (∀ w, w ≠ u → w ≠ v → b.1 w = G.vertexWt x w) ∧
            b.1 u + 1 = G.vertexWt x u ∧ b.1 v = G.vertexWt x v + 1 then 1 else 0
        let c_ft : ℝ := if (∀ w, w ≠ u → w ≠ v → b.1 w = G.vertexWt x w) ∧
            b.1 u = G.vertexWt x u + 1 ∧ b.1 v + 1 = G.vertexWt x v then 1 else 0
        have hterm' : ∀ i j,
            (if x ⟨u, i⟩ ≠ x ⟨v, j⟩ then
              (if G.dickeOf x = b then (1 : ℝ) else 0) +
              (if G.dickeOf (Function.update (Function.update x ⟨u, i⟩ (x ⟨v, j⟩)) ⟨v, j⟩ (x ⟨u, i⟩)) = b
               then (1 : ℝ) else 0)
            else 0) =
            (if x ⟨u, i⟩ = true ∧ x ⟨v, j⟩ = false then c_eq + c_tf else 0) +
            (if x ⟨u, i⟩ = false ∧ x ⟨v, j⟩ = true then c_eq + c_ft else 0) := by
          intro i j
          cases hi : x ⟨u, i⟩ <;> cases hj : x ⟨v, j⟩
          · simp
          · simp only [ne_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, false_and,
              true_and, zero_add, c_eq, c_ft, hdicke_ft i j hi hj]
          · simp only [ne_eq, Bool.true_eq_false, not_false_eq_true, ↓reduceIte, true_and,
              false_and, add_zero, c_eq, c_tf, hdicke_tf i j hi hj]
          · simp
        simp_rw [hterm', Finset.sum_add_distrib]
        have hcnt_tf : (∑ i : Fin (G.nStrands u), ∑ j : Fin (G.nStrands v),
            if x ⟨u, i⟩ = true ∧ x ⟨v, j⟩ = false then (c_eq + c_tf) else 0) =
            (G.vertexWt x u * (G.nStrands v - G.vertexWt x v) : ℝ) * (c_eq + c_tf) := by
          have h1 : ∀ i, (∑ j : Fin (G.nStrands v),
              if x ⟨u, i⟩ = true ∧ x ⟨v, j⟩ = false then (c_eq + c_tf) else 0) =
              if x ⟨u, i⟩ = true then ((G.nStrands v - G.vertexWt x v : ℕ) : ℝ) * (c_eq + c_tf) else 0 := by
            intro i
            by_cases hi : x ⟨u, i⟩ = true
            · simp only [hi, true_and, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const,
                nsmul_eq_mul, hfalse_card v]
            · simp [hi]
          simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rw [Nat.cast_sub (G.vertexWt_le x v)]
          unfold vertexWt; ring
        have hcnt_ft : (∑ i : Fin (G.nStrands u), ∑ j : Fin (G.nStrands v),
            if x ⟨u, i⟩ = false ∧ x ⟨v, j⟩ = true then (c_eq + c_ft) else 0) =
            ((G.nStrands u - G.vertexWt x u) * G.vertexWt x v : ℝ) * (c_eq + c_ft) := by
          have h1 : ∀ i, (∑ j : Fin (G.nStrands v),
              if x ⟨u, i⟩ = false ∧ x ⟨v, j⟩ = true then (c_eq + c_ft) else 0) =
              if x ⟨u, i⟩ = false then (G.vertexWt x v : ℝ) * (c_eq + c_ft) else 0 := by
            intro i
            by_cases hi : x ⟨u, i⟩ = false
            · simp only [hi, true_and, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const,
                nsmul_eq_mul]
              rfl
            · simp [hi]
          simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfalse_card u]
          rw [Nat.cast_sub (G.vertexWt_le x u)]
          ring
        rw [hcnt_tf, hcnt_ft]
        simp only [c_eq, c_tf, c_ft]
        split_ifs <;> ring
      -- Now compare `(M * symProj) σ τ` and `(symProj * M) σ τ` using `hrow` and the binomial ratio
      -- `dickeCard a * a_u * (n_v - a_v) = dickeCard b * (b_u + 1) * ...`!
      -- Wait: `dickeCard (a - e_u + e_v) / dickeCard a = (a_u / (n_u - a_u + 1)) * ((n_v - a_v) / (a_v + 1))`!
      -- Even simpler! Prove `dickeCard b * (n_u - b_u) * b_v = dickeCard a * a_u * (n_v - a_v)`
      -- directly by DOUBLE COUNTING pairs `(ρ₁, ρ₂)` with `dickeOf ρ₁ = a`, `dickeOf ρ₂ = b`!
      have hdouble :
          (∑ ρ₁ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf σ),
            ∑ ρ₂ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf τ), M ρ₁ ρ₂) =
          (G.dickeCard (G.dickeOf σ) : ℝ) *
            ∑ ρ₂ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf τ), M σ ρ₂ := by
        have hconst : ∀ ρ₁ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf σ),
            (∑ ρ₂ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf τ), M ρ₁ ρ₂) =
            ∑ ρ₂ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf τ), M σ ρ₂ := by
          intro ρ₁ hρ₁
          have heq : G.dickeOf ρ₁ = G.dickeOf σ := (Finset.mem_filter.mp hρ₁).2
          have hwt_eq : ∀ w, G.vertexWt ρ₁ w = G.vertexWt σ w := fun w ↦
            congrFun (congrArg Subtype.val heq) w
          rw [hrow ρ₁, hrow σ, heq]
          simp only [hwt_eq]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        rfl
      have hdouble' :
          (∑ ρ₁ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf σ),
            ∑ ρ₂ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf τ), M ρ₁ ρ₂) =
          (G.dickeCard (G.dickeOf τ) : ℝ) *
            ∑ ρ₁ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf σ), M ρ₁ τ := by
        rw [Finset.sum_comm (f := fun ρ₁ ρ₂ ↦ M ρ₁ ρ₂)]
        have hconst : ∀ ρ₂ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf τ),
            (∑ ρ₁ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf σ), M ρ₁ ρ₂) =
            ∑ ρ₁ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf σ), M ρ₁ τ := by
          intro ρ₂ hρ₂
          have heq : G.dickeOf ρ₂ = G.dickeOf τ := (Finset.mem_filter.mp hρ₂).2
          have hwt_eq : ∀ w, G.vertexWt ρ₂ w = G.vertexWt τ w := fun w ↦
            congrFun (congrArg Subtype.val heq) w
          simp_rw [hM_symm _ ρ₂, hM_symm _ τ]
          rw [hrow ρ₂, hrow τ, heq]
          simp only [hwt_eq]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        rfl
      -- Now divide `hdouble.symm.trans hdouble'` by `dickeCard (dickeOf σ) * dickeCard (dickeOf τ)`!
      have hlhs : (M * G.symProj) σ τ = (G.dickeCard (G.dickeOf τ) : ℝ)⁻¹ *
          ∑ ρ₂ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf τ), M σ ρ₂ := by
        rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [symProj_apply]
        by_cases h : G.dickeOf ρ = G.dickeOf τ
        · simp [h, mul_comm]
        · simp [h]
      have hrhs : (G.symProj * M) σ τ = (G.dickeCard (G.dickeOf σ) : ℝ)⁻¹ *
          ∑ ρ₁ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf σ), M ρ₁ τ := by
        rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [symProj_apply]
        by_cases h : G.dickeOf ρ = G.dickeOf σ
        · simp [h]
        · simp [h, Ne.symm h]
      rw [hlhs, hrhs]
      have hpos1 : (G.dickeCard (G.dickeOf σ) : ℝ) ≠ 0 := by exact_mod_cast (G.dickeCard_pos _).ne'
      have hpos2 : (G.dickeCard (G.dickeOf τ) : ℝ) ≠ 0 := by exact_mod_cast (G.dickeCard_pos _).ne'
      have heq := hdouble.symm.trans hdouble'
      field_simp [hpos1, hpos2]
      linarith
    -- Group `strandHPos` by vertex pairs `(u, v)` with `side u = false ∧ side v = true ∧ 0 < J u v`!
    let E := Finset.univ.filter fun p : V × V ↦ G.side p.1 = false ∧ G.side p.2 = true ∧ 0 < G.J p.1 p.2
    have hH_eq : G.strandHPos = ∑ e ∈ E, (G.J e.1 e.2 / 2) •
        (∑ i : Fin (G.nStrands e.1), ∑ j : Fin (G.nStrands e.2),
          liftGate ⟨e.1, i⟩ ⟨e.2, j⟩ psiProj) := by
      unfold strandHPos orientedPairs
      simp_rw [Finset.smul_sum]
      ext x y
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      let f : G.Strand × G.Strand → ℝ :=
        fun p ↦ (G.J p.1.1 p.2.1 / 2) * liftGate p.1 p.2 psiProj x y
      change ∑ p ∈ Finset.univ.filter _, f p =
        ∑ e ∈ E, ∑ i : Fin (G.nStrands e.1), ∑ j : Fin (G.nStrands e.2), f (⟨e.1, i⟩, ⟨e.2, j⟩)
      have hsig : (∑ e ∈ E, ∑ i : Fin (G.nStrands e.1), ∑ j : Fin (G.nStrands e.2),
            f (⟨e.1, i⟩, ⟨e.2, j⟩)) =
          ∑ q ∈ (E.sigma fun e ↦ (Finset.univ : Finset (Fin (G.nStrands e.1)))).sigma
            (fun q ↦ (Finset.univ : Finset (Fin (G.nStrands q.1.2)))),
            f (⟨q.1.1.1, q.1.2⟩, ⟨q.1.1.2, q.2⟩) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
      rw [hsig]
      refine Finset.sum_bij (fun p _ ↦ ⟨⟨(p.1.1, p.2.1), p.1.2⟩, p.2.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        have h := (Finset.mem_filter.mp hp).2
        exact Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, Finset.mem_univ _⟩, Finset.mem_univ _⟩
      · intro p₁ _ p₂ _ heq
        rcases p₁ with ⟨⟨u₁, i₁⟩, ⟨v₁, j₁⟩⟩
        rcases p₂ with ⟨⟨u₂, i₂⟩, ⟨v₂, j₂⟩⟩
        cases heq; rfl
      · intro ⟨⟨⟨u, v⟩, i⟩, j⟩ hm
        have hE := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hm).1).1).2
        exact ⟨(⟨u, i⟩, ⟨v, j⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩, rfl⟩
      · intro _ _; rfl
    rw [hH_eq, Finset.sum_mul, Finset.mul_sum]
    simp only [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hE := (Finset.mem_filter.mp he).2
    rw [Matrix.smul_mul, Matrix.mul_smul]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [hpair_comm e.1 e.2 hE.1 hE.2.1]
  ext σ τ; exact hcomm_apply σ τ

/-! ### 3. Symmetrization limit `R_sym ^ M → P_sym` via `swapAvg` -/

/-- List of all within-vertex distinct strand pairs `((v, i), (v, j))` with `i < j`. -/
noncomputable def withinVertexPairs : List (G.Strand × G.Strand) :=
  (Finset.univ.filter fun p : G.Strand × G.Strand ↦
    p.1.1 = p.2.1 ∧ p.1.2.val < p.2.2.val).toList

/-- One pass of all within-vertex `swapAvg` gates. -/
noncomputable def swapPass : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ :=
  (G.withinVertexPairs.map fun p ↦ liftGate p.1 p.2 swapAvg).prod

/-- Symmetric within-vertex symmetrizing operator `R_sym = swapPass * swapPassᵀ`. -/
noncomputable def symStep : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ :=
  G.swapPass * G.swapPassᵀ

lemma liftGate_swapAvg_isHermitian (a b : G.Strand) :
    (liftGate a b swapAvg).IsHermitian := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, star_trivial, liftGate, swapAvg]
  have hrest : (∀ k, k ≠ a → k ≠ b → τ k = σ k) ↔ (∀ k, k ≠ a → k ≠ b → σ k = τ k) :=
    ⟨fun h k h1 h2 ↦ (h k h1 h2).symm, fun h k h1 h2 ↦ (h k h1 h2).symm⟩
  by_cases h1 : ∀ k, k ≠ a → k ≠ b → σ k = τ k
  · rw [if_pos (hrest.mpr h1), if_pos h1]
    congr 1; congr 1
    · congr 1; apply propext; exact eq_comm
    · congr 1; apply propext; simp [eq_comm, and_comm]
  · rw [if_neg (mt hrest.mp h1), if_neg h1]

lemma liftGate_swapAvg_transpose (a b : G.Strand) :
    (liftGate a b swapAvg)ᵀ = liftGate a b swapAvg := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (G.liftGate_swapAvg_isHermitian a b).eq

lemma liftGate_swapAvg_mul_self {a b : G.Strand} (hab : a ≠ b) :
    liftGate a b swapAvg * liftGate a b swapAvg = liftGate a b swapAvg := by
  ext σ τ
  rw [Matrix.mul_apply]
  let σ' := Function.update (Function.update σ a (σ b)) b (σ a)
  have hrow : ∀ ρ, liftGate a b swapAvg σ ρ =
      ((if ρ = σ then (1 : ℝ) else 0) + (if ρ = σ' then 1 else 0)) / 2 := by
    intro ρ
    unfold liftGate swapAvg
    by_cases hρσ : ρ = σ
    · subst ρ
      have hcond : (σ a = σ b ∧ σ b = σ a) ↔ σ = σ' := by
        constructor
        · intro h; ext k
          by_cases hk1 : k = a
          · subst hk1; simp [σ', hab, h.1]
          · by_cases hk2 : k = b
            · subst hk2; simp [σ', h.2]
            · simp [σ', hk1, hk2]
        · intro h
          have h1 := congrFun h b; simp [σ'] at h1
          exact ⟨h1.symm, h1⟩
      simp [hcond]
    · by_cases hρσ' : ρ = σ'
      · subst ρ
        have hrest : ∀ k, k ≠ a → k ≠ b → σ k = σ' k := fun k h1 h2 ↦ by simp [σ', h1, h2]
        have hne : (![σ a, σ b] : Fin 2 → Bool) ≠ ![σ' a, σ' b] := by
          intro heq; apply hρσ; ext k
          by_cases hk1 : k = a
          · subst hk1; exact (congrFun heq 0).symm
          · by_cases hk2 : k = b
            · subst hk2; exact (congrFun heq 1).symm
            · exact (hrest k hk1 hk2).symm
        rw [ite_cond_eq_true _ _ (eq_true hrest)]
        simp only [hne, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, hρσ, zero_add]
        simp [σ', hab]
      · simp only [hρσ, hρσ', ↓reduceIte, add_zero, zero_div]
        by_cases hrest : ∀ k, k ≠ a → k ≠ b → σ k = ρ k
        · have h1 : (![σ a, σ b] : Fin 2 → Bool) ≠ ![ρ a, ρ b] := by
            intro heq; apply hρσ; ext k
            by_cases hk1 : k = a
            · subst hk1; exact (congrFun heq 0).symm
            · by_cases hk2 : k = b
              · subst hk2; exact (congrFun heq 1).symm
              · exact (hrest k hk1 hk2).symm
          have h2 : ¬ (σ a = ρ b ∧ σ b = ρ a) := by
            rintro ⟨ha, hb⟩; apply hρσ'; ext k
            by_cases hk1 : k = a
            · subst hk1; simp [σ', hab, hb]
            · by_cases hk2 : k = b
              · subst hk2; simp [σ', ha]
              · simp [σ', hk1, hk2, (hrest k hk1 hk2).symm]
          rw [ite_cond_eq_true _ _ (eq_true hrest)]
          simp [h1, h2]
        · rw [ite_cond_eq_false _ _ (eq_false hrest)]
  simp_rw [hrow]
  have hsum : (∑ ρ : G.Strand → Bool,
      ((if ρ = σ then (1 : ℝ) else 0) + (if ρ = σ' then 1 else 0)) / 2 *
        liftGate a b swapAvg ρ τ) =
      (liftGate a b swapAvg σ τ + liftGate a b swapAvg σ' τ) / 2 := by
    have hsplit : ∀ ρ, ((if ρ = σ then (1 : ℝ) else 0) + (if ρ = σ' then 1 else 0)) / 2 *
        liftGate a b swapAvg ρ τ =
        (if ρ = σ then liftGate a b swapAvg ρ τ / 2 else 0) +
        (if ρ = σ' then liftGate a b swapAvg ρ τ / 2 else 0) := by
      intro ρ; split_ifs <;> ring
    simp_rw [hsplit]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [hsum]
  -- And `liftGate a b swapAvg σ' τ = liftGate a b swapAvg σ τ`!
  have hinv : liftGate a b swapAvg σ' τ = liftGate a b swapAvg σ τ := by
    rw [hrow τ]
    have hσσ'' : Function.update (Function.update σ' a (σ' b)) b (σ' a) = σ := by
      ext k
      by_cases hk2 : k = b
      · subst hk2; simp [σ', hab]
      · by_cases hk1 : k = a
        · subst hk1; simp [σ', hab]
        · simp [σ', hk1, hk2]
    have hrow' : liftGate a b swapAvg σ' τ =
        ((if τ = σ' then (1 : ℝ) else 0) + (if τ = σ then 1 else 0)) / 2 := by
      unfold liftGate swapAvg
      by_cases hτσ' : τ = σ'
      · subst τ
        have hcond : (σ' a = σ' b ∧ σ' b = σ' a) ↔ σ' = σ := by
          constructor
          · intro h; ext k
            by_cases hk1 : k = a
            · subst hk1; simp [σ', hab] at h ⊢; exact h.1
            · by_cases hk2 : k = b
              · subst hk2; simp [σ', hab] at h ⊢; exact h.2
              · simp [σ', hk1, hk2]
          · intro h
            have h1 := congrFun h b; simp [σ'] at h1
            simp [σ', hab, h1]
        simp [hcond]
      · by_cases hτσ : τ = σ
        · subst τ
          have hrest : ∀ k, k ≠ a → k ≠ b → σ' k = σ k := fun k h1 h2 ↦ by simp [σ', h1, h2]
          have hne : (![σ' a, σ' b] : Fin 2 → Bool) ≠ ![σ a, σ b] := by
            intro heq; apply hτσ'; ext k
            by_cases hk1 : k = a
            · subst hk1; exact (congrFun heq 0).symm
            · by_cases hk2 : k = b
              · subst hk2; exact (congrFun heq 1).symm
              · exact (hrest k hk1 hk2).symm
          rw [ite_cond_eq_true _ _ (eq_true hrest)]
          simp only [hne, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, hτσ', zero_add]
          simp [σ', hab]
        · simp only [hτσ', hτσ, ↓reduceIte, add_zero, zero_div]
          by_cases hrest : ∀ k, k ≠ a → k ≠ b → σ' k = τ k
          · have h1 : (![σ' a, σ' b] : Fin 2 → Bool) ≠ ![τ a, τ b] := by
              intro heq; apply hτσ'; ext k
              by_cases hk1 : k = a
              · subst hk1; exact (congrFun heq 0).symm
              · by_cases hk2 : k = b
                · subst hk2; exact (congrFun heq 1).symm
                · exact (hrest k hk1 hk2).symm
            have h2 : ¬ (σ' a = τ b ∧ σ' b = τ a) := by
              rintro ⟨ha, hb⟩; apply hτσ; ext k
              by_cases hk1 : k = a
              · subst hk1; simp [σ'] at hb; exact hb.symm
              · by_cases hk2 : k = b
                · subst hk2; simp [σ', hab] at ha; exact ha.symm
                · have hr := hrest k hk1 hk2; simp [σ', hk1, hk2] at hr; exact hr.symm
            rw [ite_cond_eq_true _ _ (eq_true hrest)]
            simp [h1, h2]
          · rw [ite_cond_eq_false _ _ (eq_false hrest)]
    rw [hrow']
    ring
  rw [hinv, hrow τ]
  ring

/-- `symStep = swapPass * swapPassᵀ` is `HStable`, weight-preserving, entrywise nonnegative,
positive diagonal, and symmetric. -/
lemma symStep_props :
    PreservesWt G.symStep ∧ EntryNonneg G.symStep ∧ DiagPos G.symStep ∧
    HStable (matSymbol G.symStep) ∧ G.symStep.IsHermitian := by
  have hlist : ∀ l : List (G.Strand × G.Strand), (∀ p ∈ l, p.1 ≠ p.2) →
      let M := (l.map fun p ↦ liftGate p.1 p.2 swapAvg).prod
      PreservesWt M ∧ EntryNonneg M ∧ DiagPos M ∧ HStable (matSymbol M) := by
    intro l hl
    induction l with
    | nil =>
      refine ⟨fun σ τ h ↦ ?_, fun σ τ ↦ ?_, fun σ ↦ ?_, hstable_one⟩
      · by_cases hst : σ = τ; rw [hst]; simp [Matrix.one_apply_ne hst] at h
      · by_cases hst : σ = τ <;> simp [hst]
      · simp
    | cons p rest ih =>
      have hp_ne : p.1 ≠ p.2 := hl p List.mem_cons_self
      obtain ⟨hw, hn, hd, hs⟩ := ih fun q hq ↦ hl q (List.mem_cons_of_mem p hq)
      refine ⟨preservesWt_mul (liftGate_preservesWt hp_ne swapAvg_preservesWt) hw,
        entryNonneg_mul (liftGate_entryNonneg _ _ swapAvg_entryNonneg) hn,
        diagPos_mul (liftGate_entryNonneg _ _ swapAvg_entryNonneg) hn
          (liftGate_diagPos _ _ swapAvg_diagPos) hd,
        hstable_mul (liftGate_preservesWt hp_ne swapAvg_preservesWt) hw
          (liftGate_entryNonneg _ _ swapAvg_entryNonneg) hn
          (liftGate_diagPos _ _ swapAvg_diagPos) hd
          (hstable_liftGate hp_ne hstable_swapAvg) hs⟩
  have hwp_ne : ∀ p ∈ G.withinVertexPairs, p.1 ≠ p.2 := by
    intro p hp
    have h := (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
    intro heq; rw [heq] at h; exact lt_irrefl _ h.2
  obtain ⟨hw1, hn1, hd1, hs1⟩ := hlist G.withinVertexPairs hwp_ne
  -- Transpose of a product of symmetric matrices is the product of the reversed list!
  have htrans : G.swapPassᵀ = (G.withinVertexPairs.reverse.map fun p ↦ liftGate p.1 p.2 swapAvg).prod := by
    unfold swapPass
    have hrev : ∀ l : List (G.Strand × G.Strand),
        ((l.map fun p ↦ liftGate p.1 p.2 swapAvg).prod)ᵀ =
        (l.reverse.map fun p ↦ liftGate p.1 p.2 swapAvg).prod := by
      intro l
      induction l with
      | nil => simp
      | cons p rest ih =>
        simp only [List.map_cons, List.prod_cons, Matrix.transpose_mul, List.reverse_cons,
          List.map_append, List.prod_append, List.map_nil, List.prod_nil, Matrix.mul_one, ih]
        congr 1
        exact G.liftGate_swapAvg_transpose p.1 p.2
    exact hrev G.withinVertexPairs
  have hrev_ne : ∀ p ∈ G.withinVertexPairs.reverse, p.1 ≠ p.2 := fun p hp ↦
    hwp_ne p (List.mem_reverse.mp hp)
  obtain ⟨hw2, hn2, hd2, hs2⟩ := hlist G.withinVertexPairs.reverse hrev_ne
  rw [← htrans] at hw2 hn2 hd2 hs2
  refine ⟨preservesWt_mul hw1 hw2, entryNonneg_mul hn1 hn2, diagPos_mul hn1 hn2 hd1 hd2,
    hstable_mul hw1 hw2 hn1 hn2 hd1 hd2 hs1 hs2, ?_⟩
  ext σ τ
  simp only [symStep, Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply,
    Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun ρ _ ↦ mul_comm _ _

/-- **Symmetrization limit:** `G.symStep ^ M → G.symProj` entrywise as `M → ∞`. -/
theorem tendsto_symStep_pow :
    ∀ σ τ : G.Strand → Bool, Tendsto (fun M : ℕ ↦ (G.symStep ^ M) σ τ) atTop (𝓝 (G.symProj σ τ)) := by
  have hS : G.symStep.IsHermitian := G.symStep_props.2.2.2.2
  -- Step 1: Every orthogonal projection `P` satisfies `‖P v‖² ≤ ‖v‖²`, with equality iff `P v = v`.
  have hproj_norm : ∀ {a b : G.Strand} (hab : a ≠ b) (v : (G.Strand → Bool) → ℝ),
      let P := liftGate a b swapAvg
      dotProduct (P *ᵥ v) (P *ᵥ v) ≤ dotProduct v v ∧
      (dotProduct (P *ᵥ v) (P *ᵥ v) = dotProduct v v → P *ᵥ v = v) := by
    intro a b hab v P
    have hPsym : Pᵀ = P := G.liftGate_swapAvg_transpose a b
    have hPsq : P * P = P := G.liftGate_swapAvg_mul_self hab
    have horth : dotProduct (v - P *ᵥ v) (v - P *ᵥ v) =
        dotProduct v v - dotProduct (P *ᵥ v) (P *ᵥ v) := by
      have h1 : dotProduct v (P *ᵥ v) = dotProduct (P *ᵥ v) (P *ᵥ v) := by
        calc dotProduct v (P *ᵥ v)
            = dotProduct v ((P * P) *ᵥ v) := by rw [hPsq]
          _ = dotProduct v (P *ᵥ (P *ᵥ v)) := by rw [← Matrix.mulVec_mulVec]
          _ = dotProduct (Pᵀ *ᵥ v) (P *ᵥ v) := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = dotProduct (P *ᵥ v) (P *ᵥ v) := by rw [hPsym]
      have h2 : dotProduct (P *ᵥ v) v = dotProduct v (P *ᵥ v) := dotProduct_comm _ _
      simp only [dotProduct_sub, sub_dotProduct, h1, h2]
      ring
    have hnn : 0 ≤ dotProduct (v - P *ᵥ v) (v - P *ᵥ v) :=
      Finset.sum_nonneg fun σ _ ↦ mul_self_nonneg _
    refine ⟨by linarith, fun heq ↦ ?_⟩
    have hzero : dotProduct (v - P *ᵥ v) (v - P *ᵥ v) = 0 := by linarith
    have hcomp : ∀ σ, (v σ - (P *ᵥ v) σ) * (v σ - (P *ᵥ v) σ) = 0 := fun σ ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun ρ _ ↦ mul_self_nonneg _)).mp hzero σ (Finset.mem_univ σ)
    ext σ
    have := mul_self_eq_zero.mp (hcomp σ)
    linarith
  -- Step 2: By induction on a list of projections, `‖Q v‖² ≤ ‖v‖²` and equality fixes every factor.
  have hlist_norm : ∀ (l : List (G.Strand × G.Strand)), (∀ p ∈ l, p.1 ≠ p.2) →
      ∀ v : (G.Strand → Bool) → ℝ,
      let Q := (l.map fun p ↦ liftGate p.1 p.2 swapAvg).prod
      dotProduct (Q *ᵥ v) (Q *ᵥ v) ≤ dotProduct v v ∧
      (dotProduct (Q *ᵥ v) (Q *ᵥ v) = dotProduct v v →
        ∀ p ∈ l, liftGate p.1 p.2 swapAvg *ᵥ v = v) := by
    intro l hl
    induction l with
    | nil => intro v; simp
    | cons p rest ih =>
      intro v
      have hp_ne : p.1 ≠ p.2 := hl p List.mem_cons_self
      have hrest_ne : ∀ q ∈ rest, q.1 ≠ q.2 := fun q hq ↦ hl q (List.mem_cons_of_mem p hq)
      set Qr := (rest.map fun q ↦ liftGate q.1 q.2 swapAvg).prod
      set Pp := liftGate p.1 p.2 swapAvg
      have hmul : ((p :: rest).map fun q ↦ liftGate q.1 q.2 swapAvg).prod *ᵥ v = Pp *ᵥ (Qr *ᵥ v) := by
        simp only [List.map_cons, List.prod_cons, Pp, Qr, ← Matrix.mulVec_mulVec]
      dsimp only
      rw [hmul]
      obtain ⟨h1, h1eq⟩ := hproj_norm hp_ne (Qr *ᵥ v)
      obtain ⟨h2, h2eq⟩ := ih hrest_ne v
      refine ⟨h1.trans h2, fun heq q hq ↦ ?_⟩
      have hQr_eq : dotProduct (Qr *ᵥ v) (Qr *ᵥ v) = dotProduct v v := by linarith
      have hrest_fix := h2eq hQr_eq
      have hQr_v : Qr *ᵥ v = v := by
        have haux : ∀ (m : List (G.Strand × G.Strand)),
            (∀ r ∈ m, liftGate r.1 r.2 swapAvg *ᵥ v = v) →
            (m.map fun r ↦ liftGate r.1 r.2 swapAvg).prod *ᵥ v = v := by
          intro m hm
          induction m with
          | nil => simp
          | cons r m' ihm =>
            simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
            rw [ihm fun s hs ↦ hm s (List.mem_cons_of_mem r hs), hm r List.mem_cons_self]
        exact haux rest hrest_fix
      rcases List.mem_cons.mp hq with rfl | hq'
      · have hPp_eq := h1eq (by linarith)
        rwa [hQr_v] at hPp_eq
      · exact hrest_fix q hq'
  -- Step 3: Characterize eigenvectors of `symStep` with eigenvalue `1` as `range(symProj)`.
  have htrans : G.swapPassᵀ = (G.withinVertexPairs.reverse.map fun p ↦ liftGate p.1 p.2 swapAvg).prod := by
    unfold swapPass
    have hrev : ∀ l : List (G.Strand × G.Strand),
        ((l.map fun p ↦ liftGate p.1 p.2 swapAvg).prod)ᵀ =
        (l.reverse.map fun p ↦ liftGate p.1 p.2 swapAvg).prod := by
      intro l
      induction l with
      | nil => simp
      | cons p rest ih =>
        simp only [List.map_cons, List.prod_cons, Matrix.transpose_mul, List.reverse_cons,
          List.map_append, List.prod_append, List.map_nil, List.prod_nil, Matrix.mul_one, ih]
        congr 1; exact G.liftGate_swapAvg_transpose p.1 p.2
    exact hrev G.withinVertexPairs
  have hrev_ne : ∀ p ∈ G.withinVertexPairs.reverse, p.1 ≠ p.2 := fun p hp ↦ by
    have h := (Finset.mem_filter.mp (Finset.mem_toList.mp (List.mem_reverse.mp hp))).2
    intro heq; rw [heq] at h; exact lt_irrefl _ h.2
  have hsym_iff_fix : ∀ v : (G.Strand → Bool) → ℝ,
      G.symProj *ᵥ v = v ↔ ∀ p ∈ G.withinVertexPairs, liftGate p.1 p.2 swapAvg *ᵥ v = v := by
    intro v
    have hswap_fix : ∀ (u : V) (i j : Fin (G.nStrands u)), i ≠ j →
        (liftGate ⟨u, i⟩ ⟨u, j⟩ swapAvg *ᵥ v = v ↔
          ∀ σ : G.Strand → Bool,
            v (Function.update (Function.update σ ⟨u, i⟩ (σ ⟨u, j⟩)) ⟨u, j⟩ (σ ⟨u, i⟩)) = v σ) := by
      intro u i j hij
      have hne : (⟨u, i⟩ : G.Strand) ≠ ⟨u, j⟩ := fun h ↦ hij (eq_of_heq (Sigma.mk.inj h).2)
      have hmv : ∀ σ, (liftGate ⟨u, i⟩ ⟨u, j⟩ swapAvg *ᵥ v) σ =
          (v σ + v (Function.update (Function.update σ ⟨u, i⟩ (σ ⟨u, j⟩)) ⟨u, j⟩ (σ ⟨u, i⟩))) / 2 := by
        intro σ
        rw [Matrix.mulVec, dotProduct]
        let σ' := Function.update (Function.update σ ⟨u, i⟩ (σ ⟨u, j⟩)) ⟨u, j⟩ (σ ⟨u, i⟩)
        have hrow : ∀ ρ, liftGate ⟨u, i⟩ ⟨u, j⟩ swapAvg σ ρ =
            ((if ρ = σ then (1 : ℝ) else 0) + (if ρ = σ' then 1 else 0)) / 2 := by
          intro ρ; unfold liftGate swapAvg
          by_cases hρσ : ρ = σ
          · subst ρ
            have hcond : (σ ⟨u, i⟩ = σ ⟨u, j⟩ ∧ σ ⟨u, j⟩ = σ ⟨u, i⟩) ↔ σ = σ' := by
              constructor
              · intro h; ext k
                by_cases hk1 : k = ⟨u, i⟩
                · subst hk1; simp [σ', hne, h.1]
                · by_cases hk2 : k = ⟨u, j⟩
                  · subst hk2; simp [σ', h.2]
                  · simp [σ', hk1, hk2]
              · intro h; have h1 := congrFun h ⟨u, j⟩; simp [σ'] at h1; exact ⟨h1.symm, h1⟩
            simp [hcond]
          · by_cases hρσ' : ρ = σ'
            · subst ρ
              have hrest : ∀ k, k ≠ ⟨u, i⟩ → k ≠ ⟨u, j⟩ → σ k = σ' k := fun k h1 h2 ↦ by
                simp [σ', h1, h2]
              have hne' : (![σ ⟨u, i⟩, σ ⟨u, j⟩] : Fin 2 → Bool) ≠ ![σ' ⟨u, i⟩, σ' ⟨u, j⟩] := by
                intro heq; apply hρσ; ext k
                by_cases hk1 : k = ⟨u, i⟩
                · subst hk1; exact (congrFun heq 0).symm
                · by_cases hk2 : k = ⟨u, j⟩
                  · subst hk2; exact (congrFun heq 1).symm
                  · exact (hrest k hk1 hk2).symm
              rw [ite_cond_eq_true _ _ (eq_true hrest)]
              simp only [hne', ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, hρσ,
                zero_add]
              simp [σ', hne]
            · simp only [hρσ, hρσ', ↓reduceIte, add_zero, zero_div]
              by_cases hrest : ∀ k, k ≠ ⟨u, i⟩ → k ≠ ⟨u, j⟩ → σ k = ρ k
              · have h1 : (![σ ⟨u, i⟩, σ ⟨u, j⟩] : Fin 2 → Bool) ≠ ![ρ ⟨u, i⟩, ρ ⟨u, j⟩] := by
                  intro heq; apply hρσ; ext k
                  by_cases hk1 : k = ⟨u, i⟩
                  · subst hk1; exact (congrFun heq 0).symm
                  · by_cases hk2 : k = ⟨u, j⟩
                    · subst hk2; exact (congrFun heq 1).symm
                    · exact (hrest k hk1 hk2).symm
                have h2 : ¬ (σ ⟨u, i⟩ = ρ ⟨u, j⟩ ∧ σ ⟨u, j⟩ = ρ ⟨u, i⟩) := by
                  rintro ⟨ha, hb⟩; apply hρσ'; ext k
                  by_cases hk1 : k = ⟨u, i⟩
                  · subst hk1; simp [σ', hne, hb]
                  · by_cases hk2 : k = ⟨u, j⟩
                    · subst hk2; simp [σ', ha]
                    · simp [σ', hk1, hk2, (hrest k hk1 hk2).symm]
                rw [ite_cond_eq_true _ _ (eq_true hrest)]
                simp [h1, h2]
              · rw [ite_cond_eq_false _ _ (eq_false hrest)]
        simp_rw [hrow]
        have hsplit : ∀ ρ, ((if ρ = σ then (1 : ℝ) else 0) + (if ρ = σ' then 1 else 0)) / 2 * v ρ =
            (if ρ = σ then v ρ / 2 else 0) + (if ρ = σ' then v ρ / 2 else 0) := by
          intro ρ; split_ifs <;> ring
        simp_rw [hsplit]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      constructor
      · intro h σ; have := congrFun h σ; rw [hmv] at this; linarith
      · intro h; ext σ; rw [hmv, h σ]; ring
    constructor
    · intro hP p hp
      have hmem := (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
      rcases p with ⟨⟨u, i⟩, ⟨u', j⟩⟩
      obtain ⟨hu, hlt⟩ := hmem
      dsimp only at hu hlt
      subst u'
      rw [hswap_fix u i j (Fin.ne_of_lt hlt)]
      intro σ
      let σ' := Function.update (Function.update σ ⟨u, i⟩ (σ ⟨u, j⟩)) ⟨u, j⟩ (σ ⟨u, i⟩)
      have hdicke : G.dickeOf σ' = G.dickeOf σ := by
        apply Subtype.ext; ext w
        simp only [dickeOf, vertexWt]
        by_cases hwu : w = u
        · subst w
          refine Finset.card_bij (fun k _ ↦ Equiv.swap i j k) ?_ ?_ ?_
          · intro k hk
            have hk' := (Finset.mem_filter.mp hk).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_cases hki : k = i
            · subst hki; simp [σ', Equiv.swap_apply_left, (Fin.ne_of_lt hlt)] at hk' ⊢; exact hk'
            · by_cases hkj : k = j
              · subst hkj; simp [σ', Equiv.swap_apply_right] at hk' ⊢; exact hk'
              · have h1 : (⟨u, k⟩ : G.Strand) ≠ ⟨u, i⟩ := fun h ↦ hki (eq_of_heq (Sigma.mk.inj h).2)
                have h2 : (⟨u, k⟩ : G.Strand) ≠ ⟨u, j⟩ := fun h ↦ hkj (eq_of_heq (Sigma.mk.inj h).2)
                simp [σ', h1, h2, Equiv.swap_apply_of_ne_of_ne hki hkj] at hk' ⊢; exact hk'
          · intro _ _ _ _ h; exact (Equiv.swap i j).injective h
          · intro k hk
            have hk' := (Finset.mem_filter.mp hk).2
            refine ⟨Equiv.swap i j k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              Equiv.swap_apply_self i j k⟩
            by_cases hki : k = i
            · subst k; simp [σ', Equiv.swap_apply_left, hk']
            · by_cases hkj : k = j
              · subst k
                have hij_s : (⟨u, i⟩ : G.Strand) ≠ ⟨u, j⟩ := fun h ↦
                  (Fin.ne_of_lt hlt) (eq_of_heq (Sigma.mk.inj h).2)
                simp [σ', Equiv.swap_apply_right, hij_s, hk']
              · have hsw : Equiv.swap i j k = k := Equiv.swap_apply_of_ne_of_ne hki hkj
                have h1 : (⟨u, k⟩ : G.Strand) ≠ ⟨u, i⟩ := fun h ↦
                  hki (eq_of_heq (Sigma.mk.inj h).2)
                have h2 : (⟨u, k⟩ : G.Strand) ≠ ⟨u, j⟩ := fun h ↦
                  hkj (eq_of_heq (Sigma.mk.inj h).2)
                rw [hsw]; simp [σ', h1, h2, hk']
        · congr 1; ext k
          have h1 : (⟨w, k⟩ : G.Strand) ≠ ⟨u, i⟩ := fun h ↦ hwu (congrArg Sigma.fst h)
          have h2 : (⟨w, k⟩ : G.Strand) ≠ ⟨u, j⟩ := fun h ↦ hwu (congrArg Sigma.fst h)
          simp [σ', h1, h2]
      have h1 := congrFun hP σ'
      have h2 := congrFun hP σ
      rw [← h1, ← h2]
      simp only [Matrix.mulVec, dotProduct, symProj_apply, hdicke]
    · intro hfix
      -- If `v` is fixed by every transposition `(i, j)` at every vertex `u`, then `v σ = v τ`
      -- whenever `dickeOf σ = dickeOf τ` (by Johnson graph connectivity at each vertex!),
      -- hence `symProj *ᵥ v = v`!
      have hv_const : ∀ σ τ : G.Strand → Bool, G.dickeOf σ = G.dickeOf τ → v σ = v τ := by
        intro σ τ hdicke
        -- Fix vertices one by one via induction on `{w : V | ∃ i, σ ⟨w, i⟩ ≠ τ ⟨w, i⟩}`
        have hsingle : ∀ (u : V) (x y : G.Strand → Bool),
            (∀ w, w ≠ u → ∀ k, x ⟨w, k⟩ = y ⟨w, k⟩) →
            G.vertexWt x u = G.vertexWt y u → v x = v y := by
          intro u x y hoth hwt
          let Sx : {S : Finset (Fin (G.nStrands u)) // S.card = G.vertexWt x u} :=
            ⟨Finset.univ.filter fun k ↦ x ⟨u, k⟩ = true, rfl⟩
          let Sy : {S : Finset (Fin (G.nStrands u)) // S.card = G.vertexWt x u} :=
            ⟨Finset.univ.filter fun k ↦ y ⟨u, k⟩ = true, hwt.symm⟩
          let f : {S : Finset (Fin (G.nStrands u)) // S.card = G.vertexWt x u} → ℝ :=
            fun S ↦ v (fun p ↦ if h : p.1 = u then decide (h ▸ p.2 ∈ S.1) else x p)
          have hf_adj : ∀ (I : Finset (Fin (G.nStrands u))) (i j : Fin (G.nStrands u))
              (hi : i ∉ I) (hj : j ∉ I) (hI : I.card + 1 = G.vertexWt x u),
              f ⟨insert i I, by rw [Finset.card_insert_of_notMem hi, hI]⟩ =
              f ⟨insert j I, by rw [Finset.card_insert_of_notMem hj, hI]⟩ := by
            intro I i j hi hj hI
            by_cases hij : i = j
            · subst hij; rfl
            let ρ : G.Strand → Bool := fun p ↦
              if h : p.1 = u then decide (h ▸ p.2 ∈ insert i I) else x p
            let ρ' : G.Strand → Bool := fun p ↦
              if h : p.1 = u then decide (h ▸ p.2 ∈ insert j I) else x p
            have hswap_eq : ρ' = Function.update (Function.update ρ ⟨u, i⟩ (ρ ⟨u, j⟩)) ⟨u, j⟩ (ρ ⟨u, i⟩) := by
              ext ⟨w, k⟩
              by_cases hwu : w = u
              · subst w
                have hρi : ρ ⟨u, i⟩ = true := by simp [ρ]
                have hρj : ρ ⟨u, j⟩ = false := by simp [ρ, Ne.symm hij, hj]
                by_cases hkj : k = j
                · subst k; simp [ρ', hρi]
                · by_cases hki : k = i
                  · subst k
                    have hne : (⟨u, i⟩ : G.Strand) ≠ ⟨u, j⟩ := fun h ↦ hij (eq_of_heq (Sigma.mk.inj h).2)
                    simp [ρ', hne, hρj, hij, hi]
                  · have h1 : (⟨u, k⟩ : G.Strand) ≠ ⟨u, i⟩ := fun h ↦ hki (eq_of_heq (Sigma.mk.inj h).2)
                    have h2 : (⟨u, k⟩ : G.Strand) ≠ ⟨u, j⟩ := fun h ↦ hkj (eq_of_heq (Sigma.mk.inj h).2)
                    simp [ρ', ρ, h1, h2, hki, hkj]
              · have h1 : (⟨w, k⟩ : G.Strand) ≠ ⟨u, i⟩ := fun h ↦ hwu (congrArg Sigma.fst h)
                have h2 : (⟨w, k⟩ : G.Strand) ≠ ⟨u, j⟩ := fun h ↦ hwu (congrArg Sigma.fst h)
                simp [ρ', ρ, hwu, h1, h2]
            change v ρ = v ρ'
            rw [hswap_eq]
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
            · have hp : (⟨u, i⟩, ⟨u, j⟩) ∈ G.withinVertexPairs :=
                Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hlt⟩)
              exact ((hswap_fix u i j hij).mp (hfix _ hp) ρ).symm
            · have hp : (⟨u, j⟩, ⟨u, i⟩) ∈ G.withinVertexPairs :=
                Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hgt⟩)
              have hcomm : Function.update (Function.update ρ ⟨u, i⟩ (ρ ⟨u, j⟩)) ⟨u, j⟩ (ρ ⟨u, i⟩) =
                  Function.update (Function.update ρ ⟨u, j⟩ (ρ ⟨u, i⟩)) ⟨u, i⟩ (ρ ⟨u, j⟩) := by
                have hne : (⟨u, i⟩ : G.Strand) ≠ ⟨u, j⟩ := fun h ↦ hij (eq_of_heq (Sigma.mk.inj h).2)
                ext k
                by_cases h1 : k = ⟨u, i⟩
                · subst h1; simp [hne]
                · by_cases h2 : k = ⟨u, j⟩
                  · subst h2; simp [hne.symm]
                  · simp [h1, h2]
              rw [hcomm]
              exact ((hswap_fix u j i (Ne.symm hij)).mp (hfix _ hp) ρ).symm
          have hfx : f Sx = v x := by
            change v _ = v x
            congr 1; ext ⟨w, k⟩
            by_cases hwu : w = u
            · subst w; simp [Sx]
            · simp [hwu]
          have hfy : f Sy = v y := by
            change v _ = v y
            congr 1; ext ⟨w, k⟩
            by_cases hwu : w = u
            · subst w; simp [Sy]
            · simp [hwu, hoth w hwu k]
          rw [← hfx, ← hfy]
          exact johnson_const_of_adj f hf_adj Sx Sy
        -- Induct over `S : Finset V` of vertices where `σ` and `τ` may differ
        suffices hgen : ∀ (S : Finset V) (x y : G.Strand → Bool),
            (∀ w ∉ S, ∀ k, x ⟨w, k⟩ = y ⟨w, k⟩) → G.dickeOf x = G.dickeOf y → v x = v y from
          hgen Finset.univ σ τ (fun w hw ↦ absurd (Finset.mem_univ w) hw) hdicke
        intro S
        induction S using Finset.induction with
        | empty =>
          intro x y h _
          have heq : x = y := funext fun ⟨w, k⟩ ↦ h w (Finset.notMem_empty w) k
          rw [heq]
        | @insert u s hu ih =>
          intro x y hoth hd
          let z : G.Strand → Bool := fun p ↦ if h : p.1 = u then y ⟨u, h ▸ p.2⟩ else x p
          have hxz : v x = v z := hsingle u x z
            (fun w hwu k ↦ by simp [z, hwu])
            (by
              have h1 : G.vertexWt z u = G.vertexWt y u := by
                unfold vertexWt; congr 1; ext k; simp [z]
              rw [h1]
              exact congrFun (congrArg Subtype.val hd) u)
          have hzy : v z = v y := ih z y
            (fun w hws k ↦ by
              by_cases hwu : w = u
              · subst hwu; simp [z]
              · simp [z, hwu, hoth w (by simp [hwu, hws]) k])
            (by
              apply Subtype.ext; ext w
              simp only [dickeOf]
              by_cases hwu : w = u
              · subst hwu; unfold vertexWt; congr 1; ext k; simp [z]
              · have : G.vertexWt z w = G.vertexWt x w := by
                  unfold vertexWt; congr 1; ext k; simp [z, hwu]
                rw [this]; exact congrFun (congrArg Subtype.val hd) w)
          exact hxz.trans hzy
      ext σ
      rw [Matrix.mulVec, dotProduct]
      have hsum : (∑ τ : G.Strand → Bool, G.symProj σ τ * v τ) =
          ∑ τ ∈ Finset.univ.filter (fun τ ↦ G.dickeOf τ = G.dickeOf σ),
            (G.dickeCard (G.dickeOf σ) : ℝ)⁻¹ * v σ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [symProj_apply]
        by_cases h1 : G.dickeOf τ = G.dickeOf σ
        · simp [h1, hv_const σ τ h1.symm]
        · simp [h1, Ne.symm h1]
      rw [hsum, Finset.sum_const, nsmul_eq_mul]
      have hpos : (G.dickeCard (G.dickeOf σ) : ℝ) ≠ 0 := by exact_mod_cast (G.dickeCard_pos _).ne'
      change (G.dickeCard (G.dickeOf σ) : ℝ) * ((G.dickeCard (G.dickeOf σ) : ℝ)⁻¹ * v σ) = v σ
      field_simp [hpos]
  -- Step 4: Every eigenvalue `μ_k` of `symStep` satisfies `0 ≤ μ_k ≤ 1`, and `μ_k = 1 ↔ symProj v_k = v_k`
  have heig_bounds : ∀ k : G.Strand → Bool,
      let μ := hS.eigenvalues k
      let v : (G.Strand → Bool) → ℝ := (hS.eigenvectorBasis k : EuclideanSpace ℝ (G.Strand → Bool))
      0 ≤ μ ∧ μ ≤ 1 ∧ (μ = 1 ↔ G.symProj *ᵥ v = v) := by
    intro k μ v
    have hv_norm : dotProduct v v = 1 := by
      have h1 := congrArg (fun t : ℝ ↦ t ^ 2) (hS.eigenvectorBasis.orthonormal.1 k)
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [v, Real.norm_eq_abs, sq_abs, dotProduct, sq] using h1
    have hray : μ = dotProduct (G.swapPassᵀ *ᵥ v) (G.swapPassᵀ *ᵥ v) := by
      have hv_eig : G.symStep *ᵥ v = μ • v := hS.mulVec_eigenvectorBasis k
      have h1 : dotProduct v (G.symStep *ᵥ v) = μ := by
        rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
      rw [← h1, symStep, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    have hnn : 0 ≤ μ := by
      rw [hray]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    obtain ⟨hle, heq_iff⟩ := hlist_norm G.withinVertexPairs.reverse hrev_ne v
    rw [← htrans] at hle heq_iff
    have hle1 : μ ≤ 1 := by rw [hray]; linarith
    refine ⟨hnn, hle1, ?_⟩
    constructor
    · intro hμ1
      have hfix_rev := heq_iff (by linarith)
      exact (hsym_iff_fix v).mpr fun p hp ↦ hfix_rev p (List.mem_reverse.mpr hp)
    · intro hPv
      have hfix := (hsym_iff_fix v).mp hPv
      have hpass : G.swapPassᵀ *ᵥ v = v := by
        rw [htrans]
        have haux : ∀ (m : List (G.Strand × G.Strand)),
            (∀ r ∈ m, liftGate r.1 r.2 swapAvg *ᵥ v = v) →
            (m.map fun r ↦ liftGate r.1 r.2 swapAvg).prod *ᵥ v = v := by
          intro m hm
          induction m with
          | nil => simp
          | cons r m' ihm =>
            simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
            rw [ihm fun s hs ↦ hm s (List.mem_cons_of_mem r hs), hm r List.mem_cons_self]
        exact haux G.withinVertexPairs.reverse fun p hp ↦ hfix p (List.mem_reverse.mp hp)
      rw [hray, hpass, hv_norm]
  -- Step 5: `symProj σ τ = ∑ k, (if μ_k = 1 then v_k σ * v_k τ else 0)` and `(symStep ^ M) σ τ → symProj σ τ`
  have hsymProj_spec : ∀ σ τ : G.Strand → Bool,
      G.symProj σ τ = ∑ k : G.Strand → Bool,
        (if hS.eigenvalues k = 1 then (1 : ℝ) else 0) *
          (hS.eigenvectorBasis k : EuclideanSpace ℝ (G.Strand → Bool)) σ *
          (hS.eigenvectorBasis k : EuclideanSpace ℝ (G.Strand → Bool)) τ := by
    intro σ τ
    have hSt : G.symStepᵀ = G.symStep := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.eq
    have hP_zero : ∀ k, hS.eigenvalues k ≠ 1 →
        G.symProj *ᵥ (hS.eigenvectorBasis k).ofLp = 0 := by
      intro k hk
      set v : (G.Strand → Bool) → ℝ := (hS.eigenvectorBasis k).ofLp
      set w := G.symProj *ᵥ v
      have hPw : G.symProj *ᵥ w = w := by
        simp only [w, Matrix.mulVec_mulVec, G.symProj_mul_self]
      have hw_fix : G.symStep *ᵥ w = w := by
        have hfix := (hsym_iff_fix w).mp hPw
        have haux : ∀ (m : List (G.Strand × G.Strand)),
            (∀ r ∈ m, liftGate r.1 r.2 swapAvg *ᵥ w = w) →
            (m.map fun r ↦ liftGate r.1 r.2 swapAvg).prod *ᵥ w = w := by
          intro m hm
          induction m with
          | nil => simp
          | cons r m' ihm =>
            simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
            rw [ihm fun s hs ↦ hm s (List.mem_cons_of_mem r hs), hm r List.mem_cons_self]
        have h1 : G.swapPassᵀ *ᵥ w = w := by
          rw [htrans]; exact haux _ fun p hp ↦ hfix p (List.mem_reverse.mp hp)
        have h2 : G.swapPass *ᵥ w = w := haux _ hfix
        rw [symStep, ← Matrix.mulVec_mulVec, h1, h2]
      have horth : dotProduct w v = 0 := by
        have h1 : dotProduct (G.symStep *ᵥ w) v = dotProduct w (G.symStep *ᵥ v) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSt,
            dotProduct_comm]
        rw [hw_fix, hS.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul] at h1
        have h2 : (1 - hS.eigenvalues k) * dotProduct w v = 0 := by linarith
        exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hk.symm)
      have hnorm : dotProduct w w = 0 := by
        calc dotProduct w w
            = dotProduct (G.symProj *ᵥ v) (G.symProj *ᵥ v) := rfl
          _ = dotProduct (G.symProjᵀ *ᵥ (G.symProj *ᵥ v)) v := by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                dotProduct_comm]
          _ = dotProduct w v := by
              rw [G.symProj_transpose, Matrix.mulVec_mulVec, G.symProj_mul_self]
          _ = 0 := horth
      ext x
      have hcomp := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ mul_self_nonneg (w y))).mp hnorm x
        (Finset.mem_univ x)
      exact mul_self_eq_zero.mp hcomp
    let B := hS.eigenvectorBasis
    let U : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ :=
      (hS.eigenvectorUnitary : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ)
    have heτ : (Pi.single τ (1 : ℝ) : (G.Strand → Bool) → ℝ) =
        ∑ k, (B k).ofLp τ • (B k).ofLp := by
      have hUUT : U * Uᵀ = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_mul_star_self hS.eigenvectorUnitary
      ext x
      have h1 : (U * Uᵀ) x τ = (1 : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) x τ := by
        rw [hUUT]
      rw [Matrix.mul_apply] at h1
      simp only [Matrix.transpose_apply] at h1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hsing : (Pi.single τ (1 : ℝ) : (G.Strand → Bool) → ℝ) x =
          (1 : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) x τ := by
        by_cases h : x = τ <;> simp [h, Matrix.one_apply]
      rw [hsing, ← h1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hUx : U x k = (B k).ofLp x := rfl
      have hUτ : U τ k = (B k).ofLp τ := rfl
      rw [hUx, hUτ, mul_comm]
    have hcol : G.symProj σ τ = (G.symProj *ᵥ Pi.single τ (1 : ℝ)) σ := by
      simp [Matrix.mulVec_single]
    rw [hcol, heτ, Matrix.mulVec_sum]
    simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : hS.eigenvalues k = 1
    · have hPk := (heig_bounds k).2.2.mp hk
      simp only [hk, ↓reduceIte, one_mul, B, hPk]; ring
    · simp only [hk, ↓reduceIte, zero_mul, B, hP_zero k hk, Pi.zero_apply, mul_zero]
  intro σ τ
  simp_rw [pow_apply_spectral hS _ σ τ, hsymProj_spec σ τ]
  have hsum_tendsto : ∀ (s : Finset (G.Strand → Bool)) (f : (G.Strand → Bool) → ℕ → ℝ)
      (g : (G.Strand → Bool) → ℝ),
      (∀ k ∈ s, Tendsto (f k) atTop (𝓝 (g k))) →
      Tendsto (fun M ↦ ∑ k ∈ s, f k M) atTop (𝓝 (∑ k ∈ s, g k)) := by
    intro s f g hfg
    classical
    induction s using Finset.induction with
    | empty => simpa using tendsto_const_nhds
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hfg a (Finset.mem_insert_self _ _)).add
        (ih fun k hk ↦ hfg k (Finset.mem_insert_of_mem hk))
  refine hsum_tendsto Finset.univ
    (fun k M ↦ hS.eigenvalues k ^ M * (hS.eigenvectorBasis k).ofLp σ * (hS.eigenvectorBasis k).ofLp τ)
    (fun k ↦ (if hS.eigenvalues k = 1 then (1 : ℝ) else 0) * (hS.eigenvectorBasis k).ofLp σ *
      (hS.eigenvectorBasis k).ofLp τ) fun k _ ↦ ?_
  obtain ⟨hnn, hle1, _⟩ := heig_bounds k
  have hpow : Tendsto (fun M : ℕ ↦ hS.eigenvalues k ^ M) atTop
      (𝓝 (if hS.eigenvalues k = 1 then (1 : ℝ) else 0)) := by
    by_cases hk : hS.eigenvalues k = 1
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one hnn (lt_of_le_of_ne hle1 hk)
  exact (hpow.mul_const _).mul_const _

/-! ### 4. Trotter limit and closed minor inequality for `K_r = P_sym * exp(r H_pos) * P_sym` -/

/-- The real heat kernel `K_r = P_sym * exp(r • H_pos) * P_sym` on the strand space. -/
noncomputable def strandKernel (r : ℕ) : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ :=
  letI : NormedRing (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) := Matrix.linftyOpNormedAlgebra
  G.symProj * NormedSpace.exp ((r : ℝ) • G.strandHPos) * G.symProj

/-- Complexification of `NormedSpace.exp` commutes with `Complex.ofRealHom.mapMatrix`. -/
lemma exp_map_ofReal {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (A : Matrix α α ℝ) :
    letI : NormedRing (Matrix α α ℝ) := Matrix.linftyOpNormedRing
    letI : NormedAlgebra ℝ (Matrix α α ℝ) := Matrix.linftyOpNormedAlgebra
    letI : NormedRing (Matrix α α ℂ) := Matrix.linftyOpNormedRing
    letI : NormedAlgebra ℂ (Matrix α α ℂ) := Matrix.linftyOpNormedAlgebra
    (NormedSpace.exp A).map Complex.ofReal = NormedSpace.exp (A.map Complex.ofReal) := by
  let _ : NormedRing (Matrix α α ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix α α ℝ) := Matrix.linftyOpNormedAlgebra
  let _ : NormedRing (Matrix α α ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix α α ℂ) := Matrix.linftyOpNormedAlgebra
  let φ : Matrix α α ℝ →ₗ[ℝ] Matrix α α ℂ :=
    { toFun := fun M ↦ M.map Complex.ofReal
      map_add' := fun M N ↦ by ext i j; simp
      map_smul' := fun r M ↦ by ext i j; simp }
  have hcont : Continuous φ := LinearMap.continuous_of_finiteDimensional φ
  have hsumR := congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) A
  have hsR := NormedSpace.expSeries_summable' (𝕂 := ℝ) A
  have hhasR : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • A ^ n) (NormedSpace.exp A) := by
    rw [hsumR]; exact hsR.hasSum
  have hsumC := congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ)) (A.map Complex.ofReal)
  have hsC := NormedSpace.expSeries_summable' (𝕂 := ℂ) (A.map Complex.ofReal)
  have hhasC : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (A.map Complex.ofReal) ^ n)
      (NormedSpace.exp (A.map Complex.ofReal)) := by
    rw [hsumC]; exact hsC.hasSum
  have hmap : HasSum (fun n : ℕ ↦ φ ((n.factorial : ℝ)⁻¹ • A ^ n)) (φ (NormedSpace.exp A)) :=
    hhasR.map φ hcont
  have hpow : ∀ n : ℕ, (A ^ n).map Complex.ofReal = (A.map Complex.ofReal) ^ n := fun n ↦
    map_pow Complex.ofRealHom.mapMatrix A n
  have hterm : (fun n : ℕ ↦ φ ((n.factorial : ℝ)⁻¹ • A ^ n)) =
      (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (A.map Complex.ofReal) ^ n) := by
    funext n
    ext i j
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      ← hpow n, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [hterm] at hmap
  exact hmap.unique hhasC

/-- **Closed minor inequality for `strandKernel r`** (`r ≥ 1`), obtained by passing `M → ∞` from
the finite Trotter + `symStep` approximants using `Stability.minor_bound_of_hstable`. -/
theorem strandKernel_minor_sqrt_bound (r : ℕ) (hr : 1 ≤ r)
    (I : Finset G.Strand) {i j : G.Strand} (hi : i ∉ I) (hj : j ∉ I) (hij : i ≠ j) :
    let σI : G.Strand → Bool := fun k ↦ decide (k ∈ I)
    let σA : G.Strand → Bool := fun k ↦ decide (k ∈ insert i I)
    let σA' : G.Strand → Bool := fun k ↦ decide (k ∈ insert j I)
    let σB : G.Strand → Bool := fun k ↦ decide (k ∈ insert i (insert j I))
    Real.sqrt (G.strandKernel r σA σA * G.strandKernel r σA' σA') ≤
      Real.sqrt (G.strandKernel r σB σB * G.strandKernel r σI σI) +
        (G.strandKernel r σA σA' + G.strandKernel r σA' σA) / 2 := by
  intro σI σA σA' σB
  let edges := G.orientedPairs.toList
  let hListR : List (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) :=
    edges.map fun p ↦ (G.J p.1.1 p.2.1 / 2) • liftGate p.1 p.2 psiProj
  let hListC : List (Matrix (G.Strand → Bool) (G.Strand → Bool) ℂ) :=
    hListR.map fun A ↦ A.map Complex.ofReal
  have hsumR : hListR.sum = G.strandHPos := by
    simp only [hListR, edges, strandHPos]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  -- Finite-`M` approximant `D_M = symStep ^ M * (∏ (1 + (r / M) h_e)) ^ M * symStep ^ M`
  let trotterR : ℕ → Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ :=
    fun M ↦ ((hListR.map fun h ↦ (1 : Matrix _ _ ℝ) + ((r : ℝ) / M) • h).prod) ^ M
  let Dapprox : ℕ → Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ :=
    fun M ↦ G.symStep ^ M * trotterR M * G.symStep ^ M
  -- 1. Every `Dapprox M` (`M ≥ 1`) is `HStable`, `PreservesWt`, `EntryNonneg`, `DiagPos`!
  have hD_props : ∀ M : ℕ, 1 ≤ M →
      PreservesWt (Dapprox M) ∧ EntryNonneg (Dapprox M) ∧ DiagPos (Dapprox M) ∧
        HStable (matSymbol (Dapprox M)) := by
    intro M hM
    have hpow_props : ∀ {A : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ} (n : ℕ),
        PreservesWt A → EntryNonneg A → DiagPos A → HStable (matSymbol A) →
        PreservesWt (A ^ n) ∧ EntryNonneg (A ^ n) ∧ DiagPos (A ^ n) ∧ HStable (matSymbol (A ^ n)) := by
      intro A n hw hn hd hs
      induction n with
      | zero =>
        refine ⟨fun σ τ h ↦ ?_, fun σ τ ↦ ?_, fun σ ↦ ?_, hstable_one⟩
        · by_cases hst : σ = τ; rw [hst]; simp [Matrix.one_apply_ne hst] at h
        · by_cases hst : σ = τ <;> simp [hst]
        · simp
      | succ n ih =>
        rw [pow_succ']
        exact ⟨preservesWt_mul hw ih.1, entryNonneg_mul hn ih.2.1,
          diagPos_mul hn ih.2.1 hd ih.2.2.1,
          hstable_mul hw ih.1 hn ih.2.1 hd ih.2.2.1 hs ih.2.2.2⟩
    obtain ⟨hsw, hsn, hsd, hss, _⟩ := G.symStep_props
    obtain ⟨hswM, hsnM, hsdM, hssM⟩ := hpow_props M hsw hsn hsd hss
    -- Show the Trotter step is a product of `liftGate _ _ (edgeGate c)` with `c ≥ 0`
    have hstep_props : ∀ l : List (G.Strand × G.Strand), (∀ p ∈ l, p ∈ G.orientedPairs) →
        let S := (l.map fun p ↦ (1 : Matrix _ _ ℝ) +
          ((r : ℝ) / M) • ((G.J p.1.1 p.2.1 / 2) • liftGate p.1 p.2 psiProj)).prod
        PreservesWt S ∧ EntryNonneg S ∧ DiagPos S ∧ HStable (matSymbol S) := by
      intro l hl
      induction l with
      | nil =>
        refine ⟨fun σ τ h ↦ ?_, fun σ τ ↦ ?_, fun σ ↦ ?_, hstable_one⟩
        · by_cases hst : σ = τ; rw [hst]; simp [Matrix.one_apply_ne hst] at h
        · by_cases hst : σ = τ <;> simp [hst]
        · simp
      | cons p rest ih =>
        have hp : p ∈ G.orientedPairs := hl p List.mem_cons_self
        have hp_ne : p.1 ≠ p.2 := G.mem_orientedPairs_ne hp
        have hJ_pos : 0 < G.J p.1.1 p.2.1 := (Finset.mem_filter.mp hp).2.2.2
        set c : ℝ := (r : ℝ) / M * (G.J p.1.1 p.2.1 / 2)
        have hc : 0 ≤ c := by positivity
        have hgate_eq : (1 : Matrix _ _ ℝ) +
            ((r : ℝ) / M) • ((G.J p.1.1 p.2.1 / 2) • liftGate p.1 p.2 psiProj) =
            liftGate p.1 p.2 (edgeGate c) := by
          rw [smul_smul, G.liftGate_one_add_smul_psiProj c]
        obtain ⟨rw', rn', rd', rs'⟩ := ih fun q hq ↦ hl q (List.mem_cons_of_mem p hq)
        simp only [List.map_cons, List.prod_cons, hgate_eq]
        exact ⟨preservesWt_mul (liftGate_preservesWt hp_ne (edgeGate_preservesWt c)) rw',
          entryNonneg_mul (liftGate_entryNonneg _ _ (edgeGate_entryNonneg hc)) rn',
          diagPos_mul (liftGate_entryNonneg _ _ (edgeGate_entryNonneg hc)) rn'
            (liftGate_diagPos _ _ (edgeGate_diagPos hc)) rd',
          hstable_mul (liftGate_preservesWt hp_ne (edgeGate_preservesWt c)) rw'
            (liftGate_entryNonneg _ _ (edgeGate_entryNonneg hc)) rn'
            (liftGate_diagPos _ _ (edgeGate_diagPos hc)) rd'
            (hstable_liftGate hp_ne (hstable_edgeGate hc)) rs'⟩
    have htr_step : (hListR.map fun h ↦ (1 : Matrix _ _ ℝ) + ((r : ℝ) / M) • h).prod =
        (edges.map fun p ↦ (1 : Matrix _ _ ℝ) +
          ((r : ℝ) / M) • ((G.J p.1.1 p.2.1 / 2) • liftGate p.1 p.2 psiProj)).prod := by
      simp only [hListR, List.map_map]
      rfl
    obtain ⟨htw, htn, htd, hts⟩ := hstep_props edges fun p hp ↦ Finset.mem_toList.mp hp
    rw [← htr_step] at htw htn htd hts
    obtain ⟨htwM, htnM, htdM, htsM⟩ := hpow_props M htw htn htd hts
    have h1 := preservesWt_mul hswM htwM
    have h2 := entryNonneg_mul hsnM htnM
    have h3 := diagPos_mul hsnM htnM hsdM htdM
    have h4 := hstable_mul hswM htwM hsnM htnM hsdM htdM hssM htsM
    exact ⟨preservesWt_mul h1 hswM, entryNonneg_mul h2 hsnM, diagPos_mul h2 hsnM h3 hsdM,
      hstable_mul h1 hswM h2 hsnM h3 hsdM h4 hssM⟩
  -- 2. Convergence `trotterR M → exp (r • strandHPos)` entrywise via `ProductLimit.lean`!
  have htrotter_lim :
      letI : NormedRing (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) := Matrix.linftyOpNormedRing
      letI : NormedAlgebra ℝ (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) := Matrix.linftyOpNormedAlgebra
      ∀ σ τ, Tendsto (fun M ↦ trotterR M σ τ) atTop
        (𝓝 ((NormedSpace.exp ((r : ℝ) • G.strandHPos)) σ τ)) := by
    let _ : NormedRing (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℝ (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) :=
      Matrix.linftyOpNormedAlgebra
    let _ : NormedRing (Matrix (G.Strand → Bool) (G.Strand → Bool) ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℂ (Matrix (G.Strand → Bool) (G.Strand → Bool) ℂ) :=
      Matrix.linftyOpNormedAlgebra
    have hC := CertifiedGaps.tendsto_list_prod_one_add_smul_pow hListC (r : ℝ)
    -- Map via `.re` entrywise!
    have hsumC : ((r : ℝ) : ℂ) • hListC.sum = ((r : ℝ) • G.strandHPos).map Complex.ofReal := by
      have h1 : hListC.sum = hListR.sum.map Complex.ofReal := by
        change (hListR.map Complex.ofRealHom.mapMatrix).sum = Complex.ofRealHom.mapMatrix hListR.sum
        rw [map_list_sum]
      rw [h1, hsumR]
      ext x y; simp
    have htrC : ∀ M : ℕ,
        ((hListC.map fun h ↦ 1 + ((((r : ℝ) / M : ℝ)) : ℂ) • h).prod) ^ M =
        (trotterR M).map Complex.ofReal := by
      intro M
      have hmap : hListC.map (fun h ↦ 1 + ((((r : ℝ) / M : ℝ)) : ℂ) • h) =
          hListR.map (fun h ↦ Complex.ofRealHom.mapMatrix (1 + ((r : ℝ) / M) • h)) := by
        simp only [hListC, List.map_map]
        refine List.map_congr_left fun h _ ↦ ?_
        ext x y; simp only [Function.comp_apply, Matrix.add_apply, Matrix.one_apply,
          Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply,
          Complex.ofRealHom_eq_coe]
        split_ifs <;> simp
      rw [hmap]
      have hprod : (hListR.map (fun h ↦ Complex.ofRealHom.mapMatrix (1 + ((r : ℝ) / M) • h))).prod =
          Complex.ofRealHom.mapMatrix (hListR.map (fun h ↦ 1 + ((r : ℝ) / M) • h)).prod := by
        have hcomp : (fun h : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ ↦
              Complex.ofRealHom.mapMatrix (1 + ((r : ℝ) / M) • h)) =
            Complex.ofRealHom.mapMatrix ∘ (fun h ↦ 1 + ((r : ℝ) / M) • h) := rfl
        rw [hcomp, ← List.map_map, map_list_prod]
      rw [hprod, ← map_pow]
      rfl
    rw [hsumC, ← exp_map_ofReal] at hC
    have h_entry_tr : ∀ σ τ, Tendsto (fun M ↦ trotterR M σ τ) atTop
        (𝓝 ((NormedSpace.exp ((r : ℝ) • G.strandHPos)) σ τ)) := by
      intro σ τ
      let evC : Matrix (G.Strand → Bool) (G.Strand → Bool) ℂ →ₗ[ℝ] ℝ :=
        { toFun := fun M ↦ (M σ τ).re
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      have hlim := ((LinearMap.continuous_of_finiteDimensional evC).tendsto _).comp hC
      refine hlim.congr fun M ↦ ?_
      change (((((hListC.map fun h ↦ 1 + ((((r : ℝ) / M : ℝ)) : ℂ) • h).prod) ^ M :
          Matrix (G.Strand → Bool) (G.Strand → Bool) ℂ) σ τ)).re = trotterR M σ τ
      rw [htrC M]; simp
    exact h_entry_tr
  -- 3. Hence `Dapprox M → strandKernel r` entrywise!
  have h_entry : ∀ x y, Tendsto (fun M ↦ Dapprox M x y) atTop (𝓝 (G.strandKernel r x y)) := by
    have hsum_tendsto : ∀ (s : Finset (G.Strand → Bool)) (f : (G.Strand → Bool) → ℕ → ℝ)
        (g : (G.Strand → Bool) → ℝ),
        (∀ k ∈ s, Tendsto (f k) atTop (𝓝 (g k))) →
        Tendsto (fun M ↦ ∑ k ∈ s, f k M) atTop (𝓝 (∑ k ∈ s, g k)) := by
      intro s f g hfg
      classical
      induction s using Finset.induction with
      | empty => simpa using tendsto_const_nhds
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hfg a (Finset.mem_insert_self _ _)).add
          (ih fun k hk ↦ hfg k (Finset.mem_insert_of_mem hk))
    have hmul_tendsto : ∀ {f g : ℕ → Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ}
        {A B : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ},
        (∀ σ τ, Tendsto (fun M ↦ f M σ τ) atTop (𝓝 (A σ τ))) →
        (∀ σ τ, Tendsto (fun M ↦ g M σ τ) atTop (𝓝 (B σ τ))) →
        ∀ σ τ, Tendsto (fun M ↦ (f M * g M) σ τ) atTop (𝓝 ((A * B) σ τ)) := by
      intro f g A B hf hg σ τ
      simp only [Matrix.mul_apply]
      exact hsum_tendsto Finset.univ (fun ρ M ↦ f M σ ρ * g M ρ τ) (fun ρ ↦ A σ ρ * B ρ τ)
        fun ρ _ ↦ (hf σ ρ).mul (hg ρ τ)
    exact hmul_tendsto (hmul_tendsto G.tendsto_symStep_pow htrotter_lim) G.tendsto_symStep_pow
  -- 4. Pass the closed minor inequality from `Dapprox M` to `strandKernel r`!
  have h_lhs : Tendsto (fun M ↦ Real.sqrt (Dapprox M σA σA * Dapprox M σA' σA')) atTop
      (𝓝 (Real.sqrt (G.strandKernel r σA σA * G.strandKernel r σA' σA'))) :=
    (Real.continuous_sqrt.tendsto _).comp ((h_entry σA σA).mul (h_entry σA' σA'))
  have h_rhs : Tendsto (fun M ↦ Real.sqrt (Dapprox M σB σB * Dapprox M σI σI) +
      (Dapprox M σA σA' + Dapprox M σA' σA) / 2) atTop
      (𝓝 (Real.sqrt (G.strandKernel r σB σB * G.strandKernel r σI σI) +
        (G.strandKernel r σA σA' + G.strandKernel r σA' σA) / 2)) :=
    ((Real.continuous_sqrt.tendsto _).comp ((h_entry σB σB).mul (h_entry σI σI))).add
      (((h_entry σA σA').add (h_entry σA' σA)).div_const 2)
  refine le_of_tendsto_of_tendsto h_lhs h_rhs ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  obtain ⟨hw, hn, _, hs⟩ := hD_props M hM
  exact minor_bound_of_hstable hw hn hs I hi hj hij

/-! ### 5. Sector blocks, strict positivity, and Theorem 1 (`ε_{k, 2} ≥ (ε_{k-1} + ε_{k+1}) / 2`) -/

/-- Strand configurations of fixed Hamming weight `k`. -/
abbrev StrandSector (k : ℕ) := {σ : G.Strand → Bool // wt σ = k}

/-- Dicke states of fixed total weight `k`. -/
abbrev DickeSector (k : ℕ) := {a : G.Dicke // G.dickeWt a = k}

/-- The strand-sector block of `strandKernel r`. -/
noncomputable def kernelBlock (r k : ℕ) : Matrix (G.StrandSector k) (G.StrandSector k) ℝ :=
  fun σ τ ↦ G.strandKernel r σ.1 τ.1

/-- The Dicke-sector block of `dickeHSigned`. -/
noncomputable def dickeSignedBlock (k : ℕ) : Matrix (G.DickeSector k) (G.DickeSector k) ℝ :=
  fun a b ↦ G.dickeHSigned a.1 b.1

/-- The Dicke-sector block of `dickeHPos`. -/
noncomputable def dickePosBlock (k : ℕ) : Matrix (G.DickeSector k) (G.DickeSector k) ℝ :=
  fun a b ↦ G.dickeHPos a.1 b.1

lemma strandHPos_isHermitian : G.strandHPos.IsHermitian := by
  unfold strandHPos
  refine isSelfAdjoint_sum _ fun p _ ↦ ?_
  change ((G.J p.1.1 p.2.1 / 2) • liftGate p.1 p.2 psiProj)ᴴ = _
  ext σ τ
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, smul_eq_mul,
    liftGate, psiProj]
  have hrest : (∀ k, k ≠ p.1 → k ≠ p.2 → τ k = σ k) ↔ (∀ k, k ≠ p.1 → k ≠ p.2 → σ k = τ k) :=
    ⟨fun h k h1 h2 ↦ (h k h1 h2).symm, fun h k h1 h2 ↦ (h k h1 h2).symm⟩
  by_cases h1 : ∀ k, k ≠ p.1 → k ≠ p.2 → σ k = τ k
  · rw [if_pos (hrest.mpr h1), if_pos h1]
    congr 1; congr 1; apply propext; exact and_comm
  · rw [if_neg (mt hrest.mp h1), if_neg h1]

lemma strandHPos_transpose : G.strandHPosᵀ = G.strandHPos := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using G.strandHPos_isHermitian.eq

lemma strandHPos_entryNonneg : EntryNonneg G.strandHPos := by
  intro σ τ
  unfold strandHPos
  rw [Matrix.sum_apply]
  refine Finset.sum_nonneg fun p hp ↦ ?_
  have hJ := (Finset.mem_filter.mp hp).2.2.2
  simp only [Matrix.smul_apply, smul_eq_mul, liftGate, psiProj]
  split_ifs <;> positivity

lemma strandHPos_preservesWt : PreservesWt G.strandHPos := by
  intro σ τ hne
  unfold strandHPos at hne
  rw [Matrix.sum_apply] at hne
  obtain ⟨p, hp, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hp_ne : p.1 ≠ p.2 := G.mem_orientedPairs_ne hp
  have hlift : liftGate p.1 p.2 psiProj σ τ ≠ 0 := by
    intro h; apply hterm; simp [h]
  have hpsi_wt : PreservesWt psiProj := by
    intro x y h
    unfold psiProj at h
    have hc : x 0 ≠ x 1 ∧ y 0 ≠ y 1 := by by_contra h'; simp [h'] at h
    have h1 : ∀ f : Fin 2 → Bool, f 0 ≠ f 1 → wt f = 1 := fun f hf ↦ by
      unfold wt
      have huniv2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [huniv2, Finset.filter_insert, Finset.filter_singleton]
      cases h0 : f 0 <;> cases h1 : f 1 <;> simp_all
    rw [h1 x hc.1, h1 y hc.2]
  exact liftGate_preservesWt hp_ne hpsi_wt σ τ hlift

/-- The underlying strand graph `(u, i) ~ (v, j) ↔ 0 < J u v` is connected! -/
lemma strand_graph_connected :
    ∀ a b : G.Strand, ∃ p : List G.Strand,
      p ≠ [] ∧ p.head? = some a ∧ p.getLast? = some b ∧
      List.IsChain (fun x y ↦ 0 < G.J x.1 y.1) p := by
  intro ⟨u, i⟩ ⟨v, j⟩
  obtain ⟨pv, hpv_ne, hpv_head, hpv_last, hpv_ch⟩ := G.connected u v
  rcases pv with _ | ⟨u₀, rest⟩
  · exact absurd rfl hpv_ne
  simp only [List.head?_cons, Option.some.injEq] at hpv_head
  subst u₀
  cases rest with
  | nil =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hpv_last
    subst v
    by_cases hij : i = j
    · subst hij; exact ⟨[⟨u, i⟩], List.cons_ne_nil _ _, rfl, rfl, List.IsChain.singleton _⟩
    · -- `u = v` with `i ≠ j`: bounce through a neighbor `w` of `u` (exists since `G.has_edge`)!
      obtain ⟨w₀, w₁, hJ01⟩ := G.has_edge
      have hne01 : w₀ ≠ w₁ := fun h ↦ by
        have := G.J_bipartite w₀ w₁ hJ01; rw [h] at this; exact this rfl
      have hex_nbr : ∃ w : V, 0 < G.J u w := by
        by_cases hu0 : u = w₀
        · exact ⟨w₁, hu0 ▸ hJ01⟩
        · obtain ⟨q, hq_ne, hq_head, hq_last, hq_ch⟩ := G.connected u w₀
          rcases q with _ | ⟨q0, qrest⟩
          · exact absurd rfl hq_ne
          simp only [List.head?_cons, Option.some.injEq] at hq_head; subst q0
          rcases qrest with _ | ⟨w, _⟩
          · simp only [List.getLast?_singleton, Option.some.injEq] at hq_last
            exact absurd hq_last hu0
          · exact ⟨w, (List.isChain_cons_cons.mp hq_ch).1⟩
      obtain ⟨w, hJuw⟩ := hex_nbr
      let w0 : Fin (G.nStrands w) := ⟨0, G.nStrands_pos w⟩
      refine ⟨[⟨u, i⟩, ⟨w, w0⟩, ⟨u, j⟩], List.cons_ne_nil _ _, rfl, rfl, ?_⟩
      simp [List.isChain_cons_cons, hJuw, G.J_symm w u]
  | cons w rest' =>
    -- Build a strand path keeping endpoints `(u, i)` and `(v, j)` and index `0` at inner vertices
    have haux : ∀ (l : List V) (x : G.Strand) (y : G.Strand),
        List.IsChain (fun a b ↦ 0 < G.J a b) (x.1 :: l) →
        (x.1 :: l).getLast (List.cons_ne_nil _ _) = y.1 → l ≠ [] →
        ∃ q : List G.Strand, q ≠ [] ∧ q.head? = some x ∧ q.getLast? = some y ∧
          List.IsChain (fun a b ↦ 0 < G.J a.1 b.1) q := by
      intro l
      induction l with
      | nil => intro _ _ _ _ hne; exact absurd rfl hne
      | cons a l' ih =>
        intro x y hch hlast _
        cases l' with
        | nil =>
          simp only [List.getLast_cons_cons, List.getLast_singleton] at hlast
          have hJxa : 0 < G.J x.1 a := (List.isChain_pair (R := fun p q ↦ 0 < G.J p q)).mp hch
          refine ⟨[x, y], List.cons_ne_nil _ _, rfl, rfl, ?_⟩
          rw [List.isChain_pair, ← hlast]; exact hJxa
        | cons b l'' =>
          have hJxa : 0 < G.J x.1 a := (List.isChain_cons_cons.mp hch).1
          have hch' : List.IsChain (fun p q ↦ 0 < G.J p q) (a :: b :: l'') :=
            (List.isChain_cons_cons.mp hch).2
          have hlast' : (a :: b :: l'').getLast (List.cons_ne_nil _ _) = y.1 := by
            simpa using hlast
          let xa : G.Strand := ⟨a, ⟨0, G.nStrands_pos a⟩⟩
          obtain ⟨q, hq_ne, hq_head, hq_last, hq_ch⟩ := ih xa y hch' hlast' (List.cons_ne_nil _ _)
          rcases q with _ | ⟨z, q'⟩
          · exact absurd rfl hq_ne
          simp only [List.head?_cons, Option.some.injEq] at hq_head; subst z
          refine ⟨x :: xa :: q', List.cons_ne_nil _ _, rfl, by simpa using hq_last,
            List.isChain_cons_cons.mpr ⟨hJxa, hq_ch⟩⟩
    have hlast' : (u :: w :: rest').getLast (List.cons_ne_nil _ _) = v := by
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hpv_last
      exact Option.some.inj hpv_last
    exact haux (w :: rest') ⟨u, i⟩ ⟨v, j⟩ hpv_ch hlast' (List.cons_ne_nil _ _)

/-- **Strict positivity of `strandKernel r`** (`r ≥ 1`) on every fixed-weight sector! -/
theorem strandKernel_pos_of_wt_eq {r : ℕ} (hr : 1 ≤ r) {σ τ : G.Strand → Bool}
    (hwt : wt σ = wt τ) : 0 < G.strandKernel r σ τ := by
  let _ : NormedRing (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) :=
    Matrix.linftyOpNormedAlgebra
  -- First show `0 < (exp (r • strandHPos)) σ τ` using `swapReach_of_connected` + `exp_entry_pos_of_pow_pos`!
  have hexp_pos : 0 < (NormedSpace.exp ((r : ℝ) • G.strandHPos)) σ τ := by
    have hreach := swapReach_of_connected (adj := fun a b : G.Strand ↦ 0 < G.J a.1 b.1)
      (fun a b h ↦ by rwa [G.J_symm]) G.strand_graph_connected hwt
    clear hwt
    have hex_pow : ∃ n : ℕ, 0 < (G.strandHPos ^ n) σ τ := by
      induction hreach with
      | refl ρ => exact ⟨0, by simp⟩
      | @step x y z a b hab hxa hxb hy _ ih =>
        obtain ⟨n, hn⟩ := ih
        -- Show `0 < G.strandHPos x y`!
        have hstep_pos : 0 < G.strandHPos x y := by
          have hside_ne : G.side a.1 ≠ G.side b.1 := G.J_bipartite a.1 b.1 hab
          have hab_ne : a ≠ b := fun h ↦ by rw [h] at hside_ne; exact hside_ne rfl
          -- Either `(a, b) ∈ orientedPairs` or `(b, a) ∈ orientedPairs`
          have hmem : (a, b) ∈ G.orientedPairs ∨ (b, a) ∈ G.orientedPairs := by
            cases hsa : G.side a.1 <;> cases hsb : G.side b.1
            · rw [hsa, hsb] at hside_ne; exact absurd rfl hside_ne
            · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsa, hsb, hab⟩
            · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsb, hsa, by rwa [G.J_symm]⟩
            · rw [hsa, hsb] at hside_ne; exact absurd rfl hside_ne
          have hterm_pos : ∀ p ∈ G.orientedPairs,
              (p = (a, b) ∨ p = (b, a)) → 0 < (G.J p.1.1 p.2.1 / 2) * liftGate p.1 p.2 psiProj x y := by
            intro p hp hpeq
            have hJp : 0 < G.J p.1.1 p.2.1 := (Finset.mem_filter.mp hp).2.2.2
            have h1 : liftGate p.1 p.2 psiProj x y = 1 := by
              unfold liftGate psiProj
              rcases hpeq with rfl | rfl
              · have hrest : ∀ k, k ≠ a → k ≠ b → x k = y k := fun k h1 h2 ↦ by
                  rw [hy]; simp [h1, h2]
                have hy_a : y a = false := by rw [hy]; simp [hab_ne]
                have hy_b : y b = true := by rw [hy]; simp
                rw [ite_cond_eq_true _ _ (eq_true hrest)]
                simp [hxa, hxb, hy_a, hy_b]
              · have hrest : ∀ k, k ≠ b → k ≠ a → x k = y k := fun k h1 h2 ↦ by
                  rw [hy]; simp [h1, h2]
                have hy_a : y a = false := by rw [hy]; simp [hab_ne]
                have hy_b : y b = true := by rw [hy]; simp
                rw [ite_cond_eq_true _ _ (eq_true hrest)]
                simp [hxa, hxb, hy_a, hy_b]
            rw [h1, mul_one]; positivity
          unfold strandHPos
          rw [Matrix.sum_apply]
          have hnn : ∀ p ∈ G.orientedPairs,
              0 ≤ ((G.J p.1.1 p.2.1 / 2) • liftGate p.1 p.2 psiProj) x y := fun p hp ↦ by
            have hJp := (Finset.mem_filter.mp hp).2.2.2
            simp only [Matrix.smul_apply, smul_eq_mul, liftGate, psiProj]
            split_ifs <;> positivity
          rcases hmem with hp | hp
          · have hle := Finset.single_le_sum hnn hp
            have hpos := hterm_pos (a, b) hp (Or.inl rfl)
            simp only [Matrix.smul_apply, smul_eq_mul] at hle ⊢
            linarith
          · have hle := Finset.single_le_sum hnn hp
            have hpos := hterm_pos (b, a) hp (Or.inr rfl)
            simp only [Matrix.smul_apply, smul_eq_mul] at hle ⊢
            linarith
        refine ⟨n + 1, ?_⟩
        rw [pow_succ', Matrix.mul_apply]
        have hpow_nn : ∀ (m : ℕ) (u v : G.Strand → Bool), 0 ≤ (G.strandHPos ^ m) u v := by
          intro m
          induction m with
          | zero => intro u v; by_cases h : u = v <;> simp [h]
          | succ m ihm =>
            intro u v; rw [pow_succ', Matrix.mul_apply]
            exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (G.strandHPos_entryNonneg u w) (ihm w v)
        have hle := Finset.single_le_sum (f := fun w ↦ G.strandHPos x w * (G.strandHPos ^ n) w z)
          (fun w _ ↦ mul_nonneg (G.strandHPos_entryNonneg x w) (hpow_nn n w z)) (Finset.mem_univ y)
        have hprod : 0 < G.strandHPos x y * (G.strandHPos ^ n) y z := mul_pos hstep_pos hn
        linarith
    obtain ⟨n, hn⟩ := hex_pow
    exact exp_entry_pos_of_pow_pos G.strandHPos_entryNonneg (by positivity) hn
  -- Now `strandKernel r σ τ = ∑ ρ₁ ρ₂, symProj σ ρ₁ * exp(...) ρ₁ ρ₂ * symProj ρ₂ τ`
  -- ≥ symProj σ σ * exp(...) σ τ * symProj τ τ > 0!
  have hexp_nn : ∀ x y, 0 ≤ (NormedSpace.exp ((r : ℝ) • G.strandHPos)) x y := by
    intro x y
    have hsum := congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) ((r : ℝ) • G.strandHPos)
    have hsummable : Summable (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹ • ((r : ℝ) • G.strandHPos) ^ m)) :=
      NormedSpace.expSeries_summable' _
    have hcomp : HasSum
        (fun m : ℕ ↦ (((m.factorial : ℝ)⁻¹ • ((r : ℝ) • G.strandHPos) ^ m) : Matrix _ _ ℝ) x y)
        ((NormedSpace.exp ((r : ℝ) • G.strandHPos)) x y) := by
      have h1 : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • ((r : ℝ) • G.strandHPos) ^ n)
          (NormedSpace.exp ((r : ℝ) • G.strandHPos)) := by
        rw [hsum]; exact hsummable.hasSum
      let ev : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ →ₗ[ℝ] ℝ :=
        { toFun := fun M ↦ M x y, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      exact h1.map ev (LinearMap.continuous_of_finiteDimensional ev)
    rw [← hcomp.tsum_eq]
    refine tsum_nonneg fun m ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul, smul_pow]
    have hpow_nn : ∀ (m : ℕ) (u v : G.Strand → Bool), 0 ≤ (G.strandHPos ^ m) u v := by
      intro m
      induction m with
      | zero => intro u v; by_cases h : u = v <;> simp [h]
      | succ m ihm =>
        intro u v; rw [pow_succ', Matrix.mul_apply]
        exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (G.strandHPos_entryNonneg u w) (ihm w v)
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg r) m) (hpow_nn m x y))
  unfold strandKernel
  rw [Matrix.mul_apply]
  have h1 : ∀ ρ, 0 ≤ (G.symProj * NormedSpace.exp ((r : ℝ) • G.strandHPos)) σ ρ * G.symProj ρ τ := by
    intro ρ
    refine mul_nonneg ?_ (G.symProj_entryNonneg ρ τ)
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun ρ' _ ↦ mul_nonneg (G.symProj_entryNonneg σ ρ') (hexp_nn ρ' ρ)
  have hle1 := Finset.single_le_sum (fun ρ _ ↦ h1 ρ) (Finset.mem_univ τ)
  have h2 : ∀ ρ', 0 ≤ G.symProj σ ρ' * (NormedSpace.exp ((r : ℝ) • G.strandHPos)) ρ' τ :=
    fun ρ' ↦ mul_nonneg (G.symProj_entryNonneg σ ρ') (hexp_nn ρ' τ)
  have hle2 := Finset.single_le_sum (fun ρ' _ ↦ h2 ρ') (Finset.mem_univ σ)
  rw [Matrix.mul_apply] at hle1
  have hpos_term : 0 < G.symProj σ σ * (NormedSpace.exp ((r : ℝ) • G.strandHPos)) σ τ *
      G.symProj τ τ :=
    mul_pos (mul_pos (G.symProj_diagPos σ) hexp_pos) (G.symProj_diagPos τ)
  have hmul_le := mul_le_mul_of_nonneg_right hle2 (G.symProj_diagPos τ).le
  linarith

/-- `strandKernel r = (strandKernel 1) ^ r` for every `r ≥ 1`, and `strandKernel r` preserves
Hamming weight, is symmetric, and is positive semidefinite! -/
lemma strandKernel_pow (r : ℕ) (hr : 1 ≤ r) :
    G.strandKernel r = G.strandKernel 1 ^ r := by
  let _ : NormedRing (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) :=
    Matrix.linftyOpNormedAlgebra
  -- `symProj` commutes with `exp (t • strandHPos)`!
  have hcomm_exp : ∀ t : ℝ, G.symProj * NormedSpace.exp (t • G.strandHPos) =
      NormedSpace.exp (t • G.strandHPos) * G.symProj := by
    intro t
    have hcomm_pow : ∀ m : ℕ, G.symProj * (t • G.strandHPos) ^ m =
        (t • G.strandHPos) ^ m * G.symProj := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', ← Matrix.mul_assoc, Matrix.mul_smul, ← G.strandHPos_comm_symProj,
          ← Matrix.smul_mul, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, ← pow_succ']
    have h1 := congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) (t • G.strandHPos)
    have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • G.strandHPos)
    have hhas : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (t • G.strandHPos) ^ n)
        (NormedSpace.exp (t • G.strandHPos)) := by
      rw [h1]; exact hs.hasSum
    have hL : HasSum (fun m : ℕ ↦ G.symProj * ((m.factorial : ℝ)⁻¹ • (t • G.strandHPos) ^ m))
        (G.symProj * NormedSpace.exp (t • G.strandHPos)) :=
      hhas.map (LinearMap.mulLeft ℝ G.symProj) (continuous_const.mul continuous_id)
    have hR : HasSum (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹ • (t • G.strandHPos) ^ m) * G.symProj)
        (NormedSpace.exp (t • G.strandHPos) * G.symProj) :=
      hhas.map (LinearMap.mulRight ℝ G.symProj) (continuous_id.mul continuous_const)
    have heq : (fun m : ℕ ↦ G.symProj * ((m.factorial : ℝ)⁻¹ • (t • G.strandHPos) ^ m)) =
        (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹ • (t • G.strandHPos) ^ m) * G.symProj) := by
      funext m
      rw [Matrix.mul_smul, Matrix.smul_mul, hcomm_pow m]
    rw [heq] at hL
    exact hL.unique hR
  have hexp_pow : NormedSpace.exp ((r : ℝ) • G.strandHPos) =
      NormedSpace.exp ((1 : ℝ) • G.strandHPos) ^ r := by
    clear hr
    induction r with
    | zero => simp
    | succ n ih =>
      have hcomm : Commute ((n : ℝ) • G.strandHPos) ((1 : ℝ) • G.strandHPos) :=
        ((Commute.refl G.strandHPos).smul_left _).smul_right _
      have hadd : NormedSpace.exp (((n : ℝ) • G.strandHPos) + ((1 : ℝ) • G.strandHPos)) =
          NormedSpace.exp ((n : ℝ) • G.strandHPos) * NormedSpace.exp ((1 : ℝ) • G.strandHPos) :=
        NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
          ((NormedSpace.expSeries_radius_eq_top ℝ
            (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ)).symm ▸ edist_lt_top _ _)
          ((NormedSpace.expSeries_radius_eq_top ℝ
            (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ)).symm ▸ edist_lt_top _ _)
      rw [Nat.cast_succ, add_smul, hadd, ih, pow_succ]
  unfold strandKernel
  rw [hexp_pow]
  -- By induction on `r ≥ 1`, `(P * E * P)^r = P * E^r * P` when `P * E = E * P` and `P * P = P`!
  set E := NormedSpace.exp ((1 : ℝ) • G.strandHPos)
  have hPE : G.symProj * E = E * G.symProj := hcomm_exp 1
  have hind : ∀ n : ℕ, 1 ≤ n → G.symProj * E ^ n * G.symProj = (G.symProj * E * G.symProj) ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simp
      | succ m =>
        conv_rhs => rw [pow_succ', ← ih (by omega)]
        conv_lhs => rw [pow_succ']
        calc G.symProj * (E * E ^ (m + 1)) * G.symProj
            = (G.symProj * G.symProj) * E * E ^ (m + 1) * G.symProj := by
                rw [G.symProj_mul_self]; simp only [Matrix.mul_assoc]
          _ = G.symProj * (G.symProj * E) * E ^ (m + 1) * G.symProj := by
                simp only [Matrix.mul_assoc]
          _ = G.symProj * (E * G.symProj) * E ^ (m + 1) * G.symProj := by rw [hPE]
          _ = G.symProj * E * (G.symProj * G.symProj) * E ^ (m + 1) * G.symProj := by
                rw [G.symProj_mul_self]; simp only [Matrix.mul_assoc]
          _ = G.symProj * E * G.symProj * (G.symProj * E ^ (m + 1) * G.symProj) := by
                simp only [Matrix.mul_assoc]
  simpa only [Nat.cast_one] using hind r hr

lemma strandKernel_preservesWt (r : ℕ) : PreservesWt (G.strandKernel r) := by
  let _ : NormedRing (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) :=
    Matrix.linftyOpNormedAlgebra
  have hpow_wt : ∀ m : ℕ, PreservesWt (G.strandHPos ^ m) := by
    intro m
    induction m with
    | zero => intro σ τ h; by_cases hst : σ = τ; rw [hst]; simp [Matrix.one_apply_ne hst] at h
    | succ m ih => rw [pow_succ']; exact preservesWt_mul G.strandHPos_preservesWt ih
  have hexp_wt : PreservesWt (NormedSpace.exp ((r : ℝ) • G.strandHPos)) := by
    intro σ τ hne
    by_contra hwt
    apply hne
    have hsum := congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) ((r : ℝ) • G.strandHPos)
    have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) ((r : ℝ) • G.strandHPos)
    have hcomp : HasSum
        (fun m : ℕ ↦ (((m.factorial : ℝ)⁻¹ • ((r : ℝ) • G.strandHPos) ^ m) : Matrix _ _ ℝ) σ τ)
        ((NormedSpace.exp ((r : ℝ) • G.strandHPos)) σ τ) := by
      have h1 : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • ((r : ℝ) • G.strandHPos) ^ n)
          (NormedSpace.exp ((r : ℝ) • G.strandHPos)) := by
        rw [hsum]; exact hs.hasSum
      let ev : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ →ₗ[ℝ] ℝ :=
        { toFun := fun M ↦ M σ τ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      exact h1.map ev (LinearMap.continuous_of_finiteDimensional ev)
    rw [← hcomp.tsum_eq]
    have hzero_fn : ∀ m : ℕ,
        (((m.factorial : ℝ)⁻¹ • ((r : ℝ) • G.strandHPos) ^ m) : Matrix _ _ ℝ) σ τ = 0 := by
      intro m
      simp only [Matrix.smul_apply, smul_eq_mul, smul_pow]
      have h0 : (G.strandHPos ^ m) σ τ = 0 := by
        by_contra h; exact hwt (hpow_wt m σ τ h)
      simp [h0]
    simp_rw [hzero_fn]
    exact tsum_zero
  exact preservesWt_mul (preservesWt_mul G.symProj_preservesWt hexp_wt) G.symProj_preservesWt

lemma strandKernel_isHermitian (r : ℕ) : (G.strandKernel r).IsHermitian := by
  let _ : NormedRing (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) :=
    Matrix.linftyOpNormedAlgebra
  have hexp_sym : (NormedSpace.exp ((r : ℝ) • G.strandHPos))ᵀ =
      NormedSpace.exp ((r : ℝ) • G.strandHPos) := by
    have hsum := congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) ((r : ℝ) • G.strandHPos)
    have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) ((r : ℝ) • G.strandHPos)
    have hhas : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • ((r : ℝ) • G.strandHPos) ^ n)
        (NormedSpace.exp ((r : ℝ) • G.strandHPos)) := by
      rw [hsum]; exact hs.hasSum
    have hpow_sym : ∀ m : ℕ, ((r : ℝ) • G.strandHPos) ^ m = (((r : ℝ) • G.strandHPos) ^ m)ᵀ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Matrix.transpose_mul, ← ih, Matrix.transpose_smul,
          G.strandHPos_transpose, ← pow_succ', pow_succ]
    have hT : HasSum
        (fun m : ℕ ↦ (((m.factorial : ℝ)⁻¹ • ((r : ℝ) • G.strandHPos) ^ m) : Matrix _ _ ℝ)ᵀ)
        (NormedSpace.exp ((r : ℝ) • G.strandHPos))ᵀ := by
      let trL : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ →ₗ[ℝ]
          Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ :=
        (Matrix.transposeLinearEquiv _ _ _ _).toLinearMap
      exact hhas.map trL (LinearMap.continuous_of_finiteDimensional trL)
    have heq :
        (fun m : ℕ ↦ (((m.factorial : ℝ)⁻¹ • ((r : ℝ) • G.strandHPos) ^ m) : Matrix _ _ ℝ)ᵀ) =
        (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹ • ((r : ℝ) • G.strandHPos) ^ m)) := by
      funext m; rw [Matrix.transpose_smul, ← hpow_sym m]
    rw [heq] at hT
    exact hT.unique hhas
  change (G.strandKernel r)ᵀ = G.strandKernel r
  unfold strandKernel
  rw [Matrix.transpose_mul, Matrix.transpose_mul, G.symProj_transpose, hexp_sym,
    Matrix.mul_assoc]

lemma strandKernel_psd (r : ℕ) (v : (G.Strand → Bool) → ℝ) :
    0 ≤ dotProduct v (G.strandKernel r *ᵥ v) := by
  let _ : NormedRing (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) :=
    Matrix.linftyOpNormedAlgebra
  -- `exp (r H_pos) = exp ((r/2) H_pos) * exp ((r/2) H_pos)ᵀ`, so `K_r = Bᵀ * B`!
  set Ehalf := NormedSpace.exp (((r : ℝ) / 2) • G.strandHPos)
  have hEhalf_mul : Ehalf * Ehalf = NormedSpace.exp ((r : ℝ) • G.strandHPos) := by
    have hcomm : Commute (((r : ℝ) / 2) • G.strandHPos) (((r : ℝ) / 2) • G.strandHPos) :=
      Commute.refl _
    have hadd : NormedSpace.exp ((((r : ℝ) / 2) • G.strandHPos) + (((r : ℝ) / 2) • G.strandHPos)) =
        NormedSpace.exp (((r : ℝ) / 2) • G.strandHPos) *
          NormedSpace.exp (((r : ℝ) / 2) • G.strandHPos) :=
      NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
        ((NormedSpace.expSeries_radius_eq_top ℝ
          (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ)).symm ▸ edist_lt_top _ _)
        ((NormedSpace.expSeries_radius_eq_top ℝ
          (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ)).symm ▸ edist_lt_top _ _)
    change NormedSpace.exp (((r : ℝ) / 2) • G.strandHPos) *
        NormedSpace.exp (((r : ℝ) / 2) • G.strandHPos) = _
    rw [← hadd, ← add_smul]
    congr 2; ring
  have hEhalf_sym : Ehalfᵀ = Ehalf := by
    have hsum := congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) (((r : ℝ) / 2) • G.strandHPos)
    have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) (((r : ℝ) / 2) • G.strandHPos)
    have hhas : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (((r : ℝ) / 2) • G.strandHPos) ^ n)
        Ehalf := by
      change HasSum _ (NormedSpace.exp (((r : ℝ) / 2) • G.strandHPos))
      rw [hsum]; exact hs.hasSum
    have hpow_sym : ∀ m : ℕ, (((r : ℝ) / 2) • G.strandHPos) ^ m =
        ((((r : ℝ) / 2) • G.strandHPos) ^ m)ᵀ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Matrix.transpose_mul, ← ih, Matrix.transpose_smul, G.strandHPos_transpose,
          ← pow_succ', pow_succ]
    have hT : HasSum (fun m : ℕ ↦ (((m.factorial : ℝ)⁻¹ • (((r : ℝ) / 2) • G.strandHPos) ^ m) : Matrix _ _ ℝ)ᵀ)
        Ehalfᵀ := by
      let trL : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ →ₗ[ℝ]
          Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ :=
        (Matrix.transposeLinearEquiv _ _ _ _).toLinearMap
      exact hhas.map trL (LinearMap.continuous_of_finiteDimensional trL)
    have heq : (fun m : ℕ ↦ (((m.factorial : ℝ)⁻¹ • (((r : ℝ) / 2) • G.strandHPos) ^ m) : Matrix _ _ ℝ)ᵀ) =
        (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹ • (((r : ℝ) / 2) • G.strandHPos) ^ m)) := by
      funext m; rw [Matrix.transpose_smul, ← hpow_sym m]
    rw [heq] at hT
    exact hT.unique hhas
  set w := Ehalf *ᵥ (G.symProj *ᵥ v)
  have hEq : dotProduct v (G.strandKernel r *ᵥ v) = dotProduct w w := by
    unfold strandKernel
    rw [← hEhalf_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, G.symProj_transpose,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hEhalf_sym]
  rw [hEq]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

lemma kernelBlock_isHermitian (r k : ℕ) : (G.kernelBlock r k).IsHermitian := by
  ext σ τ
  exact (G.strandKernel_isHermitian r).apply σ.1 τ.1

lemma kernelBlock_pow (r k : ℕ) (hr : 1 ≤ r) :
    G.kernelBlock r k = G.kernelBlock 1 k ^ r := by
  let restrict : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ →
      Matrix (G.StrandSector k) (G.StrandSector k) ℝ := fun A σ τ ↦ A σ.1 τ.1
  have hmul : ∀ (A B : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ),
      PreservesWt A → PreservesWt B → restrict (A * B) = restrict A * restrict B := by
    intro A B hA _
    ext σ τ
    rw [Matrix.mul_apply]
    change (A * B) σ.1 τ.1 = ∑ ρ : G.StrandSector k, A σ.1 ρ.1 * B ρ.1 τ.1
    rw [Matrix.mul_apply]
    symm
    rw [← Finset.sum_subtype (Finset.univ.filter fun ρ : G.Strand → Bool ↦ wt ρ = k)
      (p := fun ρ ↦ wt ρ = k) (fun _ ↦ by simp) (f := fun ρ ↦ A σ.1 ρ * B ρ τ.1)]
    refine Finset.sum_subset (Finset.subset_univ _) fun ρ _ hρ ↦ ?_
    have hwt_ne : wt σ.1 ≠ wt ρ := by
      rw [σ.2]; intro h; exact hρ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
    have hA0 : A σ.1 ρ = 0 := by by_contra h; exact hwt_ne (hA σ.1 ρ h)
    simp [hA0]
  have hpow : ∀ n : ℕ, 1 ≤ n → restrict (G.strandKernel 1 ^ n) = G.kernelBlock 1 k ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero =>
        rw [pow_one, pow_one]; rfl
      | succ m =>
        have hwt_pow : ∀ l : ℕ, PreservesWt (G.strandKernel 1 ^ l) := by
          intro l
          induction l with
          | zero =>
            intro σ τ h
            by_cases hst : σ = τ
            · rw [hst]
            · exfalso; exact h (Matrix.one_apply_ne hst)
          | succ l ihl => rw [pow_succ']; exact preservesWt_mul (G.strandKernel_preservesWt 1) ihl
        rw [pow_succ' (G.strandKernel 1) (m + 1),
          hmul _ _ (G.strandKernel_preservesWt 1) (hwt_pow (m + 1)), ih (by omega),
          pow_succ' (G.kernelBlock 1 k) (m + 1)]
        rfl
  change restrict (G.strandKernel r) = G.kernelBlock 1 k ^ r
  rw [G.strandKernel_pow r hr]
  exact hpow r hr

lemma kernelBlock_eigenvalues_nonneg (k : ℕ) (j : G.StrandSector k) :
    0 ≤ (G.kernelBlock_isHermitian 1 k).eigenvalues j := by
  set hK := G.kernelBlock_isHermitian 1 k
  set v : G.StrandSector k → ℝ := (hK.eigenvectorBasis j).ofLp
  let vFull : (G.Strand → Bool) → ℝ := fun σ ↦ if h : wt σ = k then v ⟨σ, h⟩ else 0
  have hv_norm : dotProduct v v = 1 := by
    have h1 := congrArg (fun t : ℝ ↦ t ^ 2) (hK.eigenvectorBasis.orthonormal.1 j)
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [v, Real.norm_eq_abs, sq_abs, dotProduct, sq] using h1
  have hray : hK.eigenvalues j = dotProduct v (G.kernelBlock 1 k *ᵥ v) := by
    rw [hK.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
  have hfull : dotProduct v (G.kernelBlock 1 k *ᵥ v) = dotProduct vFull (G.strandKernel 1 *ᵥ vFull) := by
    simp only [dotProduct, Matrix.mulVec, kernelBlock]
    have hinner : ∀ σ : G.Strand → Bool, wt σ = k →
        (∑ τ : G.StrandSector k, G.strandKernel 1 σ τ.1 * v τ) =
          ∑ τ : G.Strand → Bool, G.strandKernel 1 σ τ * vFull τ := by
      intro σ _
      have h1 : (∑ τ : G.StrandSector k, G.strandKernel 1 σ τ.1 * v τ) =
          ∑ τ : G.StrandSector k, G.strandKernel 1 σ τ.1 * vFull τ.1 :=
        Finset.sum_congr rfl fun τ _ ↦ by simp only [vFull, τ.2, ↓reduceDIte]
      rw [h1, ← Finset.sum_subtype (Finset.univ.filter fun τ : G.Strand → Bool ↦ wt τ = k)
        (p := fun τ ↦ wt τ = k) (fun _ ↦ by simp) (f := fun τ ↦ G.strandKernel 1 σ τ * vFull τ)]
      refine Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ ↦ ?_
      have hne : wt τ ≠ k := fun h ↦ hτ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp only [vFull, hne, ↓reduceDIte, mul_zero]
    have houter : (∑ σ : G.StrandSector k, v σ * ∑ τ : G.StrandSector k, G.strandKernel 1 σ.1 τ.1 * v τ) =
        ∑ σ : G.StrandSector k, vFull σ.1 * ∑ τ : G.Strand → Bool, G.strandKernel 1 σ.1 τ * vFull τ :=
      Finset.sum_congr rfl fun σ _ ↦ by simp only [vFull, σ.2, ↓reduceDIte, hinner σ.1 σ.2]
    rw [houter, ← Finset.sum_subtype (Finset.univ.filter fun σ : G.Strand → Bool ↦ wt σ = k)
      (p := fun σ ↦ wt σ = k) (fun _ ↦ by simp)
      (f := fun σ ↦ vFull σ * ∑ τ : G.Strand → Bool, G.strandKernel 1 σ τ * vFull τ)]
    refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ ↦ ?_
    have hne : wt σ ≠ k := fun h ↦ hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp only [vFull, hne, ↓reduceDIte, zero_mul]
  rw [hray, hfull]
  exact G.strandKernel_psd 1 vFull

/-- **Core Theorem 1 (kernel-eigenvalue form):**
For every `1 ≤ k ≤ totalStrands - 1`, every non-top eigenvalue `μ` of `kernelBlock 1 k` satisfies
`μ ≤ √(μ_{k-1, max} * μ_{k+1, max})`. -/
theorem kernelBlock_second_le_sqrt_mul {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ G.totalStrands)
    (j : G.StrandSector k)
    (hj_ne : (G.kernelBlock_isHermitian 1 k).eigenvalues j <
      Finset.univ.sup' (by
        have : Nonempty (G.StrandSector k) := by
          obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset G.Strand))
            (by simpa [totalStrands] using (by omega : k ≤ G.totalStrands))
          exact ⟨⟨fun x ↦ decide (x ∈ S), by simpa [wt] using hS.2⟩⟩
        exact Finset.univ_nonempty) (G.kernelBlock_isHermitian 1 k).eigenvalues) :
    haveI hne_k : Nonempty (G.StrandSector k) := by
      have hk : k ≤ (Finset.univ : Finset G.Strand).card := by
        rw [Finset.card_univ]; exact le_trans (Nat.le_succ k) hk2
      obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq hk
      exact ⟨⟨fun x ↦ decide (x ∈ S), by simpa [wt] using hS.2⟩⟩
    haveI hne_km : Nonempty (G.StrandSector (k - 1)) := by
      have hk : k - 1 ≤ (Finset.univ : Finset G.Strand).card := by
        rw [Finset.card_univ]; unfold totalStrands at hk2; omega
      obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq hk
      exact ⟨⟨fun x ↦ decide (x ∈ S), by simpa [wt] using hS.2⟩⟩
    haveI hne_kp : Nonempty (G.StrandSector (k + 1)) := by
      have hk : k + 1 ≤ (Finset.univ : Finset G.Strand).card := by
        rw [Finset.card_univ]; exact hk2
      obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq hk
      exact ⟨⟨fun x ↦ decide (x ∈ S), by simpa [wt] using hS.2⟩⟩
    (G.kernelBlock_isHermitian 1 k).eigenvalues j ≤
      Real.sqrt (
        Finset.univ.sup' Finset.univ_nonempty (G.kernelBlock_isHermitian 1 (k - 1)).eigenvalues *
        Finset.univ.sup' Finset.univ_nonempty (G.kernelBlock_isHermitian 1 (k + 1)).eigenvalues) := by
  have hne_k : Nonempty (G.StrandSector k) := by
    have hk : k ≤ (Finset.univ : Finset G.Strand).card := by
      rw [Finset.card_univ]; exact le_trans (Nat.le_succ k) hk2
    obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq hk
    exact ⟨⟨fun x ↦ decide (x ∈ S), by simpa [wt] using hS.2⟩⟩
  have hne_km : Nonempty (G.StrandSector (k - 1)) := by
    have hk : k - 1 ≤ (Finset.univ : Finset G.Strand).card := by
      rw [Finset.card_univ]; unfold totalStrands at hk2; omega
    obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq hk
    exact ⟨⟨fun x ↦ decide (x ∈ S), by simpa [wt] using hS.2⟩⟩
  have hne_kp : Nonempty (G.StrandSector (k + 1)) := by
    have hk : k + 1 ≤ (Finset.univ : Finset G.Strand).card := by
      rw [Finset.card_univ]; exact hk2
    obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq hk
    exact ⟨⟨fun x ↦ decide (x ∈ S), by simpa [wt] using hS.2⟩⟩
  set hK := G.kernelBlock_isHermitian 1 k
  set hKm := G.kernelBlock_isHermitian 1 (k - 1)
  set hKp := G.kernelBlock_isHermitian 1 (k + 1)
  set μ₀ := Finset.univ.sup' Finset.univ_nonempty hK.eigenvalues
  set μm := Finset.univ.sup' Finset.univ_nonempty hKm.eigenvalues
  set μp := Finset.univ.sup' Finset.univ_nonempty hKp.eigenvalues
  have hK_pos : ∀ σ τ : G.StrandSector k, 0 < G.kernelBlock 1 k σ τ := fun σ τ ↦
    G.strandKernel_pos_of_wt_eq le_rfl (σ.2.trans τ.2.symm)
  have hKm_pos : ∀ σ τ : G.StrandSector (k - 1), 0 < G.kernelBlock 1 (k - 1) σ τ := fun σ τ ↦
    G.strandKernel_pos_of_wt_eq le_rfl (σ.2.trans τ.2.symm)
  have hKp_pos : ∀ σ τ : G.StrandSector (k + 1), 0 < G.kernelBlock 1 (k + 1) σ τ := fun σ τ ↦
    G.strandKernel_pos_of_wt_eq le_rfl (σ.2.trans τ.2.symm)
  obtain ⟨hμ₀_pos, hperron_sign⟩ := perron_top_eigenvector_strict_sign hK hK_pos
  have hμm_pos : 0 < μm := (perron_top_eigenvector_strict_sign hKm hKm_pos).1
  have hμp_pos : 0 < μp := (perron_top_eigenvector_strict_sign hKp hKp_pos).1
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hK.eigenvalues
  have hj₀_ne_j : j₀ ≠ j := fun h ↦ by rw [h] at hj₀; linarith
  -- Normalize sign of top eigenvector `v₀` so `∀ σ, 0 < v₀ σ`
  let v₀_raw : G.StrandSector k → ℝ := (hK.eigenvectorBasis j₀ : EuclideanSpace ℝ _)
  let v₁ : G.StrandSector k → ℝ := (hK.eigenvectorBasis j : EuclideanSpace ℝ _)
  have hv₀_ne : v₀_raw ≠ 0 := by
    intro h; have h1 := hK.eigenvectorBasis.orthonormal.1 j₀
    have h0 : (hK.eigenvectorBasis j₀ : EuclideanSpace ℝ _) = 0 := by ext x; exact congrFun h x
    rw [h0, norm_zero] at h1; norm_num at h1
  have hv₁_ne : v₁ ≠ 0 := by
    intro h; have h1 := hK.eigenvectorBasis.orthonormal.1 j
    have h0 : (hK.eigenvectorBasis j : EuclideanSpace ℝ _) = 0 := by ext x; exact congrFun h x
    rw [h0, norm_zero] at h1; norm_num at h1
  have hv₀_eig : G.kernelBlock 1 k *ᵥ v₀_raw = μ₀ • v₀_raw := by
    simpa [v₀_raw, ← hj₀] using hK.mulVec_eigenvectorBasis j₀
  -- Identify `StrandSector k` with `{S : Finset G.Strand // S.card = k}`
  let eSet : {S : Finset G.Strand // S.card = k} ≃ G.StrandSector k :=
    { toFun := fun S ↦ ⟨fun x ↦ decide (x ∈ S.1), by simpa [wt] using S.2⟩
      invFun := fun σ ↦ ⟨Finset.univ.filter fun x ↦ σ.1 x = true, σ.2⟩
      left_inv := fun S ↦ by apply Subtype.ext; ext x; simp
      right_inv := fun σ ↦ by apply Subtype.ext; ext x; simp }
  -- Pick sign `s ∈ {1, -1}` so `s • v₀_raw` is strictly positive everywhere
  have hex_pos_v0 : ∃ s : ℝ, s ^ 2 = 1 ∧ ∀ A, 0 < s * v₀_raw (eSet A) := by
    rcases hperron_sign v₀_raw hv₀_eig hv₀_ne with hp | hn
    · exact ⟨1, by norm_num, fun A ↦ by simpa using hp (eSet A)⟩
    · exact ⟨-1, by norm_num, fun A ↦ by linarith [hn (eSet A)]⟩
  obtain ⟨s, hs2, hs_pos⟩ := hex_pos_v0
  have horth : ∑ A : {S : Finset G.Strand // S.card = k}, (s * v₀_raw (eSet A)) * v₁ (eSet A) = 0 := by
    let U : Matrix (G.StrandSector k) (G.StrandSector k) ℝ :=
      (hK.eigenvectorUnitary : Matrix (G.StrandSector k) (G.StrandSector k) ℝ)
    have hUTU : (Uᵀ * U) j₀ j = (1 : Matrix (G.StrandSector k) (G.StrandSector k) ℝ) j₀ j := by
      have hU : Uᵀ * U = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_star_mul_self hK.eigenvectorUnitary
      rw [hU]
    rw [Matrix.one_apply_ne hj₀_ne_j, Matrix.mul_apply] at hUTU
    have h2 : ∑ σ : G.StrandSector k, v₀_raw σ * v₁ σ = 0 := by
      simpa [Matrix.transpose_apply, U, v₀_raw, v₁] using hUTU
    have h3 := Fintype.sum_equiv eSet (fun A ↦ v₀_raw (eSet A) * v₁ (eSet A))
      (fun σ ↦ v₀_raw σ * v₁ σ) (fun _ ↦ rfl)
    calc ∑ A, s * v₀_raw (eSet A) * v₁ (eSet A)
        = s * ∑ A, v₀_raw (eSet A) * v₁ (eSet A) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = s * 0 := by rw [h3, h2]
      _ = 0 := mul_zero s
  have hv₁_set_ne : (fun A ↦ v₁ (eSet A)) ≠ 0 := fun h ↦
    hv₁_ne (funext fun σ ↦ by have := congrFun h (eSet.symm σ); simpa using this)
  obtain ⟨I, i, j', hi, hj', hij, hIcard, hdet_ne⟩ :=
    exists_adjacent_det_ne_zero hs_pos hv₁_set_ne horth
  let σA : G.StrandSector k := eSet ⟨insert i I, by rw [Finset.card_insert_of_notMem hi, hIcard]⟩
  let σA' : G.StrandSector k := eSet ⟨insert j' I, by rw [Finset.card_insert_of_notMem hj', hIcard]⟩
  let σI : G.StrandSector (k - 1) := ⟨fun x ↦ decide (x ∈ I), by simp [wt]; omega⟩
  let σB : G.StrandSector (k + 1) := ⟨fun x ↦ decide (x ∈ insert i (insert j' I)), by
    simp only [wt, decide_eq_true_eq, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.card_insert_of_notMem (by simp [hij, hi]), Finset.card_insert_of_notMem hj']
    omega⟩
  set η : ℝ := (v₀_raw σA * v₁ σA' - v₀_raw σA' * v₁ σA) ^ 2
  have hη_pos : 0 < η := by
    have hdet' : v₀_raw σA * v₁ σA' - v₀_raw σA' * v₁ σA ≠ 0 := by
      intro h0; apply hdet_ne
      calc s * v₀_raw σA * v₁ σA' - s * v₀_raw σA' * v₁ σA
          = s * (v₀_raw σA * v₁ σA' - v₀_raw σA' * v₁ σA) := by ring
        _ = 0 := by rw [h0, mul_zero]
    exact sq_pos_of_ne_zero hdet'
  -- Apply `le_of_pow_le_const_mul_pow` comparing Cauchy–Binet lower bound with Stability upper bound!
  refine le_of_pow_le_const_mul_pow hη_pos hμ₀_pos (G.kernelBlock_eigenvalues_nonneg k j)
    (Real.sqrt_nonneg _) (C := 2) fun r hr ↦ ?_
  have hcb := cauchy_binet_minor_ge hK (G.kernelBlock_eigenvalues_nonneg k) hj₀_ne_j r σA σA'
  rw [← G.kernelBlock_pow r k hr, ← hj₀] at hcb
  have hsym_eq : G.strandKernel r σA'.1 σA.1 = G.strandKernel r σA.1 σA'.1 :=
    (G.strandKernel_isHermitian r).apply σA.1 σA'.1
  have hsqrt := G.strandKernel_minor_sqrt_bound r hr I hi hj' hij
  have hsqrt' : Real.sqrt (G.strandKernel r σA.1 σA.1 * G.strandKernel r σA'.1 σA'.1) ≤
      Real.sqrt (G.strandKernel r σB.1 σB.1 * G.strandKernel r σI.1 σI.1) +
        G.strandKernel r σA.1 σA'.1 := by
    change Real.sqrt (G.strandKernel r σA.1 σA.1 * G.strandKernel r σA'.1 σA'.1) ≤
      Real.sqrt (G.strandKernel r σB.1 σB.1 * G.strandKernel r σI.1 σI.1) +
        (G.strandKernel r σA.1 σA'.1 + G.strandKernel r σA'.1 σA.1) / 2 at hsqrt
    rw [hsym_eq,
      show (G.strandKernel r σA.1 σA'.1 + G.strandKernel r σA.1 σA'.1) / 2 =
        G.strandKernel r σA.1 σA'.1 by ring] at hsqrt
    exact hsqrt
  have hpsd_det : (G.strandKernel r σA.1 σA'.1) ^ 2 ≤
      G.strandKernel r σA.1 σA.1 * G.strandKernel r σA'.1 σA'.1 := by
    have hnn_cb : 0 ≤ G.kernelBlock r k σA σA * G.kernelBlock r k σA' σA' -
        (G.kernelBlock r k σA σA') ^ 2 := by
      have h1 : 0 ≤ (μ₀ * hK.eigenvalues j) ^ r * η :=
        mul_nonneg (pow_nonneg (mul_nonneg hμ₀_pos.le (G.kernelBlock_eigenvalues_nonneg k j)) r)
          hη_pos.le
      linarith
    simp only [kernelBlock] at hnn_cb
    linarith
  have hdet_le := minor_det_bound_of_sqrt_bound
    (G.strandKernel_pos_of_wt_eq hr rfl).le (G.strandKernel_pos_of_wt_eq hr rfl).le
    (G.strandKernel_pos_of_wt_eq hr rfl).le (G.strandKernel_pos_of_wt_eq hr rfl).le
    (G.strandKernel_pos_of_wt_eq hr (σA.2.trans σA'.2.symm)).le hsqrt' hpsd_det
  -- Bound each diagonal entry of `strandKernel r` by `μ_max ^ r`!
  have hdA : G.strandKernel r σA.1 σA.1 ≤ μ₀ ^ r := by
    have h := pow_diag_le_max_pow hK (G.kernelBlock_eigenvalues_nonneg k) r σA
    rwa [← G.kernelBlock_pow r k hr] at h
  have hdA' : G.strandKernel r σA'.1 σA'.1 ≤ μ₀ ^ r := by
    have h := pow_diag_le_max_pow hK (G.kernelBlock_eigenvalues_nonneg k) r σA'
    rwa [← G.kernelBlock_pow r k hr] at h
  have hdI : G.strandKernel r σI.1 σI.1 ≤ μm ^ r := by
    have h := pow_diag_le_max_pow hKm (G.kernelBlock_eigenvalues_nonneg (k - 1)) r σI
    rwa [← G.kernelBlock_pow r (k - 1) hr] at h
  have hdB : G.strandKernel r σB.1 σB.1 ≤ μp ^ r := by
    have h := pow_diag_le_max_pow hKp (G.kernelBlock_eigenvalues_nonneg (k + 1)) r σB
    rwa [← G.kernelBlock_pow r (k + 1) hr] at h
  have hprod_le :
      G.strandKernel r σB.1 σB.1 * G.strandKernel r σI.1 σI.1 *
        G.strandKernel r σA.1 σA.1 * G.strandKernel r σA'.1 σA'.1 ≤
      (μ₀ * Real.sqrt (μm * μp)) ^ (2 * r) := by
    have hnnB := (G.strandKernel_pos_of_wt_eq hr (σ := σB.1) (τ := σB.1) rfl).le
    have hnnI := (G.strandKernel_pos_of_wt_eq hr (σ := σI.1) (τ := σI.1) rfl).le
    have hnnA := (G.strandKernel_pos_of_wt_eq hr (σ := σA.1) (τ := σA.1) rfl).le
    have hnnA' := (G.strandKernel_pos_of_wt_eq hr (σ := σA'.1) (τ := σA'.1) rfl).le
    calc G.strandKernel r σB.1 σB.1 * G.strandKernel r σI.1 σI.1 *
          G.strandKernel r σA.1 σA.1 * G.strandKernel r σA'.1 σA'.1
        ≤ μp ^ r * μm ^ r * μ₀ ^ r * μ₀ ^ r := by gcongr
      _ = (μ₀ ^ 2 * (μm * μp)) ^ r := by ring
      _ = ((μ₀ * Real.sqrt (μm * μp)) ^ 2) ^ r := by
          conv_rhs => rw [mul_pow, Real.sq_sqrt (mul_nonneg hμm_pos.le hμp_pos.le)]
      _ = (μ₀ * Real.sqrt (μm * μp)) ^ (2 * r) := by rw [← pow_mul]
  have hsqrt_rhs :
      Real.sqrt (G.strandKernel r σB.1 σB.1 * G.strandKernel r σI.1 σI.1 *
        G.strandKernel r σA.1 σA.1 * G.strandKernel r σA'.1 σA'.1) ≤
      (μ₀ * Real.sqrt (μm * μp)) ^ r := by
    calc _ ≤ Real.sqrt ((μ₀ * Real.sqrt (μm * μp)) ^ (2 * r)) := Real.sqrt_le_sqrt hprod_le
      _ = Real.sqrt (((μ₀ * Real.sqrt (μm * μp)) ^ r) ^ 2) := by rw [← pow_mul, mul_comm r 2]
      _ = (μ₀ * Real.sqrt (μm * μp)) ^ r := Real.sqrt_sq (pow_nonneg (by positivity) r)
  have hcb' : η * (μ₀ * hK.eigenvalues j) ^ r ≤
      G.strandKernel r σA.1 σA.1 * G.strandKernel r σA'.1 σA'.1 -
        (G.strandKernel r σA.1 σA'.1) ^ 2 := by
    simp only [kernelBlock] at hcb
    linarith
  linarith

/-! ### 6. Linking `kernelBlock` eigenvalues to `dickeHPhys` eigenvalues and `FirstExcitedMult 3` -/

/-- The Dicke Hamiltonian `dickeHPhys` is real symmetric. -/
lemma dickeHPhys_isHermitian : G.dickeHPhys.IsHermitian := by
  have hH : G.strandHPhys.IsHermitian := by
    unfold strandHPhys
    refine isSelfAdjoint_sum _ fun p _ ↦ ?_
    change (G.J p.1.1 p.2.1 • liftGate p.1 p.2 heisPairPhys2)ᴴ = _
    ext σ τ
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, smul_eq_mul,
      liftGate, heisPairPhys2]
    have hrest : (∀ k, k ≠ p.1 → k ≠ p.2 → τ k = σ k) ↔ (∀ k, k ≠ p.1 → k ≠ p.2 → σ k = τ k) :=
      ⟨fun h k h1 h2 ↦ (h k h1 h2).symm, fun h k h1 h2 ↦ (h k h1 h2).symm⟩
    by_cases h1 : ∀ k, k ≠ p.1 → k ≠ p.2 → σ k = τ k
    · rw [if_pos (hrest.mpr h1), if_pos h1]
      congr 1
      by_cases h2 : (![σ p.1, σ p.2] : Fin 2 → Bool) = ![τ p.1, τ p.2]
      · have h2' : (![τ p.1, τ p.2] : Fin 2 → Bool) = ![σ p.1, σ p.2] := h2.symm
        rw [if_pos h2', if_pos h2]
        have h0 := congrFun h2 0
        have h1' := congrFun h2 1
        congr 1; apply propext; rw [h0, h1']
      · have h2' : (![τ p.1, τ p.2] : Fin 2 → Bool) ≠ ![σ p.1, σ p.2] := Ne.symm h2
        rw [if_neg h2', if_neg h2]
        congr 1; apply propext; exact and_comm
    · rw [if_neg (mt hrest.mp h1), if_neg h1]
  have hHt : G.strandHPhysᵀ = G.strandHPhys := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.eq
  change G.dickeHPhysᵀ = G.dickeHPhys
  unfold dickeHPhys
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hHt, Matrix.mul_assoc]

/-- `dickeHSigned` is real symmetric and orthogonally conjugate to `dickeHPhys`. -/
lemma dickeHSigned_isHermitian : G.dickeHSigned.IsHermitian := by
  change G.dickeHSignedᵀ = G.dickeHSigned
  unfold dickeHSigned strandHSigned
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_sub,
    Matrix.transpose_smul, Matrix.transpose_one, G.strandHPos_transpose, Matrix.mul_assoc]

/-- Marshall sign on Dicke labels (well-defined because it only depends on sublattice `true`
occupation). -/
def marshallDicke (a : G.Dicke) : ℝ :=
  (-1 : ℝ) ^ (∑ v ∈ Finset.univ.filter (fun v : V ↦ G.side v = true), a.1 v)

lemma marshallDicke_eq (σ : G.Strand → Bool) :
    G.marshallDicke (G.dickeOf σ) = G.marshallSign σ := by
  unfold marshallDicke marshallSign
  congr 1
  unfold dickeOf vertexWt
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun x _ ↦ x) ?_ ?_ ?_
  · intro x hx
    have h1 := (Finset.mem_filter.mp hx).2
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2⟩⟩
  · intro _ _ _ _ heq; exact heq
  · intro x hx
    have h1 := Finset.mem_sigma.mp hx
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp h1.1).2, (Finset.mem_filter.mp h1.2).2⟩, rfl⟩

lemma dickeIso_mul_marshallMat :
    G.dickeIso * G.marshallMat = Matrix.diagonal G.marshallDicke * G.dickeIso := by
  ext a σ
  simp only [marshallMat, Matrix.mul_diagonal, Matrix.diagonal_mul, dickeIso]
  split_ifs with h
  · rw [← h, G.marshallDicke_eq σ]; ring
  · simp

lemma marshallDicke_conj :
    Matrix.diagonal G.marshallDicke * G.dickeHPhys * Matrix.diagonal G.marshallDicke =
      G.dickeHSigned := by
  unfold dickeHPhys dickeHSigned
  have hL : Matrix.diagonal G.marshallDicke * (G.dickeIso * G.strandHPhys * G.dickeIsoᵀ) =
      G.dickeIso * G.marshallMat * G.strandHPhys * G.dickeIsoᵀ := by
    simp only [← Matrix.mul_assoc, ← G.dickeIso_mul_marshallMat]
  have hR : G.dickeIsoᵀ * Matrix.diagonal G.marshallDicke = G.marshallMat * G.dickeIsoᵀ := by
    have h := congrArg Matrix.transpose G.dickeIso_mul_marshallMat
    simpa [Matrix.transpose_mul, marshallMat, Matrix.diagonal_transpose] using h.symm
  rw [hL, Matrix.mul_assoc (G.dickeIso * G.marshallMat * G.strandHPhys), hR]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc G.dickeIso G.marshallMat, Matrix.mul_assoc G.dickeIso (G.marshallMat * _),
    G.marshall_conj_strandHPhys]

lemma dickeHPhys_eigenvalues_eq_signed :
    G.dickeHPhys_isHermitian.eigenvalues = G.dickeHSigned_isHermitian.eigenvalues := by
  rw [Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff]
  have hU : Matrix.diagonal G.marshallDicke * Matrix.diagonal G.marshallDicke = 1 := by
    ext a b
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs
    · unfold marshallDicke; rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num
    · rfl
  rw [← G.marshallDicke_conj, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hU,
    Matrix.mul_one]

/-- Every eigenvector `u` of `dickeHSigned` in sector `k` with eigenvalue `E` lifts via `Wᵀ u` to
an eigenvector of `kernelBlock 1 k` with eigenvalue `exp (energyShift - E)`! -/
lemma kernelBlock_mulVec_lift_of_dickeHSigned_eig {k : ℕ} {u : G.Dicke → ℝ} {E : ℝ}
    (hsec : ∀ a : G.Dicke, G.dickeWt a ≠ k → u a = 0)
    (heig : G.dickeHSigned *ᵥ u = E • u) :
    let v : G.StrandSector k → ℝ := fun σ ↦ (G.dickeIsoᵀ *ᵥ u) σ.1
    G.kernelBlock 1 k *ᵥ v = Real.exp (G.energyShift - E) • v := by
  intro v
  let _ : NormedRing (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) :=
    Matrix.linftyOpNormedAlgebra
  set w : (G.Strand → Bool) → ℝ := G.dickeIsoᵀ *ᵥ u
  -- Show `w` is supported on `wt σ = k`
  have hw_supp : ∀ σ : G.Strand → Bool, wt σ ≠ k → w σ = 0 := by
    intro σ hσ
    simp only [w, Matrix.mulVec, dotProduct, Matrix.transpose_apply, dickeIso]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    split_ifs with ha
    · have : G.dickeWt a ≠ k := by rw [← ha, ← wt_eq_dickeWt]; exact hσ
      rw [hsec a this, mul_zero]
    · simp
  -- Show `symProj *ᵥ w = w` and `strandHPos *ᵥ w = (energyShift - E) • w`!
  have hPw : G.symProj *ᵥ w = w := by
    simp only [w, symProj, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      ← Matrix.mul_assoc G.dickeIso, G.dickeIso_mul_transpose, Matrix.one_mul, Matrix.mul_one]
  have hHw : G.strandHPos *ᵥ w = (G.energyShift - E) • w := by
    have hD : G.dickeHPos *ᵥ u = (G.energyShift - E) • u := by
      have h1 : (G.energyShift • (1 : Matrix G.Dicke G.Dicke ℝ) - G.dickeHPos) *ᵥ u = E • u := by
        rwa [← G.dickeHSigned_eq]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
      ext a
      have ha := congrFun h1 a
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha ⊢
      linarith
    calc G.strandHPos *ᵥ w
        = G.strandHPos *ᵥ (G.symProj *ᵥ w) := by rw [hPw]
      _ = (G.strandHPos * G.symProj) *ᵥ w := by rw [Matrix.mulVec_mulVec]
      _ = (G.symProj * G.strandHPos) *ᵥ w := by rw [G.strandHPos_comm_symProj]
      _ = G.dickeIsoᵀ *ᵥ (G.dickeHPos *ᵥ u) := by
          simp only [symProj, dickeHPos, w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = G.dickeIsoᵀ *ᵥ ((G.energyShift - E) • u) := by rw [hD]
      _ = (G.energyShift - E) • w := Matrix.mulVec_smul _ _ _
  -- Hence `exp (1 • strandHPos) *ᵥ w = exp (energyShift - E) • w`!
  have hexp_w : NormedSpace.exp ((1 : ℝ) • G.strandHPos) *ᵥ w =
      Real.exp (G.energyShift - E) • w := by
    have hpow_w : ∀ m : ℕ, (G.strandHPos ^ m) *ᵥ w = (G.energyShift - E) ^ m • w := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hHw, smul_smul, ← pow_succ]
    have hsum := congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) ((1 : ℝ) • G.strandHPos)
    have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) ((1 : ℝ) • G.strandHPos)
    ext σ
    have hL : HasSum (fun m : ℕ ↦ ((((m.factorial : ℝ)⁻¹ • ((1 : ℝ) • G.strandHPos) ^ m) : Matrix _ _ ℝ) *ᵥ w) σ)
        ((NormedSpace.exp ((1 : ℝ) • G.strandHPos) *ᵥ w) σ) := by
      have h1 : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • ((1 : ℝ) • G.strandHPos) ^ n)
          (NormedSpace.exp ((1 : ℝ) • G.strandHPos)) := by
        rw [hsum]; exact hs.hasSum
      let L : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ →ₗ[ℝ] ℝ :=
        { toFun := fun M ↦ (M *ᵥ w) σ
          map_add' := fun A B ↦ by simp [Matrix.add_mulVec]
          map_smul' := fun c A ↦ by simp [Matrix.smul_mulVec] }
      exact h1.map L (LinearMap.continuous_of_finiteDimensional L)
    have hR : HasSum (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹ * (G.energyShift - E) ^ m) * w σ)
        (Real.exp (G.energyShift - E) * w σ) := by
      have h1 : HasSum (fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ • (G.energyShift - E) ^ m)
          (Real.exp (G.energyShift - E)) := by
        rw [Real.exp_eq_exp_ℝ, congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) _]
        exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) (G.energyShift - E)).hasSum
      simpa [smul_eq_mul, mul_assoc] using h1.mul_right (w σ)
    have heq : (fun m : ℕ ↦ ((((m.factorial : ℝ)⁻¹ • ((1 : ℝ) • G.strandHPos) ^ m) : Matrix _ _ ℝ) *ᵥ w) σ) =
        (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹ * (G.energyShift - E) ^ m) * w σ) := by
      ext m
      simp only [one_smul, Matrix.smul_mulVec, hpow_w m, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [heq] at hL
    simpa [Pi.smul_apply, smul_eq_mul] using hL.unique hR
  have hKw : G.strandKernel 1 *ᵥ w = Real.exp (G.energyShift - E) • w := by
    unfold strandKernel
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPw, Nat.cast_one, hexp_w,
      Matrix.mulVec_smul, hPw]
  ext σ
  have hσ := congrFun hKw σ.1
  simp only [Pi.smul_apply, smul_eq_mul] at hσ ⊢
  rw [← hσ]
  change (∑ τ : G.StrandSector k, G.strandKernel 1 σ.1 τ.1 * w τ.1) =
    ∑ τ : G.Strand → Bool, G.strandKernel 1 σ.1 τ * w τ
  rw [← Finset.sum_subtype (Finset.univ.filter fun τ : G.Strand → Bool ↦ wt τ = k)
    (p := fun τ ↦ wt τ = k) (fun _ ↦ by simp) (f := fun τ ↦ G.strandKernel 1 σ.1 τ * w τ)]
  refine Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ ↦ ?_
  have hne : wt τ ≠ k := fun h ↦ hτ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  rw [hw_supp τ hne, mul_zero]

/-- Conversely, every nonzero eigenvector of `strandKernel 1` with positive eigenvalue `μ > 0`
lies in `range(Wᵀ)`, so its projection `W *ᵥ v` is an eigenvector of `dickeHSigned` with
eigenvalue `energyShift - log μ`! -/
lemma dickeHSigned_mulVec_of_kernelBlock_eig {k : ℕ} {v : G.StrandSector k → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (heig : G.kernelBlock 1 k *ᵥ v = μ • v) :
    let vFull : (G.Strand → Bool) → ℝ := fun σ ↦ if h : wt σ = k then v ⟨σ, h⟩ else 0
    let u : G.Dicke → ℝ := G.dickeIso *ᵥ vFull
    (∀ a : G.Dicke, G.dickeWt a ≠ k → u a = 0) ∧
    G.dickeIsoᵀ *ᵥ u = vFull ∧
    G.dickeHSigned *ᵥ u = (G.energyShift - Real.log μ) • u := by
  intro vFull u
  let _ : NormedRing (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) :=
    Matrix.linftyOpNormedAlgebra
  have hKv : G.strandKernel 1 *ᵥ vFull = μ • vFull := by
    ext σ
    by_cases hσ : wt σ = k
    · have h1 := congrFun heig ⟨σ, hσ⟩
      simp only [vFull, hσ, ↓reduceDIte, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      rw [← h1]
      simp only [Matrix.mulVec, dotProduct, kernelBlock]
      symm
      have hsub : (∑ τ : G.StrandSector k, G.strandKernel 1 σ τ.1 * v τ) =
          ∑ τ : G.StrandSector k, G.strandKernel 1 σ τ.1 * vFull τ.1 :=
        Finset.sum_congr rfl fun τ _ ↦ by simp only [vFull, τ.2, ↓reduceDIte]
      rw [hsub, ← Finset.sum_subtype (Finset.univ.filter fun τ : G.Strand → Bool ↦ wt τ = k)
        (p := fun τ ↦ wt τ = k) (fun _ ↦ by simp) (f := fun τ ↦ G.strandKernel 1 σ τ * vFull τ)]
      refine Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ ↦ ?_
      have hne : wt τ ≠ k := fun h ↦ hτ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp only [vFull, hne, ↓reduceDIte, mul_zero]
    · simp only [vFull, hσ, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, mul_zero]
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun τ _ ↦ ?_
      by_cases hτ : wt τ = k
      · have h0 : G.strandKernel 1 σ τ = 0 := by
          by_contra h; exact hσ ((G.strandKernel_preservesWt 1 σ τ h).trans hτ)
        simp [h0]
      · simp [hτ]
  have hPv : G.symProj *ᵥ vFull = vFull := by
    have h1 : G.symProj *ᵥ (G.strandKernel 1 *ᵥ vFull) = G.strandKernel 1 *ᵥ vFull := by
      unfold strandKernel
      simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, G.symProj_mul_self]
    rw [hKv, Matrix.mulVec_smul] at h1
    exact smul_right_injective _ hμ.ne' h1
  have hWu : G.dickeIsoᵀ *ᵥ u = vFull := by
    simpa only [u, symProj, Matrix.mulVec_mulVec] using hPv
  have hu_sec : ∀ a : G.Dicke, G.dickeWt a ≠ k → u a = 0 := by
    intro a ha
    simp only [u, Matrix.mulVec, dotProduct, dickeIso]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    split_ifs with hσ
    · have hne : wt σ ≠ k := by rw [wt_eq_dickeWt, hσ]; exact ha
      simp [vFull, hne]
    · simp
  -- Show `G.dickeHSigned *ᵥ u = (G.energyShift - Real.log μ) • u` via spectral expansion of `dickeHSigned`!
  -- Because `exp (energyShift • 1 - dickeHSigned) *ᵥ u = μ • u` and `Real.exp` is injective!
  have hH_eig : G.dickeHSigned *ᵥ u = (G.energyShift - Real.log μ) • u := by
    set hD := G.dickeHSigned_isHermitian
    -- Show every eigenbasis component `c_m = ⟨b_m, u⟩` vanishes unless `E_m = energyShift - log μ`!
    have hcomp0 : ∀ m : G.Dicke, hD.eigenvalues m ≠ G.energyShift - Real.log μ →
        ∑ a : G.Dicke, (hD.eigenvectorBasis m : EuclideanSpace ℝ G.Dicke) a * u a = 0 := by
      intro m hm
      set bm : G.Dicke → ℝ := (hD.eigenvectorBasis m).ofLp
      -- `exp(energyShift - E_m) * ⟨bm, u⟩ = ⟨bm, W * K_1 * Wᵀ * u⟩ = μ * ⟨bm, u⟩`!
      have hbm_eig : G.dickeHSigned *ᵥ bm = hD.eigenvalues m • bm := hD.mulVec_eigenvectorBasis m
      have hK_bm : G.strandKernel 1 *ᵥ (G.dickeIsoᵀ *ᵥ bm) =
          Real.exp (G.energyShift - hD.eigenvalues m) • (G.dickeIsoᵀ *ᵥ bm) := by
        set w := G.dickeIsoᵀ *ᵥ bm
        have hPw : G.symProj *ᵥ w = w := by
          simp only [w, symProj, Matrix.mulVec_mulVec, Matrix.mul_assoc,
            ← Matrix.mul_assoc G.dickeIso, G.dickeIso_mul_transpose, Matrix.one_mul, Matrix.mul_one]
        have hDpos : G.dickeHPos *ᵥ bm = (G.energyShift - hD.eigenvalues m) • bm := by
          have h1 : (G.energyShift • (1 : Matrix G.Dicke G.Dicke ℝ) - G.dickeHPos) *ᵥ bm =
              hD.eigenvalues m • bm := by rwa [← G.dickeHSigned_eq]
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
          ext a; have ha := congrFun h1 a
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha ⊢; linarith
        have hHw : G.strandHPos *ᵥ w = (G.energyShift - hD.eigenvalues m) • w := by
          calc G.strandHPos *ᵥ w
              = G.strandHPos *ᵥ (G.symProj *ᵥ w) := by rw [hPw]
            _ = (G.strandHPos * G.symProj) *ᵥ w := by rw [Matrix.mulVec_mulVec]
            _ = (G.symProj * G.strandHPos) *ᵥ w := by rw [G.strandHPos_comm_symProj]
            _ = G.dickeIsoᵀ *ᵥ (G.dickeHPos *ᵥ bm) := by
                simp only [symProj, dickeHPos, w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = (G.energyShift - hD.eigenvalues m) • w := by rw [hDpos, Matrix.mulVec_smul]
        have hexp_w : NormedSpace.exp ((1 : ℝ) • G.strandHPos) *ᵥ w =
            Real.exp (G.energyShift - hD.eigenvalues m) • w := by
          have hpow_w : ∀ n : ℕ, (G.strandHPos ^ n) *ᵥ w = (G.energyShift - hD.eigenvalues m) ^ n • w := by
            intro n; induction n with
            | zero => simp
            | succ n ih =>
              rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hHw, smul_smul,
                ← pow_succ]
          have hsum := congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) ((1 : ℝ) • G.strandHPos)
          have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) ((1 : ℝ) • G.strandHPos)
          ext σ
          have hL : HasSum (fun n : ℕ ↦ ((((n.factorial : ℝ)⁻¹ • ((1 : ℝ) • G.strandHPos) ^ n) : Matrix _ _ ℝ) *ᵥ w) σ)
              ((NormedSpace.exp ((1 : ℝ) • G.strandHPos) *ᵥ w) σ) := by
            have h1 : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • ((1 : ℝ) • G.strandHPos) ^ n)
                (NormedSpace.exp ((1 : ℝ) • G.strandHPos)) := by
              rw [hsum]; exact hs.hasSum
            let L : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ →ₗ[ℝ] ℝ :=
              { toFun := fun M ↦ (M *ᵥ w) σ
                map_add' := fun A B ↦ by simp [Matrix.add_mulVec]
                map_smul' := fun c A ↦ by simp [Matrix.smul_mulVec] }
            exact h1.map L (LinearMap.continuous_of_finiteDimensional L)
          have hR : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * (G.energyShift - hD.eigenvalues m) ^ n) * w σ)
              (Real.exp (G.energyShift - hD.eigenvalues m) * w σ) := by
            have h1 : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (G.energyShift - hD.eigenvalues m) ^ n)
                (Real.exp (G.energyShift - hD.eigenvalues m)) := by
              rw [Real.exp_eq_exp_ℝ, congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) _]
              exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) (G.energyShift - hD.eigenvalues m)).hasSum
            simpa [smul_eq_mul, mul_assoc] using h1.mul_right (w σ)
          have heq : (fun n : ℕ ↦ ((((n.factorial : ℝ)⁻¹ • ((1 : ℝ) • G.strandHPos) ^ n) : Matrix _ _ ℝ) *ᵥ w) σ) =
              (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * (G.energyShift - hD.eigenvalues m) ^ n) * w σ) := by
            ext n; simp only [one_smul, Matrix.smul_mulVec, hpow_w n, Pi.smul_apply, smul_eq_mul, mul_assoc]
          rw [heq] at hL
          simpa [Pi.smul_apply, smul_eq_mul] using hL.unique hR
        unfold strandKernel
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPw, Nat.cast_one, hexp_w,
          Matrix.mulVec_smul, hPw]
      have hdot_eq : dotProduct (G.dickeIsoᵀ *ᵥ bm) (G.dickeIsoᵀ *ᵥ u) = dotProduct bm u := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
          Matrix.mulVec_mulVec, G.dickeIso_mul_transpose, Matrix.one_mulVec]
      have hKt : (G.strandKernel 1)ᵀ = G.strandKernel 1 := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (G.strandKernel_isHermitian 1).eq
      have hsym_dot : dotProduct (G.strandKernel 1 *ᵥ (G.dickeIsoᵀ *ᵥ bm)) (G.dickeIsoᵀ *ᵥ u) =
          dotProduct (G.dickeIsoᵀ *ᵥ bm) (G.strandKernel 1 *ᵥ (G.dickeIsoᵀ *ᵥ u)) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hKt,
          dotProduct_comm]
      rw [hK_bm, hWu, hKv, ← hWu, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hdot_eq] at hsym_dot
      have hne_exp : Real.exp (G.energyShift - hD.eigenvalues m) ≠ μ := by
        intro heq; apply hm
        have := congrArg Real.log heq
        rw [Real.log_exp] at this; linarith
      have h0 : (Real.exp (G.energyShift - hD.eigenvalues m) - μ) * dotProduct bm u = 0 := by
        linarith
      exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne_exp)
    -- Reconstruct `G.dickeHSigned *ᵥ u` and `(energyShift - log μ) • u` in `hD.eigenvectorBasis`!
    ext a
    rw [mulVec_eq_sum_eigenbasis hD u, Pi.smul_apply, smul_eq_mul]
    have hu_exp : u a = ∑ m : G.Dicke,
        (∑ b : G.Dicke, (hD.eigenvectorBasis m : EuclideanSpace ℝ G.Dicke) b * u b) *
          (hD.eigenvectorBasis m : EuclideanSpace ℝ G.Dicke) a := by
      let U : Matrix G.Dicke G.Dicke ℝ := (hD.eigenvectorUnitary : Matrix G.Dicke G.Dicke ℝ)
      have hUUT : U * Uᵀ = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_mul_star_self hD.eigenvectorUnitary
      have hu1 : u a = ((U * Uᵀ) *ᵥ u) a := by rw [hUUT, Matrix.one_mulVec]
      rw [hu1]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hUa : U a m = (hD.eigenvectorBasis m : EuclideanSpace ℝ G.Dicke) a := rfl
      have hUb : U b m = (hD.eigenvectorBasis m : EuclideanSpace ℝ G.Dicke) b := rfl
      rw [hUa, hUb]; ring
    conv_rhs => rw [hu_exp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : hD.eigenvalues m = G.energyShift - Real.log μ
    · rw [hm]; ring
    · rw [hcomp0 m hm]; ring
  exact ⟨hu_sec, hWu, hH_eig⟩

/-! ### 7. Global ladder operators `S^+`, `S^-`, spin-flip symmetry, and valence-bond singlet -/

/-- The Marshall-signed global lowering operator `(S^-)' = ∑_{side x = false} s_x^- - ∑_{side x = true} s_x^-`
on the strand space. -/
def signedLower : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ :=
  fun σ τ ↦
    ∑ x : G.Strand,
      if σ x = false ∧ τ x = true ∧ (∀ y, y ≠ x → σ y = τ y) then
        (if G.side x.1 = false then (1 : ℝ) else -1)
      else 0

/-- The Marshall-signed global raising operator `(S^+)' = ((S^-)')ᵀ`. -/
def signedRaise : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ :=
  G.signedLowerᵀ

/-- Global spin-flip involution `σ ↦ !σ` on the strand space. -/
def flipStrand (σ : G.Strand → Bool) : G.Strand → Bool := fun x ↦ !(σ x)

lemma flipStrand_invol (σ : G.Strand → Bool) : G.flipStrand (G.flipStrand σ) = σ := by
  ext x; simp [flipStrand]

lemma wt_flipStrand (σ : G.Strand → Bool) : wt (G.flipStrand σ) + wt σ = G.totalStrands := by
  unfold wt flipStrand totalStrands
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset G.Strand)) (p := fun x ↦ σ x = true)
  simp only [Finset.card_univ] at h
  have heq : (Finset.univ.filter fun x : G.Strand ↦ (!σ x) = true) =
      Finset.univ.filter fun x : G.Strand ↦ ¬ σ x = true := by
    ext x; cases σ x <;> simp
  rw [heq]; omega

/-- Spin-flip commutes with `strandHPos` and `symProj`, so sectors `k` and `N - k` have identical
`kernelBlock 1` eigenvalues! -/
lemma strandKernel_flipStrand (r : ℕ) (σ τ : G.Strand → Bool) :
    G.strandKernel r (G.flipStrand σ) (G.flipStrand τ) = G.strandKernel r σ τ := by
  let F : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ :=
    fun x y ↦ if G.flipStrand x = y then 1 else 0
  have hF_sq : F * F = 1 := by
    ext x y; rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (G.flipStrand x)]
    · simp [F, G.flipStrand_invol]
    · intro z _ hz; simp [F, Ne.symm hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hF_conj : ∀ (M : Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) (x y : G.Strand → Bool),
      (F * M * F) x y = M (G.flipStrand x) (G.flipStrand y) := by
    intro M x y
    rw [Matrix.mul_apply, Finset.sum_eq_single (G.flipStrand y)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (G.flipStrand x)]
      · simp [F, G.flipStrand_invol]
      · intro z _ hz; simp [F, Ne.symm hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz
      have hFz : F z y = 0 := by
        simp only [F]
        split_ifs with h
        · exfalso; apply hz; rw [← h, G.flipStrand_invol]
        · rfl
      simp [hFz]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hF_H : F * G.strandHPos * F = G.strandHPos := by
    ext x y; rw [hF_conj]
    unfold strandHPos
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, liftGate, psiProj]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    have hrest : (∀ k, k ≠ p.1 → k ≠ p.2 → G.flipStrand x k = G.flipStrand y k) ↔
        (∀ k, k ≠ p.1 → k ≠ p.2 → x k = y k) :=
      ⟨fun h k h1 h2 ↦ by
        have hk := h k h1 h2
        unfold flipStrand at hk
        cases hx : x k <;> cases hy : y k <;> simp_all,
       fun h k h1 h2 ↦ congrArg (!·) (h k h1 h2)⟩
    have hne1 : G.flipStrand x p.1 ≠ G.flipStrand x p.2 ↔ x p.1 ≠ x p.2 := by
      simp [flipStrand]
    have hne2 : G.flipStrand y p.1 ≠ G.flipStrand y p.2 ↔ y p.1 ≠ y p.2 := by
      simp [flipStrand]
    split_ifs <;> simp_all
  have hF_P : F * G.symProj * F = G.symProj := by
    ext x y; rw [hF_conj]
    simp only [symProj_apply]
    have hcomp : ∀ (q : G.Strand → Bool) (v : V),
        G.vertexWt (G.flipStrand q) v + G.vertexWt q v = G.nStrands v := by
      intro q v; unfold vertexWt flipStrand
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (G.nStrands v)))) (p := fun i ↦ q ⟨v, i⟩ = true)
      simp only [Finset.card_univ, Fintype.card_fin] at h
      have heq : (Finset.univ.filter fun i : Fin (G.nStrands v) ↦ (!q ⟨v, i⟩) = true) =
          Finset.univ.filter fun i : Fin (G.nStrands v) ↦ ¬ q ⟨v, i⟩ = true := by
        ext i; cases q ⟨v, i⟩ <;> simp
      rw [heq]; omega
    have hcard : ∀ ρ : G.Strand → Bool,
        G.dickeCard (G.dickeOf (G.flipStrand ρ)) = G.dickeCard (G.dickeOf ρ) := by
      intro ρ
      unfold dickeCard
      refine Finset.card_bij (fun z _ ↦ G.flipStrand z) ?_ ?_ ?_
      · intro z hz
        have hzd := (Finset.mem_filter.mp hz).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (funext fun v ↦ ?_)⟩
        have hzv : G.vertexWt z v = G.vertexWt (G.flipStrand ρ) v :=
          congrFun (congrArg Subtype.val hzd) v
        have h1 := hcomp z v; have h2 := hcomp ρ v
        simp only [dickeOf]; omega
      · intro z₁ _ z₂ _ h; rw [← G.flipStrand_invol z₁, ← G.flipStrand_invol z₂, h]
      · intro z hz
        have hzd := (Finset.mem_filter.mp hz).2
        refine ⟨G.flipStrand z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (funext fun v ↦ ?_)⟩,
          G.flipStrand_invol z⟩
        have hzv : G.vertexWt z v = G.vertexWt ρ v := congrFun (congrArg Subtype.val hzd) v
        have h1 := hcomp z v; have h2 := hcomp ρ v
        simp only [dickeOf]; omega
    have hiff : G.dickeOf (G.flipStrand x) = G.dickeOf (G.flipStrand y) ↔ G.dickeOf x = G.dickeOf y := by
      constructor
      · intro h; apply Subtype.ext; ext v
        have hv := congrFun (congrArg Subtype.val h) v
        have h1 := hcomp x v; have h2 := hcomp y v
        simp only [dickeOf] at hv ⊢; omega
      · intro h; apply Subtype.ext; ext v
        have hv := congrFun (congrArg Subtype.val h) v
        have h1 := hcomp x v; have h2 := hcomp y v
        simp only [dickeOf] at hv ⊢; omega
    by_cases h1 : G.dickeOf (G.flipStrand x) = G.dickeOf (G.flipStrand y)
    · have h2 : G.dickeOf x = G.dickeOf y := hiff.mp h1
      rw [if_pos h1, if_pos h2, hcard x]
    · have h2 : G.dickeOf x ≠ G.dickeOf y := fun h ↦ h1 (hiff.mpr h)
      rw [if_neg h1, if_neg h2]
  -- Now conjugate `strandKernel r` by `F`!
  let _ : NormedRing (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) :=
    Matrix.linftyOpNormedAlgebra
  have hF_exp : F * NormedSpace.exp ((r : ℝ) • G.strandHPos) * F =
      NormedSpace.exp ((r : ℝ) • G.strandHPos) := by
    have hpow : ∀ m : ℕ, F * ((r : ℝ) • G.strandHPos) ^ m * F = ((r : ℝ) • G.strandHPos) ^ m := by
      intro m
      induction m with
      | zero => simpa using hF_sq
      | succ m ih =>
        calc F * ((r : ℝ) • G.strandHPos) ^ (m + 1) * F
            = (F * ((r : ℝ) • G.strandHPos) * F) * (F * ((r : ℝ) • G.strandHPos) ^ m * F) := by
              rw [pow_succ']
              simp only [Matrix.mul_assoc]
              have hmid : F * (F * (((r : ℝ) • G.strandHPos) ^ m * F)) =
                  ((r : ℝ) • G.strandHPos) ^ m * F := by
                rw [← Matrix.mul_assoc F F, hF_sq, Matrix.one_mul]
              rw [hmid]
          _ = ((r : ℝ) • G.strandHPos) * ((r : ℝ) • G.strandHPos) ^ m := by
              rw [Matrix.mul_smul, Matrix.smul_mul, hF_H, ih]
          _ = ((r : ℝ) • G.strandHPos) ^ (m + 1) := (pow_succ' _ _).symm
    have hsum := congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) ((r : ℝ) • G.strandHPos)
    have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) ((r : ℝ) • G.strandHPos)
    have hhas : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • ((r : ℝ) • G.strandHPos) ^ n)
        (NormedSpace.exp ((r : ℝ) • G.strandHPos)) := by
      rw [hsum]; exact hs.hasSum
    have hL : HasSum (fun m : ℕ ↦ F * ((m.factorial : ℝ)⁻¹ • ((r : ℝ) • G.strandHPos) ^ m) * F)
        (F * NormedSpace.exp ((r : ℝ) • G.strandHPos) * F) := by
      let L : Matrix _ _ ℝ →ₗ[ℝ] Matrix _ _ ℝ :=
        (LinearMap.mulRight ℝ F).comp (LinearMap.mulLeft ℝ F)
      exact hhas.map L (LinearMap.continuous_of_finiteDimensional L)
    have heq : (fun m : ℕ ↦ F * ((m.factorial : ℝ)⁻¹ • ((r : ℝ) • G.strandHPos) ^ m) * F) =
        (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹ • ((r : ℝ) • G.strandHPos) ^ m)) := by
      funext m; rw [Matrix.mul_smul, Matrix.smul_mul, hpow m]
    rw [heq] at hL
    exact hL.unique hhas
  rw [← hF_conj (G.strandKernel r) σ τ]
  have hFK : F * G.strandKernel r * F = G.strandKernel r := by
    unfold strandKernel
    calc F * (G.symProj * NormedSpace.exp ((r : ℝ) • G.strandHPos) * G.symProj) * F
        = (F * G.symProj * F) * (F * NormedSpace.exp ((r : ℝ) • G.strandHPos) * F) *
            (F * G.symProj * F) := by
          simp only [Matrix.mul_assoc]
          have h1 : F * (F * (NormedSpace.exp ((r : ℝ) • G.strandHPos) *
              (F * (F * (G.symProj * F))))) =
              NormedSpace.exp ((r : ℝ) • G.strandHPos) * (G.symProj * F) := by
            rw [← Matrix.mul_assoc F F, hF_sq, Matrix.one_mul, ← Matrix.mul_assoc F F, hF_sq,
              Matrix.one_mul]
          rw [h1]
      _ = G.symProj * NormedSpace.exp ((r : ℝ) • G.strandHPos) * G.symProj := by
          rw [hF_P, hF_exp]
  rw [hFK]

/-- `signedLower` commutes with `strandHPos` and `symProj` (hence with `strandKernel 1`)! -/
lemma signedLower_comm_strandHPos :
    G.signedLower * G.strandHPos = G.strandHPos * G.signedLower := by
  -- Check term-by-term for each oriented pair `(a, b)` with `side a.1 = false, side b.1 = true`:
  -- `signedLower` commutes with `liftGate a b psiProj`!
  -- Because on strands `c ∉ {a, b}`, `s_c^-` commutes trivially with `liftGate a b psiProj`,
  -- and on `{a, b}`, `s_a^- - s_b^-` commutes with `|ψ⟩⟨ψ|` (`ψ = |10⟩ + |01⟩`):
  -- `(s_a^- - s_b^-)(|10⟩ + |01⟩) = |00⟩ - |00⟩ = 0` AND `(s_a^- - s_b^-)|11⟩ = |01⟩ - |10⟩ ⊥ ψ`!
  have hpair : ∀ p ∈ G.orientedPairs,
      G.signedLower * liftGate p.1 p.2 psiProj = liftGate p.1 p.2 psiProj * G.signedLower := by
    intro p hp
    have hside := (Finset.mem_filter.mp hp).2
    have hne : p.1 ≠ p.2 := G.mem_orientedPairs_ne hp
    -- Split `signedLower = L_{ab} + L_{rest}` where `L_{ab}` sums over `{p.1, p.2}` and `L_{rest}` over `x ∉ {p.1, p.2}`
    let term : G.Strand → Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ := fun x σ τ ↦
      if σ x = false ∧ τ x = true ∧ (∀ y, y ≠ x → σ y = τ y) then
        (if G.side x.1 = false then (1 : ℝ) else -1)
      else 0
    have hSL : G.signedLower = ∑ x : G.Strand, term x := by
      ext σ τ; simp only [signedLower, Matrix.sum_apply]; rfl
    -- Each `term x` for `x ∉ {p.1, p.2}` commutes with `liftGate p.1 p.2 psiProj`
    have hcomm_other : ∀ x : G.Strand, x ≠ p.1 → x ≠ p.2 →
        term x * liftGate p.1 p.2 psiProj = liftGate p.1 p.2 psiProj * term x := by
      intro x hx1 hx2
      ext σ τ
      rw [Matrix.mul_apply, Matrix.mul_apply]
      -- Left sum is nonzero only at `ρ = update σ x true` (when `σ x = false`)
      -- Right sum is nonzero only at `ρ = update τ x false` (when `τ x = true`)
      by_cases hσx : σ x = false
      · by_cases hτx : τ x = true
        · rw [Finset.sum_eq_single (Function.update σ x true)]
          · rw [Finset.sum_eq_single (Function.update τ x false)]
            · have hL : term x σ (Function.update σ x true) =
                  if G.side x.1 = false then (1 : ℝ) else -1 := by
                have hc : σ x = false ∧ Function.update σ x true x = true ∧
                    (∀ y, y ≠ x → σ y = Function.update σ x true y) :=
                  ⟨hσx, by simp, fun y hy ↦ by simp [hy]⟩
                simp only [term, if_pos hc]
              have hR : term x (Function.update τ x false) τ =
                  if G.side x.1 = false then (1 : ℝ) else -1 := by
                have hc : Function.update τ x false x = false ∧ τ x = true ∧
                    (∀ y, y ≠ x → Function.update τ x false y = τ y) :=
                  ⟨by simp, hτx, fun y hy ↦ by simp [hy]⟩
                simp only [term, if_pos hc]
              have hgate : liftGate p.1 p.2 psiProj (Function.update σ x true) τ =
                  liftGate p.1 p.2 psiProj σ (Function.update τ x false) := by
                unfold liftGate psiProj
                have hrest : (∀ k, k ≠ p.1 → k ≠ p.2 → Function.update σ x true k = τ k) ↔
                    (∀ k, k ≠ p.1 → k ≠ p.2 → σ k = Function.update τ x false k) := by
                  constructor
                  · intro h k h1 h2
                    by_cases hkx : k = x
                    · subst hkx; simp [hσx]
                    · have := h k h1 h2; simp [hkx] at this ⊢; exact this
                  · intro h k h1 h2
                    by_cases hkx : k = x
                    · subst hkx; simp [hτx]
                    · have := h k h1 h2; simp [hkx] at this ⊢; exact this
                simp [hrest, hx1.symm, hx2.symm]
              rw [hL, hR, hgate, mul_comm]
            · intro ρ _ hneρ
              have h0 : term x ρ τ = 0 := by
                simp only [term, ite_eq_right_iff]; rintro ⟨h1, _, h3⟩
                exfalso; apply hneρ; ext k
                by_cases hkx : k = x
                · subst hkx; simp [h1]
                · simp [hkx, h3 k hkx]
              simp [h0]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro ρ _ hneρ
            have h0 : term x σ ρ = 0 := by
              simp only [term, ite_eq_right_iff]; rintro ⟨_, h2, h3⟩
              exfalso; apply hneρ; ext k
              by_cases hkx : k = x
              · subst hkx; simp [h2]
              · simp [hkx, (h3 k hkx).symm]
            simp [h0]
          · intro h; exact absurd (Finset.mem_univ _) h
        · -- `τ x = false`: both sides are `0`!
          have hL0 : ∑ ρ, term x σ ρ * liftGate p.1 p.2 psiProj ρ τ = 0 := by
            refine Finset.sum_eq_zero fun ρ _ ↦ ?_
            by_cases hρx : ρ x = true
            · have h0 : liftGate p.1 p.2 psiProj ρ τ = 0 := by
                unfold liftGate
                split_ifs with hrest
                · exfalso; have := hrest x hx1 hx2; rw [hρx] at this; exact hτx this.symm
                · rfl
              simp [h0]
            · simp [term, hρx]
          have hR0 : ∑ ρ, liftGate p.1 p.2 psiProj σ ρ * term x ρ τ = 0 := by
            refine Finset.sum_eq_zero fun ρ _ ↦ ?_; simp [term, hτx]
          rw [hL0, hR0]
      · -- `σ x = true`: both sides are `0`!
        have hL0 : ∑ ρ, term x σ ρ * liftGate p.1 p.2 psiProj ρ τ = 0 := by
          refine Finset.sum_eq_zero fun ρ _ ↦ ?_; simp [term, hσx]
        have hR0 : ∑ ρ, liftGate p.1 p.2 psiProj σ ρ * term x ρ τ = 0 := by
          refine Finset.sum_eq_zero fun ρ _ ↦ ?_
          by_cases hρx : ρ x = false
          · have h0 : liftGate p.1 p.2 psiProj σ ρ = 0 := by
              unfold liftGate
              split_ifs with hrest
              · exfalso; have := hrest x hx1 hx2; rw [hρx] at this; exact hσx this
              · rfl
            simp [h0]
          · simp [term, hρx]
        rw [hL0, hR0]
    -- On `{p.1, p.2}`, BOTH `(term p.1 + term p.2) * liftGate p.1 p.2 psiProj` and
    -- `liftGate p.1 p.2 psiProj * (term p.1 + term p.2)` are IDENTICALLY ZERO!
    have hpair0_L : (term p.1 + term p.2) * liftGate p.1 p.2 psiProj = 0 := by
      ext σ τ
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.zero_apply]
      -- Nonzero only when `σ p.1 = false, σ p.2 = false`, where `ρ₁ = update σ p.1 true` (+1) and
      -- `ρ₂ = update σ p.2 true` (-1) give IDENTICAL `liftGate p.1 p.2 psiProj ρ τ`!
      rw [Finset.sum_congr rfl fun ρ _ ↦ add_mul _ _ _, Finset.sum_add_distrib]
      by_cases hσ1 : σ p.1 = false
      · by_cases hσ2 : σ p.2 = false
        · let ρ₁ := Function.update σ p.1 true
          let ρ₂ := Function.update σ p.2 true
          rw [Finset.sum_eq_single ρ₁, Finset.sum_eq_single ρ₂]
          · have ht1 : term p.1 σ ρ₁ = 1 := by
              have hc : σ p.1 = false ∧ ρ₁ p.1 = true ∧ (∀ y, y ≠ p.1 → σ y = ρ₁ y) :=
                ⟨hσ1, by simp [ρ₁], fun y hy ↦ by simp [ρ₁, hy]⟩
              simp only [term, if_pos hc, hside.1, ↓reduceIte]
            have ht2 : term p.2 σ ρ₂ = -1 := by
              have hc : σ p.2 = false ∧ ρ₂ p.2 = true ∧ (∀ y, y ≠ p.2 → σ y = ρ₂ y) :=
                ⟨hσ2, by simp [ρ₂], fun y hy ↦ by simp [ρ₂, hy]⟩
              simp only [term, if_pos hc, hside.2.1, Bool.true_eq_false, ↓reduceIte]
            have hgate : liftGate p.1 p.2 psiProj ρ₁ τ = liftGate p.1 p.2 psiProj ρ₂ τ := by
              unfold liftGate psiProj
              have hrest : (∀ k, k ≠ p.1 → k ≠ p.2 → ρ₁ k = τ k) ↔
                  (∀ k, k ≠ p.1 → k ≠ p.2 → ρ₂ k = τ k) := by
                constructor <;> (intro h k h1 h2; have := h k h1 h2; simp [ρ₁, ρ₂, h1, h2] at this ⊢; exact this)
              simp [ρ₁, ρ₂, hne, hne.symm, hσ1, hσ2, hrest]
            rw [ht1, ht2, hgate]; ring
          · intro ρ _ hneρ
            have : term p.2 σ ρ = 0 := by
              simp only [term, ite_eq_right_iff]; rintro ⟨_, h2, h3⟩; exfalso; apply hneρ
              ext k; by_cases hk : k = p.2; subst hk; simp [ρ₂, h2]; simp [ρ₂, hk, (h3 k hk).symm]
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro ρ _ hneρ
            have : term p.1 σ ρ = 0 := by
              simp only [term, ite_eq_right_iff]; rintro ⟨_, h2, h3⟩; exfalso; apply hneρ
              ext k; by_cases hk : k = p.1; subst hk; simp [ρ₁, h2]; simp [ρ₁, hk, (h3 k hk).symm]
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · -- `σ p.2 = true`: `term p.2 σ ρ = 0`, and for `term p.1 σ ρ ≠ 0` we have `ρ p.1 = true, ρ p.2 = true`, so `psiProj = 0`!
          have hσ2t : σ p.2 = true := Bool.eq_true_of_not_eq_false hσ2
          have h1 : ∑ ρ, term p.1 σ ρ * liftGate p.1 p.2 psiProj ρ τ = 0 := by
            refine Finset.sum_eq_zero fun ρ _ ↦ ?_
            by_cases h : ρ p.1 = true ∧ (∀ y, y ≠ p.1 → σ y = ρ y)
            · have hρ2 : ρ p.2 = true := by rw [← h.2 p.2 hne.symm, hσ2t]
              have h0 : liftGate p.1 p.2 psiProj ρ τ = 0 := by
                unfold liftGate psiProj; simp [h.1, hρ2]
              simp [h0]
            · have h0 : term p.1 σ ρ = 0 := by
                simp only [term, ite_eq_right_iff]; rintro ⟨_, h2, h3⟩; exact absurd ⟨h2, h3⟩ h
              simp [h0]
          have h2 : ∑ ρ, term p.2 σ ρ * liftGate p.1 p.2 psiProj ρ τ = 0 := by
            refine Finset.sum_eq_zero fun ρ _ ↦ ?_; simp [term, hσ2]
          rw [h1, h2, add_zero]
      · -- `σ p.1 = true`: symmetric!
        have hσ1t : σ p.1 = true := Bool.eq_true_of_not_eq_false hσ1
        have h1 : ∑ ρ, term p.1 σ ρ * liftGate p.1 p.2 psiProj ρ τ = 0 := by
          refine Finset.sum_eq_zero fun ρ _ ↦ ?_; simp [term, hσ1]
        have h2 : ∑ ρ, term p.2 σ ρ * liftGate p.1 p.2 psiProj ρ τ = 0 := by
          refine Finset.sum_eq_zero fun ρ _ ↦ ?_
          by_cases h : ρ p.2 = true ∧ (∀ y, y ≠ p.2 → σ y = ρ y)
          · have hρ1 : ρ p.1 = true := by rw [← h.2 p.1 hne, hσ1t]
            have h0 : liftGate p.1 p.2 psiProj ρ τ = 0 := by
              unfold liftGate psiProj; simp [h.1, hρ1]
            simp [h0]
          · have h0 : term p.2 σ ρ = 0 := by
              simp only [term, ite_eq_right_iff]; rintro ⟨_, h2, h3⟩; exact absurd ⟨h2, h3⟩ h
            simp [h0]
        rw [h1, h2, add_zero]
    have hpair0_R : liftGate p.1 p.2 psiProj * (term p.1 + term p.2) = 0 := by
      ext σ τ
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.zero_apply]
      rw [Finset.sum_congr rfl fun ρ _ ↦ mul_add _ _ _, Finset.sum_add_distrib]
      by_cases hτ1 : τ p.1 = true
      · by_cases hτ2 : τ p.2 = true
        · let ρ₁ := Function.update τ p.1 false
          let ρ₂ := Function.update τ p.2 false
          rw [Finset.sum_eq_single ρ₁, Finset.sum_eq_single ρ₂]
          · have ht1 : term p.1 ρ₁ τ = 1 := by
              have hc : ρ₁ p.1 = false ∧ τ p.1 = true ∧ (∀ y, y ≠ p.1 → ρ₁ y = τ y) :=
                ⟨by simp [ρ₁], hτ1, fun y hy ↦ by simp [ρ₁, hy]⟩
              simp only [term, if_pos hc, hside.1, ↓reduceIte]
            have ht2 : term p.2 ρ₂ τ = -1 := by
              have hc : ρ₂ p.2 = false ∧ τ p.2 = true ∧ (∀ y, y ≠ p.2 → ρ₂ y = τ y) :=
                ⟨by simp [ρ₂], hτ2, fun y hy ↦ by simp [ρ₂, hy]⟩
              simp only [term, if_pos hc, hside.2.1, Bool.true_eq_false, ↓reduceIte]
            have hgate : liftGate p.1 p.2 psiProj σ ρ₁ = liftGate p.1 p.2 psiProj σ ρ₂ := by
              unfold liftGate psiProj
              have hrest : (∀ k, k ≠ p.1 → k ≠ p.2 → σ k = ρ₁ k) ↔
                  (∀ k, k ≠ p.1 → k ≠ p.2 → σ k = ρ₂ k) := by
                constructor <;> (intro h k h1 h2; have := h k h1 h2; simp [ρ₁, ρ₂, h1, h2] at this ⊢; exact this)
              simp [ρ₁, ρ₂, hne, hne.symm, hτ1, hτ2, hrest]
            rw [ht1, ht2, hgate]; ring
          · intro ρ _ hneρ
            have : term p.2 ρ τ = 0 := by
              simp only [term, ite_eq_right_iff]; rintro ⟨h1, _, h3⟩; exfalso; apply hneρ
              ext k; by_cases hk : k = p.2; subst hk; simp [ρ₂, h1]; simp [ρ₂, hk, h3 k hk]
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro ρ _ hneρ
            have : term p.1 ρ τ = 0 := by
              simp only [term, ite_eq_right_iff]; rintro ⟨h1, _, h3⟩; exfalso; apply hneρ
              ext k; by_cases hk : k = p.1; subst hk; simp [ρ₁, h1]; simp [ρ₁, hk, h3 k hk]
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hτ2f : τ p.2 = false := Bool.eq_false_iff.mpr hτ2
          have h1 : ∑ ρ, liftGate p.1 p.2 psiProj σ ρ * term p.1 ρ τ = 0 := by
            refine Finset.sum_eq_zero fun ρ _ ↦ ?_
            by_cases h : ρ p.1 = false ∧ (∀ y, y ≠ p.1 → ρ y = τ y)
            · have hρ2 : ρ p.2 = false := by rw [h.2 p.2 hne.symm, hτ2f]
              have h0 : liftGate p.1 p.2 psiProj σ ρ = 0 := by
                unfold liftGate psiProj; simp [h.1, hρ2]
              simp [h0]
            · have h0 : term p.1 ρ τ = 0 := by
                simp only [term, ite_eq_right_iff]; rintro ⟨h1, _, h3⟩; exact absurd ⟨h1, h3⟩ h
              simp [h0]
          have h2 : ∑ ρ, liftGate p.1 p.2 psiProj σ ρ * term p.2 ρ τ = 0 := by
            refine Finset.sum_eq_zero fun ρ _ ↦ ?_; simp [term, hτ2]
          rw [h1, h2, add_zero]
      · have hτ1f : τ p.1 = false := Bool.eq_false_iff.mpr hτ1
        have h1 : ∑ ρ, liftGate p.1 p.2 psiProj σ ρ * term p.1 ρ τ = 0 := by
          refine Finset.sum_eq_zero fun ρ _ ↦ ?_; simp [term, hτ1]
        have h2 : ∑ ρ, liftGate p.1 p.2 psiProj σ ρ * term p.2 ρ τ = 0 := by
          refine Finset.sum_eq_zero fun ρ _ ↦ ?_
          by_cases h : ρ p.2 = false ∧ (∀ y, y ≠ p.2 → ρ y = τ y)
          · have hρ1 : ρ p.1 = false := by rw [h.2 p.1 hne, hτ1f]
            have h0 : liftGate p.1 p.2 psiProj σ ρ = 0 := by
              unfold liftGate psiProj; simp [h.1, hρ1]
            simp [h0]
          · have h0 : term p.2 ρ τ = 0 := by
              simp only [term, ite_eq_right_iff]; rintro ⟨h1, _, h3⟩; exact absurd ⟨h1, h3⟩ h
            simp [h0]
        rw [h1, h2, add_zero]
    rw [hSL]
    have hsplit : (Finset.univ : Finset G.Strand) =
        insert p.1 (insert p.2 (Finset.univ.filter fun x ↦ x ≠ p.1 ∧ x ≠ p.2)) := by
      ext x; by_cases h1 : x = p.1 <;> by_cases h2 : x = p.2 <;> simp [h1, h2]
    rw [hsplit, Finset.sum_insert (by simp [hne]), Finset.sum_insert (by simp)]
    rw [← add_assoc, Matrix.add_mul, Matrix.mul_add, hpair0_L, hpair0_R, zero_add, zero_add,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have h := (Finset.mem_filter.mp hx).2
    exact hcomm_other x h.1 h.2
  unfold strandHPos
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hpair p hp]

/-- `signedLower` commutes with `symProj`! -/
lemma signedLower_comm_symProj :
    G.signedLower * G.symProj = G.symProj * G.signedLower := by
  -- For any `σ, τ`, both sides depend only on `dickeOf σ` and `dickeOf τ` and vanish unless
  -- `dickeOf τ = dickeOf σ + e_v` for a single vertex `v`, where double counting gives equality!
  have hrow : ∀ (x : G.Strand → Bool) (b : G.Dicke),
      (∑ ρ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = b), G.signedLower x ρ) =
        ∑ v : V,
          if (∀ w, w ≠ v → b.1 w = G.vertexWt x w) ∧ b.1 v = G.vertexWt x v + 1 then
            (if G.side v = false then (1 : ℝ) else -1) * ((G.nStrands v - G.vertexWt x v : ℕ) : ℝ)
          else 0 := by
    intro x b
    unfold signedLower
    rw [Finset.sum_comm]
    -- Group `∑ y : G.Strand` by vertex `v : V` and index `i : Fin (G.nStrands v)`!
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hterm : ∀ i : Fin (G.nStrands v),
        (∑ ρ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = b),
          if x ⟨v, i⟩ = false ∧ ρ ⟨v, i⟩ = true ∧ (∀ y, y ≠ ⟨v, i⟩ → x y = ρ y) then
            (if G.side v = false then (1 : ℝ) else -1)
          else 0) =
        if x ⟨v, i⟩ = false ∧
            (∀ w, w ≠ v → b.1 w = G.vertexWt x w) ∧ b.1 v = G.vertexWt x v + 1 then
          (if G.side v = false then (1 : ℝ) else -1)
        else 0 := by
      intro i
      by_cases hxi : x ⟨v, i⟩ = false
      · let x' := Function.update x ⟨v, i⟩ true
        have hdicke_iff : G.dickeOf x' = b ↔
            (∀ w, w ≠ v → b.1 w = G.vertexWt x w) ∧ b.1 v = G.vertexWt x v + 1 := by
          have hw_oth : ∀ w, w ≠ v → G.vertexWt x' w = G.vertexWt x w := fun w hw ↦ by
            unfold vertexWt; congr 1; ext k
            have hne : (⟨w, k⟩ : G.Strand) ≠ ⟨v, i⟩ := fun h ↦ hw (congrArg Sigma.fst h)
            simp [x', hne]
          have hw_v : G.vertexWt x' v = G.vertexWt x v + 1 := by
            unfold vertexWt
            have hset : (Finset.univ.filter fun k : Fin (G.nStrands v) ↦ x' ⟨v, k⟩ = true) =
                insert i (Finset.univ.filter fun k : Fin (G.nStrands v) ↦ x ⟨v, k⟩ = true) := by
              ext k
              by_cases hki : k = i
              · subst hki; simp [x']
              · have hne : (⟨v, k⟩ : G.Strand) ≠ ⟨v, i⟩ := fun h ↦ hki (eq_of_heq (Sigma.mk.inj h).2)
                simp [x', hne, hki]
            rw [hset, Finset.card_insert_of_notMem (by simp [hxi])]
          constructor
          · intro heq
            have hval := fun w ↦ congrFun (congrArg Subtype.val heq) w
            exact ⟨fun w hw ↦ (hval w).symm.trans (hw_oth w hw), by rw [← hval v]; exact hw_v⟩
          · rintro ⟨hoth, hv⟩
            apply Subtype.ext; ext w; simp only [dickeOf]
            by_cases hw : w = v
            · subst hw; rw [hw_v, hv]
            · rw [hw_oth w hw, hoth w hw]
        rw [Finset.sum_filter]
        rw [Finset.sum_eq_single x']
        · have hc : x ⟨v, i⟩ = false ∧ x' ⟨v, i⟩ = true ∧ (∀ y, y ≠ ⟨v, i⟩ → x y = x' y) :=
            ⟨hxi, by simp [x'], fun y hy ↦ by simp [x', hy]⟩
          rw [if_pos hc]
          simp only [hxi, true_and, hdicke_iff]
        · intro ρ _ hneρ
          by_cases h1 : G.dickeOf ρ = b
          · simp only [h1, ↓reduceIte]
            by_cases h2 : x ⟨v, i⟩ = false ∧ ρ ⟨v, i⟩ = true ∧ (∀ y, y ≠ ⟨v, i⟩ → x y = ρ y)
            · exfalso; apply hneρ; ext k
              by_cases hk : k = ⟨v, i⟩
              · subst hk; simp [x', h2.2.1]
              · simp [x', hk, (h2.2.2 k hk).symm]
            · simp only [h2, ↓reduceIte]
          · simp only [h1, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hxi]
    simp_rw [hterm]
    by_cases hb : (∀ w, w ≠ v → b.1 w = G.vertexWt x w) ∧ b.1 v = G.vertexWt x v + 1
    · rw [if_pos hb]
      have hsimp : ∀ i : Fin (G.nStrands v),
          (if x ⟨v, i⟩ = false ∧ (∀ w, w ≠ v → b.1 w = G.vertexWt x w) ∧ b.1 v = G.vertexWt x v + 1
           then (if G.side v = false then (1 : ℝ) else -1) else 0) =
          if x ⟨v, i⟩ = false then (if G.side v = false then (1 : ℝ) else -1) else 0 := fun i ↦ by
        by_cases hxi : x ⟨v, i⟩ = false
        · rw [if_pos ⟨hxi, hb.1, hb.2⟩, if_pos hxi]
        · rw [if_neg (fun h ↦ hxi h.1), if_neg hxi]
      simp_rw [hsimp, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcnt : (Finset.univ.filter fun i : Fin (G.nStrands v) ↦ x ⟨v, i⟩ = false).card =
          G.nStrands v - G.vertexWt x v := by
        have h := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (G.nStrands v)))) (p := fun k ↦ x ⟨v, k⟩ = true)
        simp only [Finset.card_univ, Fintype.card_fin] at h
        have heq : (Finset.univ.filter fun k : Fin (G.nStrands v) ↦ ¬ x ⟨v, k⟩ = true) =
            Finset.univ.filter fun k : Fin (G.nStrands v) ↦ x ⟨v, k⟩ = false := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
        rw [heq] at h; unfold vertexWt; omega
      rw [hcnt, mul_comm]
    · simp [hb]
  -- Similarly compute column sum over `{ρ | dickeOf ρ = a}`!
  have hcol : ∀ (y : G.Strand → Bool) (a : G.Dicke),
      (∑ ρ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = a), G.signedLower ρ y) =
        ∑ v : V,
          if (∀ w, w ≠ v → a.1 w = G.vertexWt y w) ∧ a.1 v + 1 = G.vertexWt y v then
            (if G.side v = false then (1 : ℝ) else -1) * (G.vertexWt y v : ℝ)
          else 0 := by
    intro y a
    unfold signedLower
    rw [Finset.sum_comm, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hterm : ∀ i : Fin (G.nStrands v),
        (∑ ρ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = a),
          if ρ ⟨v, i⟩ = false ∧ y ⟨v, i⟩ = true ∧ (∀ z, z ≠ ⟨v, i⟩ → ρ z = y z) then
            (if G.side v = false then (1 : ℝ) else -1)
          else 0) =
        if y ⟨v, i⟩ = true ∧
            (∀ w, w ≠ v → a.1 w = G.vertexWt y w) ∧ a.1 v + 1 = G.vertexWt y v then
          (if G.side v = false then (1 : ℝ) else -1)
        else 0 := by
      intro i
      by_cases hyi : y ⟨v, i⟩ = true
      · let y' := Function.update y ⟨v, i⟩ false
        have hdicke_iff : G.dickeOf y' = a ↔
            (∀ w, w ≠ v → a.1 w = G.vertexWt y w) ∧ a.1 v + 1 = G.vertexWt y v := by
          have hw_oth : ∀ w, w ≠ v → G.vertexWt y' w = G.vertexWt y w := fun w hw ↦ by
            unfold vertexWt; congr 1; ext k
            have hne : (⟨w, k⟩ : G.Strand) ≠ ⟨v, i⟩ := fun h ↦ hw (congrArg Sigma.fst h)
            simp [y', hne]
          have hw_v : G.vertexWt y' v + 1 = G.vertexWt y v := by
            unfold vertexWt
            have hset : (Finset.univ.filter fun k : Fin (G.nStrands v) ↦ y' ⟨v, k⟩ = true) =
                (Finset.univ.filter fun k : Fin (G.nStrands v) ↦ y ⟨v, k⟩ = true).erase i := by
              ext k
              by_cases hki : k = i
              · subst hki; simp [y']
              · have hne : (⟨v, k⟩ : G.Strand) ≠ ⟨v, i⟩ := fun h ↦ hki (eq_of_heq (Sigma.mk.inj h).2)
                simp [y', hne, hki]
            have hmem : i ∈ Finset.univ.filter fun k : Fin (G.nStrands v) ↦ y ⟨v, k⟩ = true :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩
            rw [hset, Finset.card_erase_add_one hmem]
          constructor
          · intro heq
            have hval := fun w ↦ congrFun (congrArg Subtype.val heq) w
            exact ⟨fun w hw ↦ (hval w).symm.trans (hw_oth w hw), by rw [← hval v]; exact hw_v⟩
          · rintro ⟨hoth, hv⟩
            apply Subtype.ext; ext w; simp only [dickeOf]
            by_cases hw : w = v
            · subst hw; omega
            · rw [hw_oth w hw, hoth w hw]
        rw [Finset.sum_filter, Finset.sum_eq_single y']
        · have hc : y' ⟨v, i⟩ = false ∧ y ⟨v, i⟩ = true ∧ (∀ z, z ≠ ⟨v, i⟩ → y' z = y z) :=
            ⟨by simp [y'], hyi, fun z hz ↦ by simp [y', hz]⟩
          rw [if_pos hc]
          simp only [hyi, true_and, hdicke_iff]
        · intro ρ _ hneρ
          by_cases h1 : G.dickeOf ρ = a
          · simp only [h1, ↓reduceIte]
            by_cases h2 : ρ ⟨v, i⟩ = false ∧ y ⟨v, i⟩ = true ∧ (∀ z, z ≠ ⟨v, i⟩ → ρ z = y z)
            · exfalso; apply hneρ; ext k
              by_cases hk : k = ⟨v, i⟩
              · subst hk; simp [y', h2.1]
              · simp [y', hk, h2.2.2 k hk]
            · simp only [h2, ↓reduceIte]
          · simp only [h1, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hyi]
    simp_rw [hterm]
    by_cases ha : (∀ w, w ≠ v → a.1 w = G.vertexWt y w) ∧ a.1 v + 1 = G.vertexWt y v
    · rw [if_pos ha]
      have hsimp : ∀ i : Fin (G.nStrands v),
          (if y ⟨v, i⟩ = true ∧ (∀ w, w ≠ v → a.1 w = G.vertexWt y w) ∧ a.1 v + 1 = G.vertexWt y v
           then (if G.side v = false then (1 : ℝ) else -1) else 0) =
          if y ⟨v, i⟩ = true then (if G.side v = false then (1 : ℝ) else -1) else 0 := fun i ↦ by
        by_cases hyi : y ⟨v, i⟩ = true
        · rw [if_pos ⟨hyi, ha.1, ha.2⟩, if_pos hyi]
        · rw [if_neg (fun h ↦ hyi h.1), if_neg hyi]
      simp_rw [hsimp, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      unfold vertexWt; ring
    · simp [ha]
  -- Double counting over `{ρ₁ | dickeOf ρ₁ = dickeOf σ} × {ρ₂ | dickeOf ρ₂ = dickeOf τ}`!
  ext σ τ
  have hdouble1 :
      (∑ ρ₁ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf σ),
        ∑ ρ₂ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf τ), G.signedLower ρ₁ ρ₂) =
      (G.dickeCard (G.dickeOf σ) : ℝ) *
        ∑ ρ₂ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf τ), G.signedLower σ ρ₂ := by
    have hconst : ∀ ρ₁ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf σ),
        (∑ ρ₂ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf τ), G.signedLower ρ₁ ρ₂) =
        ∑ ρ₂ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf τ), G.signedLower σ ρ₂ := by
      intro ρ₁ hρ₁
      have heq : G.dickeOf ρ₁ = G.dickeOf σ := (Finset.mem_filter.mp hρ₁).2
      have hwt_eq : ∀ w, G.vertexWt ρ₁ w = G.vertexWt σ w := fun w ↦
        congrFun (congrArg Subtype.val heq) w
      rw [hrow ρ₁, hrow σ]; simp only [hwt_eq]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]; rfl
  have hdouble2 :
      (∑ ρ₁ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf σ),
        ∑ ρ₂ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf τ), G.signedLower ρ₁ ρ₂) =
      (G.dickeCard (G.dickeOf τ) : ℝ) *
        ∑ ρ₁ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf σ), G.signedLower ρ₁ τ := by
    rw [Finset.sum_comm (f := fun ρ₁ ρ₂ ↦ G.signedLower ρ₁ ρ₂)]
    have hconst : ∀ ρ₂ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf τ),
        (∑ ρ₁ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf σ), G.signedLower ρ₁ ρ₂) =
        ∑ ρ₁ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf σ), G.signedLower ρ₁ τ := by
      intro ρ₂ hρ₂
      have heq : G.dickeOf ρ₂ = G.dickeOf τ := (Finset.mem_filter.mp hρ₂).2
      have hwt_eq : ∀ w, G.vertexWt ρ₂ w = G.vertexWt τ w := fun w ↦
        congrFun (congrArg Subtype.val heq) w
      rw [hcol ρ₂, hcol τ]; simp only [hwt_eq]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]; rfl
  have hlhs : (G.signedLower * G.symProj) σ τ = (G.dickeCard (G.dickeOf τ) : ℝ)⁻¹ *
      ∑ ρ₂ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf τ), G.signedLower σ ρ₂ := by
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [symProj_apply]; by_cases h : G.dickeOf ρ = G.dickeOf τ <;> simp [h]; ring
  have hrhs : (G.symProj * G.signedLower) σ τ = (G.dickeCard (G.dickeOf σ) : ℝ)⁻¹ *
      ∑ ρ₁ ∈ Finset.univ.filter (fun ρ ↦ G.dickeOf ρ = G.dickeOf σ), G.signedLower ρ₁ τ := by
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [symProj_apply]
    by_cases h : G.dickeOf ρ = G.dickeOf σ
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hlhs, hrhs]
  have hpos1 : (G.dickeCard (G.dickeOf σ) : ℝ) ≠ 0 := by exact_mod_cast (G.dickeCard_pos _).ne'
  have hpos2 : (G.dickeCard (G.dickeOf τ) : ℝ) ≠ 0 := by exact_mod_cast (G.dickeCard_pos _).ne'
  have heq := hdouble1.symm.trans hdouble2
  field_simp [hpos1, hpos2]
  linarith

/-- Commutator identity `[S^+, S^-] = 2 S^z` in the Marshall-signed basis:
`‖(S^-)' v‖² - ‖(S^+)' v‖² = (2 k - N) ‖v‖²` for any vector `v` in sector `wt = k`! -/
lemma signedLower_norm_sq_sub_signedRaise {k : ℕ} {v : (G.Strand → Bool) → ℝ}
    (hv : ∀ σ, wt σ ≠ k → v σ = 0) :
    dotProduct (G.signedLower *ᵥ v) (G.signedLower *ᵥ v) -
    dotProduct (G.signedRaise *ᵥ v) (G.signedRaise *ᵥ v) =
      ((2 * (k : ℝ) - (G.totalStrands : ℝ))) * dotProduct v v := by
  -- Compute `(S^+)' * (S^-)' - (S^-)' * (S^+)' = Matrix.diagonal (fun σ ↦ 2 * wt σ - N)`!
  have hcomm : G.signedRaise * G.signedLower - G.signedLower * G.signedRaise =
      Matrix.diagonal (fun σ : G.Strand → Bool ↦ (2 * (wt σ : ℝ) - (G.totalStrands : ℝ))) := by
    ext σ τ
    simp only [Matrix.sub_apply, Matrix.mul_apply, signedRaise, Matrix.transpose_apply,
      Matrix.diagonal_apply]
    let sgn : G.Strand → ℝ := fun x ↦ if G.side x.1 = false then 1 else -1
    have hsgn2 : ∀ x, sgn x * sgn x = 1 := fun x ↦ by simp only [sgn]; split_ifs <;> norm_num
    -- Explicit entries of `signedLower ρ σ` and `signedLower σ ρ`
    have hL : ∀ (a b : G.Strand → Bool), G.signedLower a b =
        ∑ x : G.Strand, if a x = false ∧ b x = true ∧ (∀ y, y ≠ x → a y = b y) then sgn x else 0 :=
      fun _ _ ↦ rfl
    -- For each `x, y : G.Strand`, the off-diagonal terms `x ≠ y` cancel identically between
    -- `(S^+)' (S^-)'` and `(S^-)' (S^+)'` because `s_x^+` and `s_y^-` commute for `x ≠ y`!
    -- Specifically, expand both `∑ ρ, signedLower ρ σ * signedLower ρ τ` and
    -- `∑ ρ, signedLower σ ρ * signedLower τ ρ` as double sums over `x, y : G.Strand`!
    have h1 : (∑ ρ, G.signedLower ρ σ * G.signedLower ρ τ) =
        ∑ x : G.Strand, ∑ y : G.Strand,
          if σ x = true ∧ τ y = true ∧
             Function.update σ x false = Function.update τ y false then sgn x * sgn y else 0 := by
      simp_rw [hL, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hσx : σ x = true
      · rw [Finset.sum_eq_single (Function.update σ x false)]
        · have hcond1 : Function.update σ x false x = false ∧ σ x = true ∧
              (∀ z, z ≠ x → Function.update σ x false z = σ z) :=
            ⟨by simp, hσx, fun z hz ↦ by simp [hz]⟩
          have hcond2 : (Function.update σ x false y = false ∧ τ y = true ∧
              (∀ z, z ≠ y → Function.update σ x false z = τ z)) ↔
              (τ y = true ∧ Function.update σ x false = Function.update τ y false) := by
            constructor
            · rintro ⟨h1, h2, h3⟩
              refine ⟨h2, funext fun z ↦ ?_⟩
              by_cases hzy : z = y
              · subst hzy; simp [h1]
              · simp [hzy, h3 z hzy]
            · rintro ⟨h2, heq⟩
              exact ⟨by rw [heq]; simp, h2, fun z hzy ↦ by rw [heq]; simp [hzy]⟩
          rw [if_pos hcond1]
          simp only [hσx, true_and, hcond2]
          split_ifs <;> ring
        · intro ρ _ hneρ
          split_ifs with h1 _
          · exfalso; apply hneρ; ext z
            by_cases hzx : z = x
            · subst hzx; simp [h1.1]
            · simp [hzx, h1.2.2 z hzx]
          · ring
          · ring
          · ring
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hσx, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun ρ _ ↦ by simp [hσx]
    have h2 : (∑ ρ, G.signedLower σ ρ * G.signedLower τ ρ) =
        ∑ x : G.Strand, ∑ y : G.Strand,
          if σ x = false ∧ τ y = false ∧
             Function.update σ x true = Function.update τ y true then sgn x * sgn y else 0 := by
      simp_rw [hL, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hσx : σ x = false
      · rw [Finset.sum_eq_single (Function.update σ x true)]
        · have hcond1 : σ x = false ∧ Function.update σ x true x = true ∧
              (∀ z, z ≠ x → σ z = Function.update σ x true z) :=
            ⟨hσx, by simp, fun z hz ↦ by simp [hz]⟩
          have hcond2 : (τ y = false ∧ Function.update σ x true y = true ∧
              (∀ z, z ≠ y → τ z = Function.update σ x true z)) ↔
              (τ y = false ∧ Function.update σ x true = Function.update τ y true) := by
            constructor
            · rintro ⟨h1, h2, h3⟩
              refine ⟨h1, funext fun z ↦ ?_⟩
              by_cases hzy : z = y
              · subst hzy; simp [h2]
              · simp [hzy, (h3 z hzy).symm]
            · rintro ⟨h1, heq⟩
              exact ⟨h1, by rw [heq]; simp, fun z hzy ↦ by rw [heq]; simp [hzy]⟩
          rw [if_pos hcond1]
          simp only [hσx, true_and, hcond2]
          split_ifs <;> ring
        · intro ρ _ hneρ
          split_ifs with h1 _
          · exfalso; apply hneρ; ext z
            by_cases hzx : z = x
            · subst hzx; simp [h1.2.1]
            · simp [hzx, (h1.2.2 z hzx).symm]
          · ring
          · ring
          · ring
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hσx, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun ρ _ ↦ by simp [hσx]
    -- Swap `(x, y)` in `h2` so off-diagonal `(x ≠ y)` terms match `(x, y)` in `h1`!
    rw [h1, h2]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun x y ↦
      if σ x = false ∧ τ y = false ∧ Function.update σ x true = Function.update τ y true
      then sgn x * sgn y else 0)]
    rw [← Finset.sum_sub_distrib]
    have hinner : ∀ x : G.Strand,
        (∑ y : G.Strand,
          ((if σ x = true ∧ τ y = true ∧ Function.update σ x false = Function.update τ y false
            then sgn x * sgn y else 0) -
           (if σ y = false ∧ τ x = false ∧ Function.update σ y true = Function.update τ x true
            then sgn y * sgn x else 0))) =
        if σ = τ then (if σ x = true then (1 : ℝ) else -1) else 0 := by
      intro x
      -- For `y ≠ x`, the two conditions are IDENTICAL (`σ x = true, σ y = false, τ x = false, τ y = true`, equal elsewhere)!
      have hoff : ∀ y : G.Strand, y ≠ x →
          (if σ x = true ∧ τ y = true ∧ Function.update σ x false = Function.update τ y false
           then sgn x * sgn y else 0) -
          (if σ y = false ∧ τ x = false ∧ Function.update σ y true = Function.update τ x true
           then sgn y * sgn x else 0) = 0 := by
        intro y hyx
        have hiff : (σ x = true ∧ τ y = true ∧ Function.update σ x false = Function.update τ y false) ↔
            (σ y = false ∧ τ x = false ∧ Function.update σ y true = Function.update τ x true) := by
          constructor
          · rintro ⟨hσx, hτy, heq⟩
            have hσy : σ y = false := by
              have := congrFun heq y; simp [hyx] at this; exact this
            have hτx : τ x = false := by
              have := congrFun heq x; simp [hyx.symm] at this; exact this
            refine ⟨hσy, hτx, funext fun z ↦ ?_⟩
            by_cases hzy : z = y
            · subst hzy; simp [hyx, hτy]
            · by_cases hzx : z = x
              · subst hzx; simp [hyx.symm, hσx]
              · have := congrFun heq z; simp [hzx, hzy] at this ⊢; exact this
          · rintro ⟨hσy, hτx, heq⟩
            have hσx : σ x = true := by
              have := congrFun heq x; simp [hyx.symm] at this; exact this
            have hτy : τ y = true := by
              have := congrFun heq y; simp [hyx] at this; exact this
            refine ⟨hσx, hτy, funext fun z ↦ ?_⟩
            by_cases hzx : z = x
            · subst hzx; simp [hyx.symm, hτx]
            · by_cases hzy : z = y
              · subst hzy; simp [hyx, hσy]
              · have := congrFun heq z; simp [hzx, hzy] at this ⊢; exact this
        simp only [hiff, mul_comm (sgn y) (sgn x), sub_self]
      rw [Finset.sum_eq_single x]
      · -- `y = x`: `Function.update σ x b = Function.update τ x b` with `σ x = τ x` iff `σ = τ`!
        have hdiag1 : (σ x = true ∧ τ x = true ∧ Function.update σ x false = Function.update τ x false) ↔
            (σ = τ ∧ σ x = true) := by
          constructor
          · rintro ⟨hσ1, hτ1, heq⟩
            refine ⟨funext fun z ↦ ?_, hσ1⟩
            by_cases hzx : z = x; subst hzx; rw [hσ1, hτ1]; have := congrFun heq z; simpa [hzx] using this
          · rintro ⟨rfl, hσ1⟩; exact ⟨hσ1, hσ1, rfl⟩
        have hdiag2 : (σ x = false ∧ τ x = false ∧ Function.update σ x true = Function.update τ x true) ↔
            (σ = τ ∧ σ x = false) := by
          constructor
          · rintro ⟨hσ1, hτ1, heq⟩
            refine ⟨funext fun z ↦ ?_, hσ1⟩
            by_cases hzx : z = x; subst hzx; rw [hσ1, hτ1]; have := congrFun heq z; simpa [hzx] using this
          · rintro ⟨rfl, hσ1⟩; exact ⟨hσ1, hσ1, rfl⟩
        simp only [hdiag1, hdiag2, hsgn2 x]
        by_cases hst : σ = τ
        · subst hst; cases hσx : σ x <;> simp
        · simp [hst]
      · intro y _ hyx; exact hoff y hyx
      · intro h; exact absurd (Finset.mem_univ x) h
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun x _ ↦ hinner x
    simp_rw [Finset.sum_sub_distrib] at hsum ⊢
    rw [hsum]
    by_cases hst : σ = τ
    · subst hst
      simp only [↓reduceIte]
      have hcnt : (∑ x : G.Strand, if σ x = true then (1 : ℝ) else -1) =
          2 * (wt σ : ℝ) - (G.totalStrands : ℝ) := by
        have h1 : ∀ x : G.Strand, (if σ x = true then (1 : ℝ) else -1) =
            (if σ x = true then (2 : ℝ) else 0) - 1 := fun x ↦ by split_ifs <;> ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          Finset.card_univ]
        unfold wt totalStrands; ring
      exact hcnt
    · simp [hst]
  have h1 : dotProduct (G.signedLower *ᵥ v) (G.signedLower *ᵥ v) -
      dotProduct (G.signedRaise *ᵥ v) (G.signedRaise *ᵥ v) =
      dotProduct v ((G.signedRaise * G.signedLower - G.signedLower * G.signedRaise) *ᵥ v) := by
    have ha : dotProduct (G.signedLower *ᵥ v) (G.signedLower *ᵥ v) =
        dotProduct v ((G.signedRaise * G.signedLower) *ᵥ v) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← signedRaise,
        Matrix.mulVec_mulVec, dotProduct_comm]
    have hb : dotProduct (G.signedRaise *ᵥ v) (G.signedRaise *ᵥ v) =
        dotProduct v ((G.signedLower * G.signedRaise) *ᵥ v) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, signedRaise,
        Matrix.transpose_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
    rw [ha, hb, Matrix.sub_mulVec, dotProduct_sub]
  rw [h1, hcomm]
  simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hσ : wt σ = k
  · rw [hσ]; ring
  · rw [hv σ hσ]; ring

/-- **Balanced bipartite valence-bond singlet `Φ_0`:**
When `∑_{side v = false} nStrands v = ∑_{side v = true} nStrands v`, there is a nonzero,
entrywise nonnegative vector `Φ₀` supported on the middle sector `wt = M` such that
`symProj *ᵥ Φ₀` is nonnegative and nonzero, and `signedRaise *ᵥ Φ₀ = 0`! -/
lemma exists_balanced_singlet
    (hbal : (Finset.univ.filter fun x : G.Strand ↦ G.side x.1 = false).card =
      (Finset.univ.filter fun x : G.Strand ↦ G.side x.1 = true).card) :
    let M := (Finset.univ.filter fun x : G.Strand ↦ G.side x.1 = false).card
    G.totalStrands = 2 * M ∧
    ∃ Φ : (G.Strand → Bool) → ℝ,
      (∀ σ, 0 ≤ Φ σ) ∧
      (∃ σ, 0 < Φ σ) ∧
      (∀ σ, wt σ ≠ M → Φ σ = 0) ∧
      G.signedRaise *ᵥ Φ = 0 := by
  intro M
  let A := Finset.univ.filter fun x : G.Strand ↦ G.side x.1 = false
  let B := Finset.univ.filter fun x : G.Strand ↦ G.side x.1 = true
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    have h1 := (Finset.mem_filter.mp hxA).2
    have h2 := (Finset.mem_filter.mp hxB).2
    rw [h1] at h2; cases h2
  have hunion : A ∪ B = Finset.univ := by
    ext x; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases G.side x.1 <;> simp
  have htot : G.totalStrands = 2 * M := by
    unfold totalStrands
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj]
    have hA : A.card = M := rfl
    have hB : B.card = M := hbal.symm
    omega
  -- Pick a bijection `e : A ≃ B` (exists since `A.card = B.card`)!
  have hcard_eq : Fintype.card A = Fintype.card B := by
    simp only [Fintype.card_coe]; exact hbal
  obtain ⟨e⟩ := Fintype.card_eq.mp hcard_eq
  -- Define `Φ σ = 1` if `∀ a : A, σ a.1 ≠ σ (e a).1`, else `0`!
  let Φ : (G.Strand → Bool) → ℝ := fun σ ↦
    if ∀ a : A, σ a.1 ≠ σ (e a).1 then 1 else 0
  have hΦ_nn : ∀ σ, 0 ≤ Φ σ := fun σ ↦ by unfold Φ; split_ifs <;> norm_num
  have hΦ_pos : ∃ σ, 0 < Φ σ := by
    refine ⟨fun x ↦ !(G.side x.1), ?_⟩
    simp only [Φ]
    have hcond : ∀ a : A, (!G.side a.1.1) ≠ (!G.side (e a).1.1) := fun a ↦ by
      have h1 : G.side a.1.1 = false := (Finset.mem_filter.mp a.2).2
      have h2 : G.side (e a).1.1 = true := (Finset.mem_filter.mp (e a).2).2
      simp [h1, h2]
    rw [if_pos hcond]; norm_num
  have hΦ_wt : ∀ σ, wt σ ≠ M → Φ σ = 0 := by
    intro σ hwt
    simp only [Φ, ite_eq_right_iff]
    intro hall
    exfalso; apply hwt
    -- Exactly one of `{a.1, (e a).1}` is `true` for each `a : A`, so `wt σ = A.card = M`!
    unfold wt
    have hsplit : (Finset.univ.filter fun x : G.Strand ↦ σ x = true) =
        (A.filter fun x ↦ σ x = true) ∪ (B.filter fun x ↦ σ x = true) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have hx : x ∈ A ∨ x ∈ B := Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ x)
      tauto
    rw [hsplit, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    -- Map `B.filter (σ = true)` to `A.filter (σ = false)` via `e.symm`!
    have hBcard : (B.filter fun x ↦ σ x = true).card = (A.filter fun x ↦ σ x = false).card := by
      refine Finset.card_bij (fun x hx ↦ (e.symm ⟨x, (Finset.mem_filter.mp hx).1⟩).1) ?_ ?_ ?_
      · intro x hx
        have hxB : x ∈ B := (Finset.mem_filter.mp hx).1
        have hσx : σ x = true := (Finset.mem_filter.mp hx).2
        set a := e.symm ⟨x, hxB⟩
        have hne := hall a
        have hea : (e a).1 = x := by simp [a]
        rw [hea, hσx] at hne
        exact Finset.mem_filter.mpr ⟨a.2, Bool.eq_false_iff.mpr hne⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 : e.symm ⟨x₁, (Finset.mem_filter.mp hx₁).1⟩ = e.symm ⟨x₂, (Finset.mem_filter.mp hx₂).1⟩ :=
          Subtype.ext heq
        exact congrArg Subtype.val (e.symm.injective h1)
      · intro a ha
        have haA : a ∈ A := (Finset.mem_filter.mp ha).1
        have hσa : σ a = false := (Finset.mem_filter.mp ha).2
        set b := e ⟨a, haA⟩
        have hne := hall ⟨a, haA⟩
        rw [hσa] at hne
        refine ⟨b.1, Finset.mem_filter.mpr ⟨b.2, Bool.eq_true_of_not_eq_false (Ne.symm hne)⟩, ?_⟩
        simp [b]
    rw [hBcard]
    have hA_split := Finset.card_filter_add_card_filter_not (s := A) (p := fun x ↦ σ x = true)
    have hneg : (A.filter fun x ↦ ¬ σ x = true) = A.filter fun x ↦ σ x = false := by
      ext x; simp only [Finset.mem_filter, Bool.not_eq_true]
    rw [hneg] at hA_split
    exact hA_split
  -- Now prove `signedRaise *ᵥ Φ = 0`!
  have hraise0 : G.signedRaise *ᵥ Φ = 0 := by
    ext σ
    simp only [signedRaise, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    -- `(signedRaise *ᵥ Φ) σ = ∑ x : G.Strand, if σ x = true then sgn x * Φ (update σ x false) else 0`
    have hsum_eq : (∑ τ : G.Strand → Bool, G.signedLower τ σ * Φ τ) =
        ∑ x : G.Strand, if σ x = true then
          (if G.side x.1 = false then (1 : ℝ) else -1) * Φ (Function.update σ x false) else 0 := by
      unfold signedLower
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hσx : σ x = true
      · rw [Finset.sum_eq_single (Function.update σ x false)]
        · have hc : Function.update σ x false x = false ∧ σ x = true ∧
              (∀ y, y ≠ x → Function.update σ x false y = σ y) :=
            ⟨by simp, hσx, fun y hy ↦ by simp [hy]⟩
          rw [if_pos hc]
          simp only [hσx, ↓reduceIte]
        · intro τ _ hneτ
          by_cases h1 : τ x = false ∧ σ x = true ∧ (∀ y, y ≠ x → τ y = σ y)
          · exfalso; apply hneτ; ext z
            by_cases hzx : z = x
            · subst hzx; simp [h1.1]
            · simp [hzx, h1.2.2 z hzx]
          · simp only [h1, ↓reduceIte, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hσx, ↓reduceIte]
        refine Finset.sum_eq_zero fun τ _ ↦ by simp [hσx]
    rw [hsum_eq]
    -- Pair each `a : A` with `b = e a : B`!
    -- For each `a : A`, `(term a.1 + term b.1)`:
    -- Nonzero ONLY if `σ a.1 = true ∧ σ b.1 = true` AND all other pairs `a' ≠ a` satisfy `σ a'.1 ≠ σ (e a').1`,
    -- in which case `Φ (update σ a.1 false) = 1` (+1) and `Φ (update σ b.1 false) = 1` (-1), CANCELING TO `0`!
    rw [← hunion, Finset.sum_union hdisj]
    -- Use `Finset.sum_coe_sort` directly so subtypes are clean!
    have hsplit_AB :
        (∑ x ∈ A, if σ x = true then
          (if G.side x.1 = false then (1 : ℝ) else -1) * Φ (Function.update σ x false) else 0) +
        (∑ y ∈ B, if σ y = true then
          (if G.side y.1 = false then (1 : ℝ) else -1) * Φ (Function.update σ y false) else 0) =
        ∑ a : A,
          ((if σ a.1 = true then Φ (Function.update σ a.1 false) else 0) -
           (if σ (e a).1 = true then Φ (Function.update σ (e a).1 false) else 0)) := by
      rw [← Finset.sum_coe_sort A, ← Finset.sum_coe_sort B,
        Fintype.sum_equiv e.symm _ (fun a : A ↦
          if σ (e a).1 = true then
            (if G.side (e a).1.1 = false then (1 : ℝ) else -1) * Φ (Function.update σ (e a).1 false)
          else 0) (fun b ↦ by simp)]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have ha_side : G.side a.1.1 = false := (Finset.mem_filter.mp a.2).2
      have hb_side : G.side (e a).1.1 = true := (Finset.mem_filter.mp (e a).2).2
      simp only [ha_side, hb_side, ↓reduceIte, Bool.true_eq_false, one_mul]
      split_ifs <;> ring
    rw [hsplit_AB]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hab_ne : a.1 ≠ (e a).1 := fun h ↦ by
      have h1 := (Finset.mem_filter.mp a.2).2
      have h2 := (Finset.mem_filter.mp (e a).2).2
      rw [h, h2] at h1; cases h1
    cases hσa : σ a.1 <;> cases hσb : σ (e a).1
    · simp
    · -- `σ a.1 = false, σ (e a).1 = true`: then `update σ (e a).1 false` has BOTH `a.1` and `(e a).1` false, so `Φ = 0`!
      simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, neg_eq_zero, Φ]
      have hnot : ¬ ∀ a' : A, Function.update σ (e a).1 false a'.1 ≠
          Function.update σ (e a).1 false (e a').1 := by
        intro hall; have := hall a; simp [hab_ne, hσa] at this
      rw [if_neg hnot]
    · -- `σ a.1 = true, σ (e a).1 = false`: `update σ a.1 false` has BOTH false, so `Φ = 0`!
      simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, Φ]
      have hnot : ¬ ∀ a' : A, Function.update σ a.1 false a'.1 ≠
          Function.update σ a.1 false (e a').1 := by
        intro hall; have := hall a; simp [hab_ne.symm, hσb] at this
      rw [if_neg hnot]
    · -- `σ a.1 = true, σ (e a).1 = true`: both `Φ (update σ a.1 false)` and `Φ (update σ (e a).1 false)` are EQUAL!
      simp only [↓reduceIte]
      have hEq : Φ (Function.update σ a.1 false) = Φ (Function.update σ (e a).1 false) := by
        simp only [Φ]
        congr 1; apply propext
        constructor <;> intro hall a'
        · by_cases ha' : a' = a
          · subst ha'; simp [hab_ne, hσa]
          · have h1 : a'.1 ≠ a.1 := fun h ↦ ha' (Subtype.ext h)
            have h2 : a'.1 ≠ (e a).1 := fun h ↦ Finset.disjoint_left.mp hdisj a'.2 (h ▸ (e a).2)
            have h3 : (e a').1 ≠ a.1 := fun h ↦ Finset.disjoint_right.mp hdisj (e a').2 (h ▸ a.2)
            have h4 : (e a').1 ≠ (e a).1 := fun h ↦ ha' (e.injective (Subtype.ext h))
            have := hall a'; simp [h1, h2, h3, h4] at this ⊢; exact this
        · by_cases ha' : a' = a
          · subst ha'; simp [hab_ne.symm, hσb]
          · have h1 : a'.1 ≠ a.1 := fun h ↦ ha' (Subtype.ext h)
            have h2 : a'.1 ≠ (e a).1 := fun h ↦ Finset.disjoint_left.mp hdisj a'.2 (h ▸ (e a).2)
            have h3 : (e a').1 ≠ a.1 := fun h ↦ Finset.disjoint_right.mp hdisj (e a').2 (h ▸ a.2)
            have h4 : (e a').1 ≠ (e a).1 := fun h ↦ ha' (e.injective (Subtype.ext h))
            have := hall a'; simp [h1, h2, h3, h4] at this ⊢; exact this
      rw [hEq, sub_self]
  exact ⟨htot, Φ, hΦ_nn, hΦ_pos, hΦ_wt, hraise0⟩

/-! ### 8. Main Theorem: `FirstExcitedMult (dickeHPhys) 3` for balanced bipartite Heisenberg graphs -/

/-- Helper: if a real symmetric matrix `H : Matrix κ κ ℝ` has an eigenvalue `E₀` of multiplicity 1
(`∃ v₀` with `H v₀ = E₀ • v₀`, every eigenvector orthogonal to `v₀` has eigenvalue `≥ E₁ > E₀`),
and `3` mutually orthogonal nonzero eigenvectors `w₁, w₂, w₃` of eigenvalue `E₁`, then
`FirstExcitedMult hH.eigenvalues 3`! -/
lemma firstExcitedMult_three_of_spectral_witness {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {H : Matrix κ κ ℝ} (hH : H.IsHermitian) {E₀ E₁ : ℝ} (hE01 : E₀ < E₁)
    (hgs : ∃! i₀ : κ, hH.eigenvalues i₀ < E₁)
    (hE0_at : ∀ i₀ : κ, hH.eigenvalues i₀ < E₁ → hH.eigenvalues i₀ = E₀)
    (hE1_three : 3 ≤ (Finset.univ.filter fun i : κ ↦ hH.eigenvalues i = E₁).card) :
    FirstExcitedMult hH.eigenvalues 3 := by
  obtain ⟨i₀, hi₀_lt, hi₀_uniq⟩ := hgs
  have hi₀_eq : hH.eigenvalues i₀ = E₀ := hE0_at i₀ hi₀_lt
  have hge_E1 : ∀ j : κ, j ≠ i₀ → E₁ ≤ hH.eigenvalues j := by
    intro j hj
    by_contra hlt; push Not at hlt
    exact hj (hi₀_uniq j hlt)
  obtain ⟨T, hT_sub, hT_card⟩ :=
    Finset.exists_subset_card_eq hE1_three
  have hi₀_not : i₀ ∉ T := by
    intro hmem
    have h1 := (Finset.mem_filter.mp (hT_sub hmem)).2
    linarith
  refine ⟨i₀, fun j hj ↦ lt_of_lt_of_le (hi₀_eq ▸ hE01) (hge_E1 j hj), T, hT_card, hi₀_not, ?_⟩
  intro j hj k hk
  have hj_eq : hH.eigenvalues j = E₁ := (Finset.mem_filter.mp (hT_sub hj)).2
  rw [hj_eq]
  exact hge_E1 k hk

/-- Helper: if `w₁, w₂, w₃ : κ → ℝ` are mutually orthogonal nonzero eigenvectors of `H` with
eigenvalue `E`, then `3 ≤ (Finset.univ.filter fun i : κ ↦ hH.eigenvalues i = E).card`! -/
lemma card_eigenspace_ge_three {κ : Type*} [Fintype κ] [DecidableEq κ]
    {H : Matrix κ κ ℝ} (hH : H.IsHermitian) {E : ℝ}
    {w₁ w₂ w₃ : κ → ℝ}
    (h1 : H *ᵥ w₁ = E • w₁) (h2 : H *ᵥ w₂ = E • w₂) (h3 : H *ᵥ w₃ = E • w₃)
    (hn1 : w₁ ≠ 0) (hn2 : w₂ ≠ 0) (hn3 : w₃ ≠ 0)
    (h12 : dotProduct w₁ w₂ = 0) (h13 : dotProduct w₁ w₃ = 0) (h23 : dotProduct w₂ w₃ = 0) :
    3 ≤ (Finset.univ.filter fun i : κ ↦ hH.eigenvalues i = E).card := by
  set S := Finset.univ.filter fun i : κ ↦ hH.eigenvalues i = E
  -- Every `w_a` lies in `span {B i | i ∈ S}` because `⟨B i, w_a⟩ = 0` whenever `λ_i ≠ E`!
  -- Map `w₁, w₂, w₃` into `S → ℝ` by `c w i = ⟨B i, w⟩`; this preserves dot products!
  let c : (κ → ℝ) → (S → ℝ) := fun w i ↦
    ∑ a : κ, (hH.eigenvectorBasis i.1 : EuclideanSpace ℝ κ) a * w a
  have hcomp0 : ∀ (w : κ → ℝ), H *ᵥ w = E • w → ∀ i : κ, hH.eigenvalues i ≠ E →
      ∑ a : κ, (hH.eigenvectorBasis i : EuclideanSpace ℝ κ) a * w a = 0 := by
    intro w hw i hi
    set bi : κ → ℝ := (hH.eigenvectorBasis i).ofLp
    have hHt : Hᵀ = H := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.eq
    have hsym : dotProduct (H *ᵥ bi) w = dotProduct bi (H *ᵥ w) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hHt,
        dotProduct_comm]
    rw [hH.mulVec_eigenvectorBasis i, hw, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul] at hsym
    have h0 : (hH.eigenvalues i - E) * dotProduct bi w = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hi)
  have hdot_c : ∀ (u v : κ → ℝ), H *ᵥ u = E • u → H *ᵥ v = E • v →
      dotProduct (c u) (c v) = dotProduct u v := by
    intro u v hu hv
    -- Parseval polarization in `hH.eigenvectorBasis`!
    have hP := parseval_eigenbasis hH (u + v)
    have hPu := parseval_eigenbasis hH u
    have hPv := parseval_eigenbasis hH v
    have hfull : dotProduct u v = ∑ i : κ,
        (∑ a : κ, (hH.eigenvectorBasis i : EuclideanSpace ℝ κ) a * u a) *
        (∑ a : κ, (hH.eigenvectorBasis i : EuclideanSpace ℝ κ) a * v a) := by
      have h1 : dotProduct (u + v) (u + v) = dotProduct u u + 2 * dotProduct u v + dotProduct v v := by
        simp [dotProduct_add, add_dotProduct, dotProduct_comm v u]; ring
      have h2 : ∑ i : κ, (∑ a : κ, (hH.eigenvectorBasis i : EuclideanSpace ℝ κ) a * (u + v) a) ^ 2 =
          (∑ i : κ, (∑ a : κ, (hH.eigenvectorBasis i : EuclideanSpace ℝ κ) a * u a) ^ 2) +
          2 * (∑ i : κ, (∑ a : κ, (hH.eigenvectorBasis i : EuclideanSpace ℝ κ) a * u a) *
            (∑ a : κ, (hH.eigenvectorBasis i : EuclideanSpace ℝ κ) a * v a)) +
          (∑ i : κ, (∑ a : κ, (hH.eigenvectorBasis i : EuclideanSpace ℝ κ) a * v a) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hs : (∑ a : κ, (hH.eigenvectorBasis i : EuclideanSpace ℝ κ) a * (u + v) a) =
            (∑ a : κ, (hH.eigenvectorBasis i : EuclideanSpace ℝ κ) a * u a) +
            (∑ a : κ, (hH.eigenvectorBasis i : EuclideanSpace ℝ κ) a * v a) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ by simp [mul_add]
        rw [hs]; ring
      linarith
    rw [hfull]
    simp only [dotProduct, c]
    rw [Finset.sum_coe_sort S (f := fun i ↦
      (∑ a : κ, (hH.eigenvectorBasis i : EuclideanSpace ℝ κ) a * u a) *
      (∑ a : κ, (hH.eigenvectorBasis i : EuclideanSpace ℝ κ) a * v a))]
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
    have hne : hH.eigenvalues i ≠ E := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [hcomp0 u hu i hne, zero_mul]
  -- `c w₁, c w₂, c w₃` are 3 mutually orthogonal nonzero vectors in `S → ℝ`, so `3 ≤ S.card`!
  have hli : LinearIndependent ℝ ![c w₁, c w₂, c w₃] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hnorm : ∀ (a : Fin 3), dotProduct (![w₁, w₂, w₃] a) (![w₁, w₂, w₃] a) ≠ 0 := by
      intro a
      have hne : ![w₁, w₂, w₃] a ≠ 0 := by fin_cases a <;> assumption
      obtain ⟨x, hx⟩ : ∃ x, (![w₁, w₂, w₃] a) x ≠ 0 := by
        by_contra h; push Not at h; exact hne (funext h)
      have hle := Finset.single_le_sum (f := fun y ↦ (![w₁, w₂, w₃] a) y * (![w₁, w₂, w₃] a) y)
        (fun y _ ↦ mul_self_nonneg _) (Finset.mem_univ x)
      have hpos : 0 < (![w₁, w₂, w₃] a) x * (![w₁, w₂, w₃] a) x := mul_self_pos.mpr hx
      unfold dotProduct; linarith
    intro a
    have hdot0 : dotProduct (c (![w₁, w₂, w₃] a)) (∑ b : Fin 3, g b • ![c w₁, c w₂, c w₃] b) = 0 := by
      rw [hg, dotProduct_zero]
    rw [dotProduct_sum] at hdot0
    simp only [dotProduct_smul, smul_eq_mul] at hdot0
    have hsing : ∀ b : Fin 3, b ≠ a → g b * dotProduct (c (![w₁, w₂, w₃] a)) (![c w₁, c w₂, c w₃] b) = 0 := by
      intro b hba
      fin_cases a <;> fin_cases b <;> simp_all [hdot_c, h1, h2, h3, h12, h13, h23, dotProduct_comm]
    rw [Finset.sum_eq_single a (fun b _ hba ↦ hsing b hba) (fun h ↦ absurd (Finset.mem_univ a) h)] at hdot0
    have hda : dotProduct (c (![w₁, w₂, w₃] a)) (![c w₁, c w₂, c w₃] a) =
        dotProduct (![w₁, w₂, w₃] a) (![w₁, w₂, w₃] a) := by
      fin_cases a
      · exact hdot_c w₁ w₁ h1 h1
      · exact hdot_c w₂ w₂ h2 h2
      · exact hdot_c w₃ w₃ h3 h3
    rw [hda] at hdot0
    exact (mul_eq_zero.mp hdot0).resolve_right (hnorm a)
  have hcard_le := hli.fintype_card_le_finrank
  simpa [Module.finrank_pi, Fintype.card_coe] using hcard_le

/-- **MAIN THEOREM (`Triplet first` ⇒ `FirstExcitedMult 3`).**
For any finite connected bipartite Heisenberg graph `G` with equal total spin on the two
sublattices (`∑_{side v = false} nStrands v = ∑_{side v = true} nStrands v`), the physical
Hamiltonian `dickeHPhys` on the symmetric spin subspace has a unique singlet ground state and
first excited state multiplicity at least `3` (`FirstExcitedMult G.dickeHPhys_isHermitian.eigenvalues 3`)! -/
theorem firstExcitedMult_three_of_balanced
    (hbal : (Finset.univ.filter fun x : G.Strand ↦ G.side x.1 = false).card =
      (Finset.univ.filter fun x : G.Strand ↦ G.side x.1 = true).card) :
    FirstExcitedMult G.dickeHPhys_isHermitian.eigenvalues 3 := by
  rw [G.dickeHPhys_eigenvalues_eq_signed]
  set M := (Finset.univ.filter fun x : G.Strand ↦ G.side x.1 = false).card
  obtain ⟨hN_eq, Φ, hΦ_nn, ⟨σΦ, hΦ_pos⟩, hΦ_wt, hΦ_raise0⟩ := G.exists_balanced_singlet hbal
  -- `1 ≤ M` because `G.has_edge` gives a vertex on sublattice `false` with `nStrands ≥ 1`!
  have hM_pos : 1 ≤ M := by
    obtain ⟨u, v, hJuv⟩ := G.has_edge
    have hside := G.J_bipartite u v hJuv
    have hex_false : ∃ w : V, G.side w = false := by
      cases hu : G.side u
      · exact ⟨u, hu⟩
      · cases hv : G.side v
        · exact ⟨v, hv⟩
        · rw [hu, hv] at hside; exact absurd rfl hside
    obtain ⟨w, hw⟩ := hex_false
    exact Finset.card_pos.mpr ⟨⟨w, ⟨0, G.nStrands_pos w⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
  -- Sector nonemptiness for any `k ≤ 2 * M`
  have hne_sec : ∀ k : ℕ, k ≤ 2 * M → Nonempty (G.StrandSector k) := fun k hk ↦ by
    obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset G.Strand))
      (by simpa [totalStrands, hN_eq] using hk)
    exact ⟨⟨fun x ↦ decide (x ∈ S), by simpa [wt] using hS.2⟩⟩
  haveI : Nonempty (G.StrandSector M) := hne_sec M (by omega)
  haveI : Nonempty (G.StrandSector (M - 1)) := hne_sec (M - 1) (by omega)
  haveI : Nonempty (G.StrandSector (M + 1)) := hne_sec (M + 1) (by omega)
  -- Top kernel eigenvalue `μ k` for every `k ≤ 2 * M`
  let μ : ∀ k : ℕ, k ≤ 2 * M → ℝ := fun k hk ↦
    haveI := hne_sec k hk
    Finset.univ.sup' Finset.univ_nonempty (G.kernelBlock_isHermitian 1 k).eigenvalues
  have hμ_pos : ∀ k hk, 0 < μ k hk := fun k hk ↦ by
    haveI := hne_sec k hk
    exact (perron_top_eigenvector_strict_sign (G.kernelBlock_isHermitian 1 k)
      (fun σ τ ↦ G.strandKernel_pos_of_wt_eq le_rfl (σ.2.trans τ.2.symm))).1
  -- 1. Spin-flip symmetry: `μ (2 * M - k) = μ k`!
  have hμ_flip : ∀ k (hk : k ≤ 2 * M), μ (2 * M - k) (by omega) = μ k hk := by
    intro k hk
    haveI := hne_sec k hk
    haveI := hne_sec (2 * M - k) (by omega)
    let eF : G.StrandSector k ≃ G.StrandSector (2 * M - k) :=
      { toFun := fun σ ↦ ⟨G.flipStrand σ.1, by have := G.wt_flipStrand σ.1; omega⟩
        invFun := fun σ ↦ ⟨G.flipStrand σ.1, by have := G.wt_flipStrand σ.1; omega⟩
        left_inv := fun σ ↦ Subtype.ext (G.flipStrand_invol σ.1)
        right_inv := fun σ ↦ Subtype.ext (G.flipStrand_invol σ.1) }
    have hre : G.kernelBlock 1 (2 * M - k) = Matrix.reindex eF eF (G.kernelBlock 1 k) := by
      ext σ τ
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, kernelBlock, eF, Equiv.coe_fn_symm_mk]
      exact (G.strandKernel_flipStrand 1 _ _).symm
    -- Same eigenvalues as sets via Rayleigh quotient!
    have hle1 : μ k hk ≤ μ (2 * M - k) (by omega) := by
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (G.kernelBlock_isHermitian 1 k).eigenvalues
      set v : G.StrandSector k → ℝ := ((G.kernelBlock_isHermitian 1 k).eigenvectorBasis j₀).ofLp
      let v' : G.StrandSector (2 * M - k) → ℝ := fun σ ↦ v (eF.symm σ)
      have hv_norm : dotProduct v v = 1 := by
        have h1 := congrArg (fun t : ℝ ↦ t ^ 2)
          ((G.kernelBlock_isHermitian 1 k).eigenvectorBasis.orthonormal.1 j₀)
        rw [EuclideanSpace.norm_sq_eq] at h1
        simpa [v, Real.norm_eq_abs, sq_abs, dotProduct, sq] using h1
      have hv'_norm : dotProduct v' v' = 1 := by
        rw [← hv_norm]; exact Fintype.sum_equiv eF.symm _ _ fun _ ↦ rfl
      have hray := rayleigh_le_max (G.kernelBlock_isHermitian 1 (2 * M - k)) v'
      have hdot : dotProduct v' (G.kernelBlock 1 (2 * M - k) *ᵥ v') = μ k hk := by
        rw [hre]
        have h1 : dotProduct v' (Matrix.reindex eF eF (G.kernelBlock 1 k) *ᵥ v') =
            dotProduct v (G.kernelBlock 1 k *ᵥ v) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply, v']
          refine Fintype.sum_equiv eF.symm _ _ fun σ ↦ ?_
          congr 1; exact Fintype.sum_equiv eF.symm _ _ fun _ ↦ rfl
        rw [h1, (G.kernelBlock_isHermitian 1 k).mulVec_eigenvectorBasis j₀, dotProduct_smul,
          smul_eq_mul, hv_norm, mul_one, ← hj₀]
      dsimp only at hray
      rw [hdot, hv'_norm, mul_one] at hray
      exact hray
    have hle2 : μ (2 * M - k) (by omega) ≤ μ k hk := by
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (G.kernelBlock_isHermitian 1 (2 * M - k)).eigenvalues
      set v : G.StrandSector (2 * M - k) → ℝ :=
        ((G.kernelBlock_isHermitian 1 (2 * M - k)).eigenvectorBasis j₀).ofLp
      let v' : G.StrandSector k → ℝ := fun σ ↦ v (eF σ)
      have hv_norm : dotProduct v v = 1 := by
        have h1 := congrArg (fun t : ℝ ↦ t ^ 2)
          ((G.kernelBlock_isHermitian 1 (2 * M - k)).eigenvectorBasis.orthonormal.1 j₀)
        rw [EuclideanSpace.norm_sq_eq] at h1
        simpa [v, Real.norm_eq_abs, sq_abs, dotProduct, sq] using h1
      have hv'_norm : dotProduct v' v' = 1 := by
        rw [← hv_norm]; exact Fintype.sum_equiv eF _ _ fun _ ↦ rfl
      have hray := rayleigh_le_max (G.kernelBlock_isHermitian 1 k) v'
      have hdot : dotProduct v' (G.kernelBlock 1 k *ᵥ v') = μ (2 * M - k) (by omega) := by
        have h1 : dotProduct v' (G.kernelBlock 1 k *ᵥ v') =
            dotProduct v (G.kernelBlock 1 (2 * M - k) *ᵥ v) := by
          rw [hre]
          simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply, v']
          refine Fintype.sum_equiv eF _ _ fun σ ↦ ?_
          congr 1; refine Fintype.sum_equiv eF _ _ fun τ ↦ ?_; simp
        rw [h1, (G.kernelBlock_isHermitian 1 (2 * M - k)).mulVec_eigenvectorBasis j₀,
          dotProduct_smul, smul_eq_mul, hv_norm, mul_one, ← hj₀]
      dsimp only at hray
      rw [hdot, hv'_norm, mul_one] at hray
      exact hray
    exact le_antisymm hle2 hle1
  -- 2. `signedLower` commutes with `strandKernel 1`!
  have hlower_comm_K : G.signedLower * G.strandKernel 1 = G.strandKernel 1 * G.signedLower := by
    let _ : NormedRing (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℝ (Matrix (G.Strand → Bool) (G.Strand → Bool) ℝ) :=
      Matrix.linftyOpNormedAlgebra
    have hcomm_exp : G.signedLower * NormedSpace.exp ((1 : ℝ) • G.strandHPos) =
        NormedSpace.exp ((1 : ℝ) • G.strandHPos) * G.signedLower := by
      have hpow : ∀ m : ℕ, G.signedLower * ((1 : ℝ) • G.strandHPos) ^ m =
          ((1 : ℝ) • G.strandHPos) ^ m * G.signedLower := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', ← Matrix.mul_assoc, one_smul, G.signedLower_comm_strandHPos,
            Matrix.mul_assoc, ← one_smul ℝ G.strandHPos, ih, ← Matrix.mul_assoc, ← pow_succ']
      have hsum := congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) ((1 : ℝ) • G.strandHPos)
      have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) ((1 : ℝ) • G.strandHPos)
      have hhas : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • ((1 : ℝ) • G.strandHPos) ^ n)
          (NormedSpace.exp ((1 : ℝ) • G.strandHPos)) := by
        rw [hsum]; exact hs.hasSum
      have hL : HasSum (fun m : ℕ ↦ G.signedLower * ((m.factorial : ℝ)⁻¹ • ((1 : ℝ) • G.strandHPos) ^ m))
          (G.signedLower * NormedSpace.exp ((1 : ℝ) • G.strandHPos)) :=
        hhas.map (LinearMap.mulLeft ℝ G.signedLower) (continuous_const.mul continuous_id)
      have hR : HasSum (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹ • ((1 : ℝ) • G.strandHPos) ^ m) * G.signedLower)
          (NormedSpace.exp ((1 : ℝ) • G.strandHPos) * G.signedLower) :=
        hhas.map (LinearMap.mulRight ℝ G.signedLower) (continuous_id.mul continuous_const)
      have heq : (fun m : ℕ ↦ G.signedLower * ((m.factorial : ℝ)⁻¹ • ((1 : ℝ) • G.strandHPos) ^ m)) =
          (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹ • ((1 : ℝ) • G.strandHPos) ^ m) * G.signedLower) := by
        funext m; rw [Matrix.mul_smul, Matrix.smul_mul, hpow m]
      rw [heq] at hL; exact hL.unique hR
    unfold strandKernel
    rw [Nat.cast_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, G.signedLower_comm_symProj,
      Matrix.mul_assoc G.symProj G.signedLower, hcomm_exp,
      ← Matrix.mul_assoc G.symProj, Matrix.mul_assoc (G.symProj * _), G.signedLower_comm_symProj,
      ← Matrix.mul_assoc]
  -- 3. `signedLower` maps sector `k` into sector `k - 1`!
  have hlower_wt : ∀ (k : ℕ) (v : (G.Strand → Bool) → ℝ),
      (∀ σ, wt σ ≠ k → v σ = 0) → ∀ σ, wt σ ≠ k - 1 → (G.signedLower *ᵥ v) σ = 0 := by
    intro k v hv σ hσ
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    by_cases hτ : wt τ = k
    · have h0 : G.signedLower σ τ = 0 := by
        unfold signedLower
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hc : σ x = false ∧ τ x = true ∧ (∀ y, y ≠ x → σ y = τ y)
        · exfalso; apply hσ
          have hset : (Finset.univ.filter fun y : G.Strand ↦ τ y = true) =
              insert x (Finset.univ.filter fun y : G.Strand ↦ σ y = true) := by
            ext y
            by_cases hyx : y = x
            · subst hyx; simp [hc.2.1]
            · simp [hyx, hc.2.2 y hyx]
          have hnot : x ∉ Finset.univ.filter fun y : G.Strand ↦ σ y = true := by simp [hc.1]
          have hcard : wt τ = wt σ + 1 := by
            unfold wt; rw [hset, Finset.card_insert_of_notMem hnot]
          omega
        · simp only [hc, ↓reduceIte]
      simp [h0]
    · rw [hv τ hτ, mul_zero]
  -- 4. Monotonicity: `μ k ≤ μ (k - 1)` for all `M < k ≤ 2 * M` (because `signedLower *ᵥ v_k ≠ 0`)!
  have hμ_mono : ∀ k (hk1 : M < k) (hk2 : k ≤ 2 * M), μ k hk2 ≤ μ (k - 1) (by omega) := by
    intro k hk1 hk2
    haveI := hne_sec k hk2
    haveI := hne_sec (k - 1) (by omega)
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (G.kernelBlock_isHermitian 1 k).eigenvalues
    let v : G.StrandSector k → ℝ := ((G.kernelBlock_isHermitian 1 k).eigenvectorBasis j₀).ofLp
    let vFull : (G.Strand → Bool) → ℝ := fun σ ↦ if h : wt σ = k then v ⟨σ, h⟩ else 0
    have hv_norm : dotProduct vFull vFull = 1 := by
      have h1 := congrArg (fun t : ℝ ↦ t ^ 2)
        ((G.kernelBlock_isHermitian 1 k).eigenvectorBasis.orthonormal.1 j₀)
      rw [EuclideanSpace.norm_sq_eq] at h1
      have h2 : dotProduct v v = 1 := by
        simpa [v, Real.norm_eq_abs, sq_abs, dotProduct, sq] using h1
      rw [← h2]; simp only [dotProduct]
      symm
      have hsub : (∑ σ : G.StrandSector k, v σ * v σ) =
          ∑ σ : G.StrandSector k, vFull σ.1 * vFull σ.1 :=
        Finset.sum_congr rfl fun σ _ ↦ by simp only [vFull, σ.2, ↓reduceDIte]
      rw [hsub, ← Finset.sum_subtype (Finset.univ.filter fun σ : G.Strand → Bool ↦ wt σ = k)
        (p := fun σ ↦ wt σ = k) (fun _ ↦ by simp) (f := fun σ ↦ vFull σ * vFull σ)]
      refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ ↦ ?_
      have hne : wt σ ≠ k := fun h ↦ hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp only [vFull, hne, ↓reduceDIte, mul_zero]
    have hv_supp : ∀ σ, wt σ ≠ k → vFull σ = 0 := fun σ h ↦ by simp [vFull, h]
    have hKv : G.strandKernel 1 *ᵥ vFull = μ k hk2 • vFull := by
      ext σ
      by_cases hσ : wt σ = k
      · have h1 := congrFun ((G.kernelBlock_isHermitian 1 k).mulVec_eigenvectorBasis j₀) ⟨σ, hσ⟩
        simp only [vFull, hσ, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, ← hj₀] at h1 ⊢
        rw [← h1]; simp only [Matrix.mulVec, dotProduct, kernelBlock]
        symm
        have hsub : (∑ τ : G.StrandSector k, G.strandKernel 1 σ τ.1 * v τ) =
            ∑ τ : G.StrandSector k, G.strandKernel 1 σ τ.1 * vFull τ.1 :=
          Finset.sum_congr rfl fun τ _ ↦ by simp only [vFull, τ.2, ↓reduceDIte]
        rw [hsub, ← Finset.sum_subtype (Finset.univ.filter fun τ : G.Strand → Bool ↦ wt τ = k)
          (p := fun τ ↦ wt τ = k) (fun _ ↦ by simp) (f := fun τ ↦ G.strandKernel 1 σ τ * vFull τ)]
        refine Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ ↦ ?_
        have hne : wt τ ≠ k := fun h ↦ hτ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp only [vFull, hne, ↓reduceDIte, mul_zero]
      · simp only [vFull, hσ, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, mul_zero]
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun τ _ ↦ ?_
        by_cases hτ : wt τ = k
        · have h0 : G.strandKernel 1 σ τ = 0 := by
            by_contra h; exact hσ ((G.strandKernel_preservesWt 1 σ τ h).trans hτ)
          simp [h0]
        · simp [hτ]
    set wFull := G.signedLower *ᵥ vFull
    have hw_norm_pos : 0 < dotProduct wFull wFull := by
      have hcomm := G.signedLower_norm_sq_sub_signedRaise hv_supp
      have hnn : 0 ≤ dotProduct (G.signedRaise *ᵥ vFull) (G.signedRaise *ᵥ vFull) :=
        Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      have h2M : (G.totalStrands : ℝ) = 2 * (M : ℝ) := by exact_mod_cast hN_eq
      have hpos_coeff : (0 : ℝ) < 2 * (k : ℝ) - (G.totalStrands : ℝ) := by
        rw [h2M]
        have hkM : (M : ℝ) + 1 ≤ k := by exact_mod_cast hk1
        linarith
      rw [hv_norm, mul_one] at hcomm
      linarith
    have hw_supp : ∀ σ, wt σ ≠ k - 1 → wFull σ = 0 := hlower_wt k vFull hv_supp
    have hKw : G.strandKernel 1 *ᵥ wFull = μ k hk2 • wFull := by
      calc G.strandKernel 1 *ᵥ (G.signedLower *ᵥ vFull)
          = (G.strandKernel 1 * G.signedLower) *ᵥ vFull := by rw [Matrix.mulVec_mulVec]
        _ = (G.signedLower * G.strandKernel 1) *ᵥ vFull := by rw [← hlower_comm_K]
        _ = G.signedLower *ᵥ (μ k hk2 • vFull) := by rw [← Matrix.mulVec_mulVec, hKv]
        _ = μ k hk2 • wFull := Matrix.mulVec_smul _ _ _
    let w : G.StrandSector (k - 1) → ℝ := fun σ ↦ wFull σ.1
    have hw_sec_eig : G.kernelBlock 1 (k - 1) *ᵥ w = μ k hk2 • w := by
      ext σ
      have h1 := congrFun hKw σ.1
      simp only [Pi.smul_apply, smul_eq_mul] at h1 ⊢
      rw [← h1]; simp only [Matrix.mulVec, dotProduct, kernelBlock, w]
      rw [← Finset.sum_subtype (Finset.univ.filter fun τ : G.Strand → Bool ↦ wt τ = k - 1)
        (p := fun τ ↦ wt τ = k - 1) (fun _ ↦ by simp) (f := fun τ ↦ G.strandKernel 1 σ.1 τ * wFull τ)]
      refine Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ ↦ ?_
      rw [hw_supp τ (fun h ↦ hτ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)), mul_zero]
    have hw_sec_norm : dotProduct w w = dotProduct wFull wFull := by
      simp only [dotProduct, w]
      rw [← Finset.sum_subtype (Finset.univ.filter fun τ : G.Strand → Bool ↦ wt τ = k - 1)
        (p := fun τ ↦ wt τ = k - 1) (fun _ ↦ by simp) (f := fun τ ↦ wFull τ * wFull τ)]
      refine Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ ↦ ?_
      rw [hw_supp τ (fun h ↦ hτ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)), mul_zero]
    have hray := rayleigh_le_max (G.kernelBlock_isHermitian 1 (k - 1)) w
    dsimp only at hray
    rw [hw_sec_eig, dotProduct_smul, smul_eq_mul, hw_sec_norm] at hray
    exact le_of_mul_le_mul_right hray hw_norm_pos
  -- By induction, `μ k ≤ μ (M + 1)` for every `k ≥ M + 1` (and by spin flip, for every `k ≤ M - 1`)!
  have hμ_congr : ∀ {a b : ℕ} (ha : a ≤ 2 * M) (hb : b ≤ 2 * M), a = b → μ a ha = μ b hb := by
    rintro a _ ha hb rfl; rfl
  have hμ_le_Mp1 : ∀ k (hk : k ≤ 2 * M), k ≠ M → μ k hk ≤ μ (M + 1) (by omega) := by
    have hge : ∀ d : ℕ, ∀ (hk : M + 1 + d ≤ 2 * M), μ (M + 1 + d) hk ≤ μ (M + 1) (by omega) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hk
        have hstep := hμ_mono (M + 1 + (d + 1)) (by omega) hk
        have heq := hμ_congr (a := M + 1 + (d + 1) - 1) (b := M + 1 + d) (by omega) (by omega)
          (by omega)
        exact (hstep.trans_eq heq).trans (ih (by omega))
    intro k hk hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [← hμ_flip k hk]
      have heq := hμ_congr (a := 2 * M - k) (b := M + 1 + (M - 1 - k)) (by omega) (by omega)
        (by omega)
      exact heq.trans_le (hge (M - 1 - k) (by omega))
    · have heq := hμ_congr (a := k) (b := M + 1 + (k - (M + 1))) hk (by omega) (by omega)
      exact heq.trans_le (hge (k - (M + 1)) (by omega))
  -- 5. Strict inequality `μ (M + 1) < μ M` using the balanced singlet `Φ`!
  have hμ_strict : μ (M + 1) (by omega) < μ M (by omega) := by
    have hle : μ (M + 1) (by omega) ≤ μ M (by omega) := by
      have h := hμ_mono (M + 1) (by omega) (by omega)
      simpa using h
    refine lt_of_le_of_ne hle ?_
    intro heq
    -- Get the top eigenvector `v_{M+1}` in sector `M + 1`, lower it to `wFull = signedLower *ᵥ vFull`
    obtain ⟨j₁, _, hj₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (G.kernelBlock_isHermitian 1 (M + 1)).eigenvalues
    let v₁ : G.StrandSector (M + 1) → ℝ :=
      ((G.kernelBlock_isHermitian 1 (M + 1)).eigenvectorBasis j₁).ofLp
    let v₁Full : (G.Strand → Bool) → ℝ := fun σ ↦ if h : wt σ = M + 1 then v₁ ⟨σ, h⟩ else 0
    have hv₁_norm : dotProduct v₁Full v₁Full = 1 := by
      have h1 := congrArg (fun t : ℝ ↦ t ^ 2)
        ((G.kernelBlock_isHermitian 1 (M + 1)).eigenvectorBasis.orthonormal.1 j₁)
      rw [EuclideanSpace.norm_sq_eq] at h1
      have h2 : dotProduct v₁ v₁ = 1 := by
        simpa [v₁, Real.norm_eq_abs, sq_abs, dotProduct, sq] using h1
      rw [← h2]; simp only [dotProduct]
      symm
      have hsub : (∑ σ : G.StrandSector (M + 1), v₁ σ * v₁ σ) =
          ∑ σ : G.StrandSector (M + 1), v₁Full σ.1 * v₁Full σ.1 :=
        Finset.sum_congr rfl fun σ _ ↦ by simp only [v₁Full, σ.2, ↓reduceDIte]
      rw [hsub, ← Finset.sum_subtype (Finset.univ.filter fun σ : G.Strand → Bool ↦ wt σ = M + 1)
        (p := fun σ ↦ wt σ = M + 1) (fun _ ↦ by simp) (f := fun σ ↦ v₁Full σ * v₁Full σ)]
      refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ ↦ ?_
      have hne : wt σ ≠ M + 1 := fun h ↦ hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp only [v₁Full, hne, ↓reduceDIte, mul_zero]
    have hv₁_supp : ∀ σ, wt σ ≠ M + 1 → v₁Full σ = 0 := fun σ h ↦ by simp [v₁Full, h]
    have hKv₁ : G.strandKernel 1 *ᵥ v₁Full = μ (M + 1) (by omega) • v₁Full := by
      ext σ
      by_cases hσ : wt σ = M + 1
      · have h1 := congrFun ((G.kernelBlock_isHermitian 1 (M + 1)).mulVec_eigenvectorBasis j₁) ⟨σ, hσ⟩
        simp only [v₁Full, hσ, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, ← hj₁] at h1 ⊢
        rw [← h1]; simp only [Matrix.mulVec, dotProduct, kernelBlock]
        symm
        have hsub : (∑ τ : G.StrandSector (M + 1), G.strandKernel 1 σ τ.1 * v₁ τ) =
            ∑ τ : G.StrandSector (M + 1), G.strandKernel 1 σ τ.1 * v₁Full τ.1 :=
          Finset.sum_congr rfl fun τ _ ↦ by simp only [v₁Full, τ.2, ↓reduceDIte]
        rw [hsub, ← Finset.sum_subtype (Finset.univ.filter fun τ : G.Strand → Bool ↦ wt τ = M + 1)
          (p := fun τ ↦ wt τ = M + 1) (fun _ ↦ by simp) (f := fun τ ↦ G.strandKernel 1 σ τ * v₁Full τ)]
        refine Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ ↦ ?_
        have hne : wt τ ≠ M + 1 := fun h ↦ hτ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp only [v₁Full, hne, ↓reduceDIte, mul_zero]
      · simp only [v₁Full, hσ, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, mul_zero]
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun τ _ ↦ ?_
        by_cases hτ : wt τ = M + 1
        · have h0 : G.strandKernel 1 σ τ = 0 := by
            by_contra h; exact hσ ((G.strandKernel_preservesWt 1 σ τ h).trans hτ)
          simp [h0]
        · simp [hτ]
    set wFull := G.signedLower *ᵥ v₁Full
    have hw_supp : ∀ σ, wt σ ≠ M → wFull σ = 0 := by
      simpa using hlower_wt (M + 1) v₁Full hv₁_supp
    have hw_norm_pos : 0 < dotProduct wFull wFull := by
      have hcomm := G.signedLower_norm_sq_sub_signedRaise hv₁_supp
      have hnn : 0 ≤ dotProduct (G.signedRaise *ᵥ v₁Full) (G.signedRaise *ᵥ v₁Full) :=
        Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      have h2M : (G.totalStrands : ℝ) = 2 * (M : ℝ) := by exact_mod_cast hN_eq
      rw [h2M, hv₁_norm, mul_one] at hcomm; push_cast at hcomm; linarith
    have hKw : G.strandKernel 1 *ᵥ wFull = μ M (by omega) • wFull := by
      rw [← heq]
      calc G.strandKernel 1 *ᵥ (G.signedLower *ᵥ v₁Full)
          = (G.signedLower * G.strandKernel 1) *ᵥ v₁Full := by rw [Matrix.mulVec_mulVec, ← hlower_comm_K]
        _ = μ (M + 1) (by omega) • wFull := by rw [← Matrix.mulVec_mulVec, hKv₁, Matrix.mulVec_smul]
    let w : G.StrandSector M → ℝ := fun σ ↦ wFull σ.1
    have hw_ne : w ≠ 0 := by
      intro h0
      have hfull0 : wFull = 0 := funext fun σ ↦ by
        by_cases hσ : wt σ = M
        · exact congrFun h0 ⟨σ, hσ⟩
        · exact hw_supp σ hσ
      rw [hfull0, dotProduct_zero] at hw_norm_pos; linarith
    have hw_eig : G.kernelBlock 1 M *ᵥ w = μ M (by omega) • w := by
      ext σ
      have h1 := congrFun hKw σ.1
      simp only [Pi.smul_apply, smul_eq_mul] at h1 ⊢
      rw [← h1]; simp only [Matrix.mulVec, dotProduct, kernelBlock, w]
      rw [← Finset.sum_subtype (Finset.univ.filter fun τ : G.Strand → Bool ↦ wt τ = M)
        (p := fun τ ↦ wt τ = M) (fun _ ↦ by simp) (f := fun τ ↦ G.strandKernel 1 σ.1 τ * wFull τ)]
      refine Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ ↦ ?_
      rw [hw_supp τ (fun h ↦ hτ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)), mul_zero]
    -- By Perron–Frobenius on sector `M`, `w` has STRICT SAME SIGN everywhere!
    have hsign := (perron_top_eigenvector_strict_sign (G.kernelBlock_isHermitian 1 M)
      (fun σ τ ↦ G.strandKernel_pos_of_wt_eq le_rfl (σ.2.trans τ.2.symm))).2 w hw_eig hw_ne
    -- Yet `dotProduct Φ wFull = dotProduct (signedRaise *ᵥ Φ) v₁Full = 0`!
    have hdot0 : dotProduct Φ wFull = 0 := by
      simp only [wFull]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← signedRaise, hΦ_raise0, zero_dotProduct]
    have hσΦ_wt : wt σΦ = M := by
      by_contra hne; linarith [hΦ_wt σΦ hne]
    -- Contradiction since `Φ ≥ 0`, `Φ σΦ > 0`, and `wFull` is strictly one-signed on `wt = M`!
    have hdot_sec : dotProduct Φ wFull = ∑ σ : G.StrandSector M, Φ σ.1 * w σ := by
      simp only [dotProduct, w]
      symm
      rw [← Finset.sum_subtype (Finset.univ.filter fun σ : G.Strand → Bool ↦ wt σ = M)
        (p := fun σ ↦ wt σ = M) (fun _ ↦ by simp) (f := fun σ ↦ Φ σ * wFull σ)]
      refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ ↦ ?_
      rw [hΦ_wt σ (fun h ↦ hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)), zero_mul]
    rw [hdot_sec] at hdot0
    rcases hsign with hp | hn
    · have hle := Finset.single_le_sum (f := fun σ : G.StrandSector M ↦ Φ σ.1 * w σ)
        (fun σ _ ↦ mul_nonneg (hΦ_nn σ.1) (hp σ).le) (Finset.mem_univ ⟨σΦ, hσΦ_wt⟩)
      have hpos0 : 0 < Φ σΦ * w ⟨σΦ, hσΦ_wt⟩ := mul_pos hΦ_pos (hp ⟨σΦ, hσΦ_wt⟩)
      linarith
    · have hle := Finset.single_le_sum (f := fun σ : G.StrandSector M ↦ -(Φ σ.1 * w σ))
        (fun σ _ ↦ by nlinarith [hΦ_nn σ.1, hn σ]) (Finset.mem_univ ⟨σΦ, hσΦ_wt⟩)
      have hsum_neg : ∑ σ : G.StrandSector M, -(Φ σ.1 * w σ) = 0 := by
        rw [Finset.sum_neg_distrib, hdot0, neg_zero]
      have hpos0 : 0 < -(Φ σΦ * w ⟨σΦ, hσΦ_wt⟩) := by nlinarith [hΦ_pos, hn ⟨σΦ, hσΦ_wt⟩]
      linarith
  -- 6. Assemble `E₀ = energyShift - log (μ M)` and `E₁ = energyShift - log (μ (M + 1))`!
  set E₀ : ℝ := G.energyShift - Real.log (μ M (by omega))
  set E₁ : ℝ := G.energyShift - Real.log (μ (M + 1) (by omega))
  have hE01 : E₀ < E₁ := by
    have hlog := Real.log_lt_log (hμ_pos (M + 1) (by omega)) hμ_strict
    linarith
  -- Every eigenvector `u` of `dickeHSigned` has eigenvalue `E`:
  -- Decompose `u` by sector `k = 0 .. 2*M`!
  -- Each sector projection `u_k` satisfies `dickeHSigned *ᵥ u_k = E • u_k`, so `Wᵀ u_k` is an
  -- eigenvector of `kernelBlock 1 k` with eigenvalue `exp (energyShift - E)`!
  have hdicke_preservesWt : ∀ a b : G.Dicke, G.dickeHSigned a b ≠ 0 → G.dickeWt a = G.dickeWt b := by
    intro a b hne
    rw [G.dickeHSigned_eq] at hne
    by_cases hab : a = b
    · rw [hab]
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hab, smul_zero,
        zero_sub, neg_ne_zero] at hne
      unfold dickeHPos at hne
      rw [Matrix.mul_apply] at hne
      obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Matrix.mul_apply] at hσ
      have h1 : (G.dickeIso * G.strandHPos) a σ ≠ 0 := left_ne_zero_of_mul hσ
      have h2 : G.dickeIsoᵀ σ b ≠ 0 := right_ne_zero_of_mul hσ
      rw [Matrix.mul_apply] at h1
      obtain ⟨τ, _, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      have h1a : G.dickeIso a τ ≠ 0 := left_ne_zero_of_mul hτ
      have hH : G.strandHPos τ σ ≠ 0 := right_ne_zero_of_mul hτ
      have ha : G.dickeOf τ = a := by by_contra h; simp [dickeIso, h] at h1a
      have hb : G.dickeOf σ = b := by by_contra h; simp [dickeIso, h] at h2
      rw [← ha, ← hb, ← wt_eq_dickeWt, ← wt_eq_dickeWt]
      exact G.strandHPos_preservesWt τ σ hH
  -- Check that every eigenvalue `E` of `dickeHSigned` satisfies `E = E₀` (unique!) or `E ≥ E₁`!
  set hD := G.dickeHSigned_isHermitian
  -- Build the unique ground eigenvector `u₀` in sector `M` and the 3 orthogonal excited eigenvectors
  -- `u_p` (sector `M + 1`), `u_m` (sector `M - 1`), `u_0_exc` (sector `M`, from `signedLower`)!
  have hbuild_sec_eig : ∀ (k : ℕ) (hk : k ≤ 2 * M),
      ∃ u : G.Dicke → ℝ, u ≠ 0 ∧ (∀ a, G.dickeWt a ≠ k → u a = 0) ∧
        G.dickeHSigned *ᵥ u = (G.energyShift - Real.log (μ k hk)) • u := by
    intro k hk
    haveI := hne_sec k hk
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (G.kernelBlock_isHermitian 1 k).eigenvalues
    let v : G.StrandSector k → ℝ := (G.kernelBlock_isHermitian 1 k).eigenvectorBasis j₀
    have hv_ne : v ≠ 0 := by
      intro h; have h1 := (G.kernelBlock_isHermitian 1 k).eigenvectorBasis.orthonormal.1 j₀
      have h0 : ((G.kernelBlock_isHermitian 1 k).eigenvectorBasis j₀ : EuclideanSpace ℝ _) = 0 := by
        ext x; exact congrFun h x
      rw [h0, norm_zero] at h1; norm_num at h1
    have hv_eig : G.kernelBlock 1 k *ᵥ v = μ k hk • v := by
      simpa [v, ← hj₀] using (G.kernelBlock_isHermitian 1 k).mulVec_eigenvectorBasis j₀
    obtain ⟨hu_sec, hWu, hu_eig⟩ :=
      G.dickeHSigned_mulVec_of_kernelBlock_eig (hμ_pos k hk) hv_eig
    refine ⟨_, ?_, hu_sec, hu_eig⟩
    intro hu0
    rw [hu0, Matrix.mulVec_zero] at hWu
    apply hv_ne; ext σ
    have h1 := congrFun hWu σ.1
    simpa [σ.2] using h1.symm
  -- Build the 3 orthogonal `E₁`-eigenvectors!
  obtain ⟨u_p, hu_p_ne, hu_p_sec, hu_p_eig⟩ := hbuild_sec_eig (M + 1) (by omega)
  obtain ⟨u_m, hu_m_ne, hu_m_sec, hu_m_eig⟩ := hbuild_sec_eig (M - 1) (by omega)
  have hμ_Mm1 : μ (M - 1) (by omega) = μ (M + 1) (by omega) := by
    have h := hμ_flip (M + 1) (by omega)
    have hidx : 2 * M - (M + 1) = M - 1 := by omega
    simpa [hidx] using h
  rw [hμ_Mm1] at hu_m_eig
  -- Lower `Wᵀ u_p` via `signedLower` into sector `M`, then project back to Dicke via `W`!
  let w_p : (G.Strand → Bool) → ℝ := G.dickeIsoᵀ *ᵥ u_p
  have hw_p_supp : ∀ σ, wt σ ≠ M + 1 → w_p σ = 0 := by
    intro σ hσ; simp only [w_p, Matrix.mulVec, dotProduct, Matrix.transpose_apply, dickeIso]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    split_ifs with ha
    · rw [hu_p_sec a (by rw [← ha, ← wt_eq_dickeWt]; exact hσ), mul_zero]
    · simp
  have hw_p_norm : 0 < dotProduct w_p w_p := by
    have hdot : dotProduct w_p w_p = dotProduct u_p u_p := by
      simp only [w_p]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, G.dickeIso_mul_transpose, Matrix.one_mulVec]
    rw [hdot]
    obtain ⟨a₀, ha₀⟩ : ∃ a₀, u_p a₀ ≠ 0 := by
      by_contra h; push Not at h; exact hu_p_ne (funext h)
    have hle := Finset.single_le_sum (f := fun a ↦ u_p a * u_p a)
      (fun a _ ↦ mul_self_nonneg _) (Finset.mem_univ a₀)
    have hpos : 0 < u_p a₀ * u_p a₀ := mul_self_pos.mpr ha₀
    unfold dotProduct; linarith
  have hKw_p : G.strandKernel 1 *ᵥ w_p = μ (M + 1) (by omega) • w_p := by
    have hsec := G.kernelBlock_mulVec_lift_of_dickeHSigned_eig hu_p_sec hu_p_eig
    have hexp_eq : Real.exp (G.energyShift - (G.energyShift - Real.log (μ (M + 1) (by omega)))) =
        μ (M + 1) (by omega) := by
      rw [sub_sub_cancel, Real.exp_log (hμ_pos (M + 1) (by omega))]
    rw [hexp_eq] at hsec
    ext σ
    by_cases hσ : wt σ = M + 1
    · have h1 := congrFun hsec ⟨σ, hσ⟩
      simp only [Pi.smul_apply, smul_eq_mul] at h1 ⊢
      rw [← h1]
      change (∑ τ : G.Strand → Bool, G.strandKernel 1 σ τ * w_p τ) =
        ∑ τ : G.StrandSector (M + 1), G.strandKernel 1 σ τ.1 * w_p τ.1
      symm
      rw [← Finset.sum_subtype (Finset.univ.filter fun τ : G.Strand → Bool ↦ wt τ = M + 1)
        (p := fun τ ↦ wt τ = M + 1) (fun _ ↦ by simp) (f := fun τ ↦ G.strandKernel 1 σ τ * w_p τ)]
      refine Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ ↦ ?_
      rw [hw_p_supp τ (fun h ↦ hτ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)), mul_zero]
    · simp only [hw_p_supp σ hσ, Pi.smul_apply, smul_eq_mul, mul_zero]
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun τ _ ↦ ?_
      by_cases hτ : wt τ = M + 1
      · have h0 : G.strandKernel 1 σ τ = 0 := by
          by_contra h; exact hσ ((G.strandKernel_preservesWt 1 σ τ h).trans hτ)
        simp [h0]
      · rw [hw_p_supp τ hτ, mul_zero]
  let w_0_full : (G.Strand → Bool) → ℝ := G.signedLower *ᵥ w_p
  have hw0_supp : ∀ σ, wt σ ≠ M → w_0_full σ = 0 := by
    simpa using hlower_wt (M + 1) w_p hw_p_supp
  have hw0_norm : 0 < dotProduct w_0_full w_0_full := by
    have hcomm := G.signedLower_norm_sq_sub_signedRaise hw_p_supp
    have hnn : 0 ≤ dotProduct (G.signedRaise *ᵥ w_p) (G.signedRaise *ᵥ w_p) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have h2M : (G.totalStrands : ℝ) = 2 * (M : ℝ) := by exact_mod_cast hN_eq
    rw [h2M] at hcomm; push_cast at hcomm; nlinarith
  have hKw0 : G.strandKernel 1 *ᵥ w_0_full = μ (M + 1) (by omega) • w_0_full := by
    calc G.strandKernel 1 *ᵥ (G.signedLower *ᵥ w_p)
        = (G.signedLower * G.strandKernel 1) *ᵥ w_p := by rw [Matrix.mulVec_mulVec, ← hlower_comm_K]
      _ = μ (M + 1) (by omega) • w_0_full := by rw [← Matrix.mulVec_mulVec, hKw_p, Matrix.mulVec_smul]
  let w_0_sec : G.StrandSector M → ℝ := fun σ ↦ w_0_full σ.1
  have hw0_sec_eig : G.kernelBlock 1 M *ᵥ w_0_sec = μ (M + 1) (by omega) • w_0_sec := by
    ext σ
    have h1 := congrFun hKw0 σ.1
    simp only [Pi.smul_apply, smul_eq_mul] at h1 ⊢
    rw [← h1]; simp only [Matrix.mulVec, dotProduct, kernelBlock, w_0_sec]
    rw [← Finset.sum_subtype (Finset.univ.filter fun τ : G.Strand → Bool ↦ wt τ = M)
      (p := fun τ ↦ wt τ = M) (fun _ ↦ by simp) (f := fun τ ↦ G.strandKernel 1 σ.1 τ * w_0_full τ)]
    refine Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ ↦ ?_
    rw [hw0_supp τ (fun h ↦ hτ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)), mul_zero]
  obtain ⟨hu_0_sec, hWu_0, hu_0_eig⟩ :=
    G.dickeHSigned_mulVec_of_kernelBlock_eig (hμ_pos (M + 1) (by omega)) hw0_sec_eig
  set u_0 : G.Dicke → ℝ := G.dickeIso *ᵥ (fun σ ↦ if h : wt σ = M then w_0_sec ⟨σ, h⟩ else 0)
  have hu_0_ne : u_0 ≠ 0 := by
    intro h0
    rw [h0, Matrix.mulVec_zero] at hWu_0
    have hfull0 : w_0_full = 0 := funext fun σ ↦ by
      by_cases hσ : wt σ = M
      · have := congrFun hWu_0 σ; simpa [hσ, w_0_sec] using this.symm
      · exact hw0_supp σ hσ
    rw [hfull0, dotProduct_zero] at hw0_norm; linarith
  -- Pairwise orthogonality of `u_p` (`M + 1`), `u_0` (`M`), `u_m` (`M - 1`) (disjoint sectors!)
  have horth_sec : ∀ {k₁ k₂ : ℕ} {x y : G.Dicke → ℝ}, k₁ ≠ k₂ →
      (∀ a, G.dickeWt a ≠ k₁ → x a = 0) → (∀ a, G.dickeWt a ≠ k₂ → y a = 0) →
      dotProduct x y = 0 := by
    intro k₁ k₂ x y hne hx hy
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases h1 : G.dickeWt a = k₁
    · rw [hy a (by omega), mul_zero]
    · rw [hx a h1, zero_mul]
  have hE1_three : 3 ≤ (Finset.univ.filter fun i : G.Dicke ↦ hD.eigenvalues i = E₁).card :=
    card_eigenspace_ge_three hD hu_p_eig hu_0_eig hu_m_eig hu_p_ne hu_0_ne hu_m_ne
      (horth_sec (by omega) hu_p_sec hu_0_sec)
      (horth_sec (by omega) hu_p_sec hu_m_sec)
      (horth_sec (by omega) hu_0_sec hu_m_sec)
  -- Finally, show there is a UNIQUE eigenindex `i₀ : G.Dicke` with `hD.eigenvalues i₀ < E₁`,
  -- and it satisfies `hD.eigenvalues i₀ = E₀`!
  -- First show: if `u ≠ 0` is an eigenvector of `dickeHSigned` with `E < E₁`, then:
  --   (a) `u` is supported purely in sector `M`, and
  --   (b) `Wᵀ u` is a `μ M`-eigenvector of `kernelBlock 1 M`, so `E = E₀` and `Wᵀ u` is a scalar
  --       multiple of the unique strictly positive Perron eigenvector!
  have hlt_E1_props : ∀ (u : G.Dicke → ℝ) (E : ℝ),
      u ≠ 0 → G.dickeHSigned *ᵥ u = E • u → E < E₁ →
      E = E₀ ∧ (∀ a, G.dickeWt a ≠ M → u a = 0) ∧
      G.kernelBlock 1 M *ᵥ (fun σ : G.StrandSector M ↦ (G.dickeIsoᵀ *ᵥ u) σ.1) =
        μ M (by omega) • (fun σ : G.StrandSector M ↦ (G.dickeIsoᵀ *ᵥ u) σ.1) := by
    intro u E hu_ne hu_eig hE_lt
    -- For every sector `k ≤ 2 * M`, let `u_k` be the projection of `u` onto `dickeWt = k`!
    have hsec_proj : ∀ k : ℕ,
        let uk : G.Dicke → ℝ := fun a ↦ if G.dickeWt a = k then u a else 0
        G.dickeHSigned *ᵥ uk = E • uk := by
      intro k uk
      ext a
      by_cases ha : G.dickeWt a = k
      · have h1 := congrFun hu_eig a
        simp only [uk, ha, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at h1 ⊢
        rw [← h1]; simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hb : G.dickeWt b = k
        · simp [hb]
        · have h0 : G.dickeHSigned a b = 0 := by
            by_contra h; exact hb ((hdicke_preservesWt a b h).symm.trans ha)
          simp [h0]
      · simp only [uk, ha, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_zero]
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        by_cases hb : G.dickeWt b = k
        · have h0 : G.dickeHSigned a b = 0 := by
            by_contra h; exact ha ((hdicke_preservesWt a b h).trans hb)
          simp [h0]
        · simp [hb]
    -- Every sector `k ≠ M` has `u_k = 0` (else `exp (energyShift - E) ≤ μ k ≤ μ (M + 1)`, so `E ≥ E₁`)!
    have hu_only_M : ∀ a : G.Dicke, G.dickeWt a ≠ M → u a = 0 := by
      intro a ha_ne
      set k := G.dickeWt a
      have hk_le : k ≤ 2 * M := by rw [← hN_eq]; exact G.dickeWt_le_total a
      haveI := hne_sec k hk_le
      let uk : G.Dicke → ℝ := fun b ↦ if G.dickeWt b = k then u b else 0
      by_contra hua
      have huk_ne : uk ≠ 0 := fun h ↦ hua (by simpa [uk, k] using congrFun h a)
      have huk_sec : ∀ b, G.dickeWt b ≠ k → uk b = 0 := fun b hb ↦ by simp [uk, hb]
      have hv_eig := G.kernelBlock_mulVec_lift_of_dickeHSigned_eig huk_sec (hsec_proj k)
      set vk : G.StrandSector k → ℝ := fun σ ↦ (G.dickeIsoᵀ *ᵥ uk) σ.1
      have hvk_norm : dotProduct vk vk = dotProduct uk uk := by
        have h1 : dotProduct (G.dickeIsoᵀ *ᵥ uk) (G.dickeIsoᵀ *ᵥ uk) = dotProduct uk uk := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
            Matrix.mulVec_mulVec, G.dickeIso_mul_transpose, Matrix.one_mulVec]
        rw [← h1]; simp only [dotProduct, vk]
        rw [← Finset.sum_subtype (Finset.univ.filter fun σ : G.Strand → Bool ↦ wt σ = k)
          (p := fun σ ↦ wt σ = k) (fun _ ↦ by simp)
          (f := fun σ ↦ (G.dickeIsoᵀ *ᵥ uk) σ * (G.dickeIsoᵀ *ᵥ uk) σ)]
        refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ ↦ ?_
        have h0 : (G.dickeIsoᵀ *ᵥ uk) σ = 0 := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, dickeIso]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          split_ifs with hb
          · rw [huk_sec b (by rw [← hb, ← wt_eq_dickeWt]; exact fun h ↦ hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)), mul_zero]
          · simp
        simp [h0]
      have huk_pos : 0 < dotProduct uk uk := by
        have hle := Finset.single_le_sum (f := fun b ↦ uk b * uk b)
          (fun b _ ↦ mul_self_nonneg _) (Finset.mem_univ a)
        have hpos : 0 < uk a * uk a := mul_self_pos.mpr (by simpa [uk, k] using hua)
        unfold dotProduct; linarith
      have hray := rayleigh_le_max (G.kernelBlock_isHermitian 1 k) vk
      dsimp only at hray
      rw [hv_eig, dotProduct_smul, smul_eq_mul, hvk_norm] at hray
      have hexp_le : Real.exp (G.energyShift - E) ≤ μ k hk_le := le_of_mul_le_mul_right hray huk_pos
      have hexp_le' : Real.exp (G.energyShift - E) ≤ μ (M + 1) (by omega) :=
        hexp_le.trans (hμ_le_Mp1 k hk_le ha_ne)
      have hlog := Real.log_le_log (Real.exp_pos _) hexp_le'
      rw [Real.log_exp] at hlog
      linarith
    -- Now `u` is supported in sector `M`, so `vM = Wᵀ u` is a nonzero eigenvector of `kernelBlock 1 M`
    -- with eigenvalue `exp (energyShift - E) > μ (M + 1) = √(μ (M - 1) * μ (M + 1))`!
    -- By `kernelBlock_second_le_sqrt_mul`, `exp (energyShift - E)` MUST equal `μ M`!
    have hvM_eig := G.kernelBlock_mulVec_lift_of_dickeHSigned_eig hu_only_M hu_eig
    set vM : G.StrandSector M → ℝ := fun σ ↦ (G.dickeIsoᵀ *ᵥ u) σ.1
    have hvM_ne : vM ≠ 0 := by
      intro h0
      have hW0 : G.dickeIsoᵀ *ᵥ u = 0 := funext fun σ ↦ by
        by_cases hσ : wt σ = M
        · exact congrFun h0 ⟨σ, hσ⟩
        · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, dickeIso]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          split_ifs with hb
          · rw [hu_only_M b (by rw [← hb, ← wt_eq_dickeWt]; exact hσ), mul_zero]
          · simp
      have hu0 : u = 0 := by
        calc u = (G.dickeIso * G.dickeIsoᵀ) *ᵥ u := by rw [G.dickeIso_mul_transpose, Matrix.one_mulVec]
          _ = G.dickeIso *ᵥ (G.dickeIsoᵀ *ᵥ u) := by rw [← Matrix.mulVec_mulVec]
          _ = 0 := by rw [hW0, Matrix.mulVec_zero]
      exact hu_ne hu0
    -- `exp (energyShift - E)` is an eigenvalue of `kernelBlock 1 M`!
    have hmem_eig : ∃ j : G.StrandSector M,
        (G.kernelBlock_isHermitian 1 M).eigenvalues j = Real.exp (G.energyShift - E) := by
      by_contra hnone; push Not at hnone
      set hK := G.kernelBlock_isHermitian 1 M
      have hKt : (G.kernelBlock 1 M)ᵀ = G.kernelBlock 1 M := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hK.eq
      have hcomp0 : ∀ j : G.StrandSector M,
          ∑ σ, (hK.eigenvectorBasis j : EuclideanSpace ℝ _) σ * vM σ = 0 := by
        intro j
        set bj : G.StrandSector M → ℝ := (hK.eigenvectorBasis j).ofLp
        have hsym : dotProduct (G.kernelBlock 1 M *ᵥ bj) vM = dotProduct bj (G.kernelBlock 1 M *ᵥ vM) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hKt,
            dotProduct_comm]
        rw [hK.mulVec_eigenvectorBasis j, hvM_eig, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          smul_eq_mul] at hsym
        have h0 : (hK.eigenvalues j - Real.exp (G.energyShift - E)) * dotProduct bj vM = 0 := by linarith
        exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (hnone j))
      have hnorm0 : dotProduct vM vM = 0 := by
        rw [parseval_eigenbasis hK vM]
        refine Finset.sum_eq_zero fun j _ ↦ by simp [hcomp0 j]
      apply hvM_ne; ext σ
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ ↦ mul_self_nonneg (vM τ))).mp hnorm0 σ
        (Finset.mem_univ σ)
      exact mul_self_eq_zero.mp h
    obtain ⟨j, hj_eq⟩ := hmem_eig
    have hE_eq_mu : Real.exp (G.energyShift - E) = μ M (by omega) := by
      have hle : Real.exp (G.energyShift - E) ≤ μ M (by omega) := by
        rw [← hj_eq]; exact Finset.le_sup' _ (Finset.mem_univ j)
      refine le_antisymm hle ?_
      by_contra hlt; push Not at hlt
      have hj_lt : (G.kernelBlock_isHermitian 1 M).eigenvalues j < μ M (by omega) := by
        rw [hj_eq]; exact hlt
      have hthm1 := G.kernelBlock_second_le_sqrt_mul hM_pos (by omega) j hj_lt
      rw [hj_eq] at hthm1
      have hrhs : Real.sqrt (μ (M - 1) (by omega) * μ (M + 1) (by omega)) = μ (M + 1) (by omega) := by
        rw [hμ_Mm1, Real.sqrt_mul_self (hμ_pos (M + 1) (by omega)).le]
      change Real.exp (G.energyShift - E) ≤ Real.sqrt (μ (M - 1) (by omega) * μ (M + 1) (by omega)) at hthm1
      rw [hrhs] at hthm1
      have hlog := Real.log_le_log (Real.exp_pos _) hthm1
      rw [Real.log_exp] at hlog
      linarith
    have hE_eq : E = E₀ := by
      have := congrArg Real.log hE_eq_mu
      rw [Real.log_exp] at this; linarith
    exact ⟨hE_eq, hu_only_M, by rwa [hE_eq_mu] at hvM_eig⟩
  -- Build the unique ground eigenindex `i₀` (exists since `u_gs` has eigenvalue `E₀ < E₁`!)
  obtain ⟨u_gs, hu_gs_ne, _, hu_gs_eig⟩ := hbuild_sec_eig M (by omega)
  have hex_i0 : ∃ i₀ : G.Dicke, hD.eigenvalues i₀ < E₁ := by
    by_contra hnone; push Not at hnone
    have hcomp0 : ∀ i : G.Dicke,
        ∑ a, (hD.eigenvectorBasis i : EuclideanSpace ℝ _) a * u_gs a = 0 := by
      intro i
      set bi : G.Dicke → ℝ := (hD.eigenvectorBasis i).ofLp
      have hDt : G.dickeHSignedᵀ = G.dickeHSigned := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.eq
      have hsym : dotProduct (G.dickeHSigned *ᵥ bi) u_gs = dotProduct bi (G.dickeHSigned *ᵥ u_gs) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hDt,
          dotProduct_comm]
      rw [hD.mulVec_eigenvectorBasis i, hu_gs_eig, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul] at hsym
      have hne_i : hD.eigenvalues i ≠ E₀ := by linarith [hnone i]
      have h0 : (hD.eigenvalues i - E₀) * dotProduct bi u_gs = 0 := by linarith
      exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne_i)
    have hnorm0 : dotProduct u_gs u_gs = 0 := by
      rw [parseval_eigenbasis hD u_gs]
      refine Finset.sum_eq_zero fun i _ ↦ by simp [hcomp0 i]
    apply hu_gs_ne; ext a
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ mul_self_nonneg (u_gs b))).mp hnorm0 a
      (Finset.mem_univ a)
    exact mul_self_eq_zero.mp h
  obtain ⟨i₀, hi₀⟩ := hex_i0
  have huniq : ∀ i : G.Dicke, hD.eigenvalues i < E₁ → i = i₀ := by
    intro i hi
    by_contra hne
    set bi₀ : G.Dicke → ℝ := (hD.eigenvectorBasis i₀).ofLp
    set bi : G.Dicke → ℝ := (hD.eigenvectorBasis i).ofLp
    have hne₀ : bi₀ ≠ 0 := by
      intro h; have h1 := hD.eigenvectorBasis.orthonormal.1 i₀
      have h0 : (hD.eigenvectorBasis i₀ : EuclideanSpace ℝ _) = 0 := by ext x; exact congrFun h x
      rw [h0, norm_zero] at h1; norm_num at h1
    have hnei : bi ≠ 0 := by
      intro h; have h1 := hD.eigenvectorBasis.orthonormal.1 i
      have h0 : (hD.eigenvectorBasis i : EuclideanSpace ℝ _) = 0 := by ext x; exact congrFun h x
      rw [h0, norm_zero] at h1; norm_num at h1
    obtain ⟨_, hsec0, heig0⟩ := hlt_E1_props bi₀ (hD.eigenvalues i₀) hne₀ (hD.mulVec_eigenvectorBasis i₀) hi₀
    obtain ⟨_, hseci, heigi⟩ := hlt_E1_props bi (hD.eigenvalues i) hnei (hD.mulVec_eigenvectorBasis i) hi
    let v0 : G.StrandSector M → ℝ := fun σ ↦ (G.dickeIsoᵀ *ᵥ bi₀) σ.1
    let vi : G.StrandSector M → ℝ := fun σ ↦ (G.dickeIsoᵀ *ᵥ bi) σ.1
    have hv0_ne : v0 ≠ 0 := by
      intro h0
      have hW0 : G.dickeIsoᵀ *ᵥ bi₀ = 0 := funext fun σ ↦ by
        by_cases hσ : wt σ = M
        · exact congrFun h0 ⟨σ, hσ⟩
        · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, dickeIso]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          split_ifs with hb
          · rw [hsec0 b (by rw [← hb, ← wt_eq_dickeWt]; exact hσ), mul_zero]
          · simp
      apply hne₀
      calc bi₀ = (G.dickeIso * G.dickeIsoᵀ) *ᵥ bi₀ := by rw [G.dickeIso_mul_transpose, Matrix.one_mulVec]
        _ = 0 := by rw [← Matrix.mulVec_mulVec, hW0, Matrix.mulVec_zero]
    have hvi_ne : vi ≠ 0 := by
      intro h0
      have hW0 : G.dickeIsoᵀ *ᵥ bi = 0 := funext fun σ ↦ by
        by_cases hσ : wt σ = M
        · exact congrFun h0 ⟨σ, hσ⟩
        · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, dickeIso]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          split_ifs with hb
          · rw [hseci b (by rw [← hb, ← wt_eq_dickeWt]; exact hσ), mul_zero]
          · simp
      apply hnei
      calc bi = (G.dickeIso * G.dickeIsoᵀ) *ᵥ bi := by rw [G.dickeIso_mul_transpose, Matrix.one_mulVec]
        _ = 0 := by rw [← Matrix.mulVec_mulVec, hW0, Matrix.mulVec_zero]
    have hsign := (perron_top_eigenvector_strict_sign (G.kernelBlock_isHermitian 1 M)
      (fun σ τ ↦ G.strandKernel_pos_of_wt_eq le_rfl (σ.2.trans τ.2.symm))).2
    have horth : dotProduct v0 vi = 0 := by
      have hdot_full : dotProduct (G.dickeIsoᵀ *ᵥ bi₀) (G.dickeIsoᵀ *ᵥ bi) = dotProduct bi₀ bi := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
          Matrix.mulVec_mulVec, G.dickeIso_mul_transpose, Matrix.one_mulVec]
      have hbi_orth : dotProduct bi₀ bi = 0 := by
        let U : Matrix G.Dicke G.Dicke ℝ := (hD.eigenvectorUnitary : Matrix G.Dicke G.Dicke ℝ)
        have hUTU : (Uᵀ * U) i₀ i = (1 : Matrix G.Dicke G.Dicke ℝ) i₀ i := by
          have hU : Uᵀ * U = 1 := by
            simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
              Unitary.coe_star_mul_self hD.eigenvectorUnitary
          rw [hU]
        rw [Matrix.one_apply_ne (Ne.symm hne), Matrix.mul_apply] at hUTU
        simpa [Matrix.transpose_apply, U, bi₀, bi, dotProduct] using hUTU
      rw [← hbi_orth, ← hdot_full]
      simp only [dotProduct, v0, vi]
      rw [← Finset.sum_subtype (Finset.univ.filter fun σ : G.Strand → Bool ↦ wt σ = M)
        (p := fun σ ↦ wt σ = M) (fun _ ↦ by simp)
        (f := fun σ ↦ (G.dickeIsoᵀ *ᵥ bi₀) σ * (G.dickeIsoᵀ *ᵥ bi) σ)]
      refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ ↦ ?_
      have h0 : (G.dickeIsoᵀ *ᵥ bi₀) σ = 0 := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, dickeIso]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        split_ifs with hb
        · rw [hsec0 b (by rw [← hb, ← wt_eq_dickeWt]; exact fun h ↦ hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)), mul_zero]
        · simp
      simp [h0]
    rcases hsign v0 heig0 hv0_ne with h0p | h0n <;> rcases hsign vi heigi hvi_ne with hip | hin
    · have : 0 < dotProduct v0 vi := Finset.sum_pos (fun σ _ ↦ mul_pos (h0p σ) (hip σ)) Finset.univ_nonempty
      linarith
    · have : dotProduct v0 vi < 0 := Finset.sum_neg (fun σ _ ↦ mul_neg_of_pos_of_neg (h0p σ) (hin σ)) Finset.univ_nonempty
      linarith
    · have : dotProduct v0 vi < 0 := Finset.sum_neg (fun σ _ ↦ mul_neg_of_neg_of_pos (h0n σ) (hip σ)) Finset.univ_nonempty
      linarith
    · have : 0 < dotProduct v0 vi := Finset.sum_pos (fun σ _ ↦ mul_pos_of_neg_of_neg (h0n σ) (hin σ)) Finset.univ_nonempty
      linarith
  have hE0_at : ∀ i : G.Dicke, hD.eigenvalues i < E₁ → hD.eigenvalues i = E₀ := by
    intro i hi
    set bi : G.Dicke → ℝ := (hD.eigenvectorBasis i).ofLp
    have hnei : bi ≠ 0 := by
      intro h; have h1 := hD.eigenvectorBasis.orthonormal.1 i
      have h0 : (hD.eigenvectorBasis i : EuclideanSpace ℝ _) = 0 := by ext x; exact congrFun h x
      rw [h0, norm_zero] at h1; norm_num at h1
    exact (hlt_E1_props bi (hD.eigenvalues i) hnei (hD.mulVec_eigenvectorBasis i) hi).1
  haveI : Nonempty G.Dicke := ⟨G.dickeOf (fun _ ↦ false)⟩
  exact firstExcitedMult_three_of_spectral_witness hD hE01 ⟨i₀, hi₀, huniq⟩ hE0_at hE1_three

/-- Lift `FirstExcitedMult` from real symmetric `H : Matrix κ κ ℝ` to its complexification
`H.map Complex.ofReal : Matrix κ κ ℂ`! -/
theorem firstExcitedMult_map_ofReal {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {H : Matrix κ κ ℝ} (hH : H.IsHermitian) {m : ℕ}
    (hmult : FirstExcitedMult hH.eigenvalues m) :
    have hHC : (H.map Complex.ofReal).IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
      exact congrArg Complex.ofReal (hH.apply i j)
    FirstExcitedMult hHC.eigenvalues m := by
  intro hHC
  let U : Matrix κ κ ℂ := fun i j ↦ ((hH.eigenvectorBasis j : EuclideanSpace ℝ κ) i : ℂ)
  have hU_unit : Uᴴ * U = 1 := by
    let UR : Matrix κ κ ℝ := (hH.eigenvectorUnitary : Matrix κ κ ℝ)
    have hUTU : URᵀ * UR = 1 := by
      simpa [UR, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hH.eigenvectorUnitary
    ext i j
    have h1 := congrFun (congrFun hUTU i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, UR] at h1
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Matrix.one_apply]
    simp only [U, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [← Complex.ofReal_sum]
    have h1' : (∑ k : κ, (hH.eigenvectorBasis i : EuclideanSpace ℝ κ) k *
        (hH.eigenvectorBasis j : EuclideanSpace ℝ κ) k) =
        if i = j then (1 : ℝ) else 0 := by
      simpa [Matrix.one_apply] using h1
    rw [h1']
    split_ifs <;> simp
  have hdiag : Uᴴ * H.map Complex.ofReal * U = Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) := by
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.diagonal_apply]
    simp only [U, Complex.star_def, Complex.conj_ofReal]
    have hmv : ∀ k, ∑ l : κ, (H k l : ℂ) * ((hH.eigenvectorBasis j : EuclideanSpace ℝ κ) l : ℂ) =
        (hH.eigenvalues j : ℂ) * ((hH.eigenvectorBasis j : EuclideanSpace ℝ κ) k : ℂ) := by
      intro k
      have h := congrFun (hH.mulVec_eigenvectorBasis j) k
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
      have hC := congrArg Complex.ofReal h
      simpa [Complex.ofReal_sum, Complex.ofReal_mul] using hC
    calc ∑ k : κ, (∑ l : κ, ((hH.eigenvectorBasis i : EuclideanSpace ℝ κ) l : ℂ) * (H l k : ℂ)) *
          ((hH.eigenvectorBasis j : EuclideanSpace ℝ κ) k : ℂ)
        = ∑ l : κ, ((hH.eigenvectorBasis i : EuclideanSpace ℝ κ) l : ℂ) *
            ∑ k : κ, (H l k : ℂ) * ((hH.eigenvectorBasis j : EuclideanSpace ℝ κ) k : ℂ) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ l : κ, ((hH.eigenvectorBasis i : EuclideanSpace ℝ κ) l : ℂ) *
            ((hH.eigenvalues j : ℂ) * ((hH.eigenvectorBasis j : EuclideanSpace ℝ κ) l : ℂ)) := by
          refine Finset.sum_congr rfl fun l _ ↦ by rw [hmv l]
      _ = (hH.eigenvalues j : ℂ) * ∑ l : κ,
            ((hH.eigenvectorBasis i : EuclideanSpace ℝ κ) l : ℂ) *
            ((hH.eigenvectorBasis j : EuclideanSpace ℝ κ) l : ℂ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = (hH.eigenvalues j : ℂ) * (Uᴴ * U) i j := by
          congr 1; rw [Matrix.mul_apply]; simp only [Matrix.conjTranspose_apply]
          simp only [U, Complex.star_def, Complex.conj_ofReal]
      _ = if i = j then (hH.eigenvalues i : ℂ) else 0 := by
          rw [hU_unit, Matrix.one_apply]; split_ifs with h; subst h; simp; simp
  have hD_herm : (Matrix.diagonal (fun i : κ ↦ (hH.eigenvalues i : ℂ))).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have heig_eq : hHC.eigenvalues = hD_herm.eigenvalues := by
    rw [Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff, ← hdiag, Matrix.mul_assoc,
      Matrix.charpoly_mul_comm, Matrix.mul_assoc, mul_eq_one_comm.mp hU_unit, Matrix.mul_one]
  rw [heig_eq]
  have hcp1 : (Matrix.diagonal (fun i : κ ↦ (hH.eigenvalues i : ℂ))).charpoly =
      ∏ i : κ, (Polynomial.X - Polynomial.C (hH.eigenvalues i : ℂ)) :=
    Matrix.charpoly_diagonal _
  have hcp2 : (Matrix.diagonal (fun i : κ ↦ (hH.eigenvalues i : ℂ))).charpoly =
      ∏ i : κ, (Polynomial.X - Polynomial.C (hD_herm.eigenvalues i : ℂ)) :=
    hD_herm.charpoly_eq
  have hroots : (Finset.univ.val.map fun i : κ ↦ (hD_herm.eigenvalues i : ℂ)) =
      Finset.univ.val.map fun i : κ ↦ (hH.eigenvalues i : ℂ) := by
    have hr1 := Polynomial.roots_multiset_prod_X_sub_C
      (Finset.univ.val.map fun i : κ ↦ (hD_herm.eigenvalues i : ℂ))
    have hr2 := Polynomial.roots_multiset_prod_X_sub_C
      (Finset.univ.val.map fun i : κ ↦ (hH.eigenvalues i : ℂ))
    rw [Multiset.map_map] at hr1 hr2
    rw [← hr1, ← hr2]
    congr 1
    change (∏ i : κ, (Polynomial.X - Polynomial.C (hD_herm.eigenvalues i : ℂ))) =
      ∏ i : κ, (Polynomial.X - Polynomial.C (hH.eigenvalues i : ℂ))
    rw [← hcp2, hcp1]
  have hrootsR : (Finset.univ.val.map hD_herm.eigenvalues) = Finset.univ.val.map hH.eigenvalues := by
    have hmap := congrArg (Multiset.map Complex.re) hroots
    simpa [Multiset.map_map, Function.comp_def] using hmap
  -- Equal multisets preserve `FirstExcitedMult` directly!
  have hcount : ∀ r : ℝ,
      (Finset.univ.filter fun i : κ ↦ hD_herm.eigenvalues i = r).card =
      (Finset.univ.filter fun i : κ ↦ hH.eigenvalues i = r).card := by
    intro r
    have h := congrArg (Multiset.count r) hrootsR
    have hcard_eq : ∀ f : κ → ℝ, Multiset.count r (Finset.univ.val.map f) =
        (Finset.univ.filter fun i : κ ↦ f i = r).card := fun f ↦ by
      rw [Multiset.count_map]
      simp only [Finset.card_def, Finset.filter_val]
      congr 1; ext i; simp [eq_comm]
    rw [← hcard_eq, ← hcard_eq, h]
  obtain ⟨i₀, hi₀, T, hTcard, hi₀T, hTmin⟩ := hmult
  -- Unique ground state in `hD_herm.eigenvalues`
  have hc0 : (Finset.univ.filter fun i : κ ↦ hD_herm.eigenvalues i = hH.eigenvalues i₀).card = 1 := by
    rw [hcount]
    have : (Finset.univ.filter fun i : κ ↦ hH.eigenvalues i = hH.eigenvalues i₀) = {i₀} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ by by_contra hne; linarith [hi₀ j hne], fun h ↦ by rw [h]⟩
    rw [this, Finset.card_singleton]
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hc0
  have hj₀_val : hD_herm.eigenvalues j₀ = hH.eigenvalues i₀ := by
    have : j₀ ∈ Finset.univ.filter fun i : κ ↦ hD_herm.eigenvalues i = hH.eigenvalues i₀ := by
      rw [hj₀]; simp
    exact (Finset.mem_filter.mp this).2
  have hval_in : ∀ k : κ, ∃ l : κ, hD_herm.eigenvalues k = hH.eigenvalues l := fun k ↦ by
    have hm : hD_herm.eigenvalues k ∈ Finset.univ.val.map hD_herm.eigenvalues :=
      Multiset.mem_map_of_mem _ (Finset.mem_univ k)
    rw [hrootsR, Multiset.mem_map] at hm
    obtain ⟨l, _, hl⟩ := hm
    exact ⟨l, hl.symm⟩
  have hj₀_min : ∀ k : κ, k ≠ j₀ → hD_herm.eigenvalues j₀ < hD_herm.eigenvalues k := by
    intro k hk
    obtain ⟨l, hl⟩ := hval_in k
    rw [hj₀_val, hl]
    refine hi₀ l ?_
    intro hli
    apply hk
    have hm : k ∈ Finset.univ.filter fun i : κ ↦ hD_herm.eigenvalues i = hH.eigenvalues i₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hl, hli]⟩
    rw [hj₀] at hm; exact Finset.mem_singleton.mp hm
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨j₀, hj₀_min, ∅, rfl, Finset.notMem_empty _, fun j hj ↦ absurd hj (Finset.notMem_empty _)⟩
  · have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨t₀, ht₀⟩ := hTne
    set E₁ := hH.eigenvalues t₀
    have hT_sub : T ⊆ Finset.univ.filter fun i : κ ↦ hH.eigenvalues i = E₁ := by
      intro t ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm ?_ ?_⟩
      · exact hTmin t ht t₀ (fun h ↦ hi₀T (h ▸ ht₀))
      · exact hTmin t₀ ht₀ t (fun h ↦ hi₀T (h ▸ ht))
    have hE1_card : m ≤ (Finset.univ.filter fun i : κ ↦ hD_herm.eigenvalues i = E₁).card := by
      rw [hcount, ← hTcard]; exact Finset.card_le_card hT_sub
    obtain ⟨T', hT'_sub, hT'_card⟩ := Finset.exists_subset_card_eq hE1_card
    have hj₀_not : j₀ ∉ T' := by
      intro hm
      have h1 := (Finset.mem_filter.mp (hT'_sub hm)).2
      have hlt := hi₀ t₀ (fun h ↦ hi₀T (h ▸ ht₀))
      linarith
    refine ⟨j₀, hj₀_min, T', hT'_card, hj₀_not, fun j hj k hk ↦ ?_⟩
    have hj_eq : hD_herm.eigenvalues j = E₁ := (Finset.mem_filter.mp (hT'_sub hj)).2
    obtain ⟨l, hl⟩ := hval_in k
    rw [hj_eq, hl]
    refine hTmin t₀ ht₀ l ?_
    intro hli; apply hk
    have hm : k ∈ Finset.univ.filter fun i : κ ↦ hD_herm.eigenvalues i = hH.eigenvalues i₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hl, hli]⟩
    rw [hj₀] at hm; exact Finset.mem_singleton.mp hm

end BipartiteHeisenbergGraph

end Leaderboard.TripletFirst
