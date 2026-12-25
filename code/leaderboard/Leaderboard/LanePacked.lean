/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import CertifiedGaps.Trace.PackedHorner
import Leaderboard.LanePackedDefs

/-!
# Integer Horner recursions with one packed number per column

`Trace/PackedHorner.lean` stores a row of the matrix of computed columns as one packed number.
Here a whole column is one packed number: lane `k` holds the entry of row `k`, biased by
`B = 2^b`. A matrix whose entries are constant on sets of rows,

  `(D x)_k = ∑_{t ∈ pos} [k ∈ S_t] c_t x_{k ± o_t} - ∑_{t ∈ neg} [k ∈ S_t] c_t x_{k ± o_t}`,

acts on a packed column by one shift, one `&&&` with the mask of `S_t` and one multiplication
per term, so that a Horner step costs a number of kernel steps independent of the number of
rows. The division by `s = 2^S` is one shift and one mask, and one `&&&` test per step checks
that every entry stays in `[-B/2, B/2)`.

The definitions (`Term`, `Cfg`, `Cfg.step`, `Cfg.run`, `sqSum`, `Cfg.colSq`, `Cfg.rowCheck`)
are in `Leaderboard/LanePackedDefs.lean`, which has no imports. This file proves them sound.

## Main definitions

* `ind`: the mask of a set of lanes; `Term.Ok`: the mask of a term is the mask of its set.
* `Cfg.Ok`: the conditions on the data; `Cfg.Sem`: the terms sum to a banded matrix `D`.

## Main results

* `pack_shiftRight_lanes`, `pack_shiftLeft_lanes`, `pack_and_ind`: shifts by whole lanes and
  masks of packed numbers.
* `Term.eval_pack`, `opSum_pack`: the action on packed columns.
* `Cfg.run_spec`: a successful run computes `specCol`.
* `Cfg.colSq_spec`: a successful run returns `∑_k specCol D s ρ cs k ^ 2`.
* `Cfg.ok_of_check`: `Cfg.Ok` from well-formed terms and one `&&&` test of the row sums.
-/

namespace Leaderboard.LanePacked

open Finset CertifiedGaps.Trace CertifiedGaps.Trace.Packed

variable {w d : ℕ}

theorem ite_neg {c : Prop} [Decidable c] {α : Type*} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

theorem ite_pos {c : Prop} [Decidable c] {α : Type*} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

/-! ### Splitting and shifting packed numbers by whole lanes -/

theorem pack_split (f : ℕ → ℕ) (a b : ℕ) :
    pack w (a + b) f = pack w a f + 2 ^ (w * a) * pack w b (fun i ↦ f (i + a)) := by
  simp only [pack, sum_range_add, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [add_comm a i, mul_add, pow_add]
  ring

/-- Lanes that vanish from `a` on can be dropped. -/
theorem pack_ext_zero {f : ℕ → ℕ} {a : ℕ} (h : a ≤ d) (hz : ∀ k, a ≤ k → k < d → f k = 0) :
    pack w d f = pack w a f := by
  refine (sum_subset (range_subset_range.2 h) fun k hk hk' ↦ ?_).symm
  rw [hz k (not_lt.1 fun h' ↦ hk' (mem_range.2 h')) (mem_range.1 hk), zero_mul]

theorem pack_zero : pack w d (fun _ ↦ 0) = 0 := by simp [pack]

theorem pack_mod (hw : 0 < w) {f : ℕ → ℕ} {a b : ℕ} (hf : Canonical w a f) :
    pack w (a + b) f % 2 ^ (w * a) = pack w a f := by
  rw [pack_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pack_lt hw hf)]

theorem pack_div (hw : 0 < w) {f : ℕ → ℕ} {a b : ℕ} (hf : Canonical w a f) :
    pack w (a + b) f >>> (w * a) = pack w b (fun i ↦ f (i + a)) := by
  rw [Nat.shiftRight_eq_div_pow, pack_split, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (pack_lt hw hf), zero_add]

/-- **Right shift by whole lanes.** -/
theorem pack_shiftRight_lanes (hw : 0 < w) {f : ℕ → ℕ} (hf : Canonical w d f) (o : ℕ) :
    pack w d f >>> (w * o) = pack w d (fun k ↦ if k + o < d then f (k + o) else 0) := by
  rcases le_or_gt o d with h | h
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : pack w (o + e) (fun k ↦ if k + o < o + e then f (k + o) else 0) =
        pack w e (fun k ↦ if k + o < o + e then f (k + o) else 0) :=
      pack_ext_zero (by omega) fun k hk _ ↦ ite_neg (by omega)
    rw [pack_div hw fun i hi ↦ hf i (by omega), h1]
    exact pack_congr fun i hi ↦ (ite_pos (by omega)).symm
  · have h1 : pack w d (fun k ↦ if k + o < d then f (k + o) else 0) = 0 := by
      rw [pack_congr (g := fun _ ↦ 0) fun i hi ↦ ite_neg (by omega), pack_zero]
    rw [h1, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (lt_of_lt_of_le (pack_lt hw hf)
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left w h.le)))]

/-- **Left shift by whole lanes.** -/
theorem pack_shiftLeft_lanes (f : ℕ → ℕ) (o : ℕ) :
    pack w d f <<< (w * o) = pack w (o + d) (fun k ↦ if o ≤ k then f (k - o) else 0) := by
  have h0 : pack w o (fun k ↦ if o ≤ k then f (k - o) else 0) = 0 := by
    rw [pack_congr (g := fun _ ↦ 0) fun i hi ↦ ite_neg (by omega), pack_zero]
  rw [Nat.shiftLeft_eq, pack_split, h0, zero_add, mul_comm]
  congr 1
  exact pack_congr fun i _ ↦ by simp

/-! ### Masks of sets of lanes -/

/-- The mask of the lanes `k < d` with `S k`. -/
def ind (w d : ℕ) (S : ℕ → Bool) : ℕ := pack w d (fun k ↦ if S k then 2 ^ w - 1 else 0)

theorem canonical_ind (S : ℕ → Bool) : Canonical w d (fun k ↦ if S k then 2 ^ w - 1 else 0) :=
  fun k _ ↦ by
    dsimp only
    split_ifs
    · exact Nat.sub_lt (Nat.two_pow_pos _) one_pos
    · exact Nat.two_pow_pos _

/-- `&&&` with a mask keeps the lanes of the set. -/
theorem pack_and_ind (hw : 0 < w) {f : ℕ → ℕ} (hf : Canonical w d f) (S : ℕ → Bool) :
    pack w d f &&& ind w d S = pack w d (fun k ↦ if S k then f k else 0) := by
  rw [ind, pack_and hw hf (canonical_ind S)]
  refine pack_congr fun i hi ↦ ?_
  split_ifs
  · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hf i hi)]
  · exact Nat.and_zero _

theorem ind_and (hw : 0 < w) (S T : ℕ → Bool) :
    ind w d S &&& ind w d T = ind w d (fun k ↦ S k && T k) := by
  rw [ind, pack_and_ind hw (canonical_ind S), ind]
  exact pack_congr fun i _ ↦ by cases S i <;> cases T i <;> simp

theorem ind_add {S T : ℕ → Bool} (h : ∀ k < d, ¬ (S k = true ∧ T k = true)) :
    ind w d S + ind w d T = ind w d (fun k ↦ S k || T k) := by
  rw [ind, ind, ← pack_add, ind]
  refine pack_congr fun i hi ↦ ?_
  have := h i hi
  cases hS : S i <;> cases hT : T i <;> simp_all

/-! ### Terms -/

/-- The term applied to the lanes. -/
def Term.val (t : Term) (f : ℕ → ℕ) (k : ℕ) : ℕ := if t.S k then t.c * f (t.nb k) else 0

/-- The mask is the mask of `S`, and the rows of `S` couple to columns below `d`. -/
structure Term.Ok (w d : ℕ) (t : Term) : Prop where
  mask_eq : t.mask = ind w d t.S
  range : ∀ k < d, t.S k = true → (t.up = true → k + t.off < d) ∧ (t.up = false → t.off ≤ k)

theorem Term.Ok.nb_lt {t : Term} (ht : t.Ok w d) {k : ℕ} (hk : k < d) (hS : t.S k = true) :
    t.nb k < d := by
  have := ht.range k hk hS
  unfold Term.nb
  cases h : t.up
  · simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · simpa using this.1 h

/-- **A term acts lane by lane.** -/
theorem Term.eval_pack (hw : 0 < w) {t : Term} (ht : t.Ok w d) {f : ℕ → ℕ}
    (hf : Canonical w d f) : t.eval w (pack w d f) = pack w d (t.val f) := by
  have key : (if t.up then pack w d f >>> (w * t.off) else pack w d f <<< (w * t.off)) &&&
      t.mask = pack w d (fun k ↦ if t.S k then f (t.nb k) else 0) := by
    rw [ht.mask_eq]
    cases hup : t.up
    · -- column `k - off`
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hm : ind w d t.S = ind w (t.off + d) (fun k ↦ decide (k < d) && t.S k) := by
        rw [ind, ind, pack_ext_zero (d := t.off + d) (a := d) (by omega)
          fun k hk _ ↦ by simp [not_lt.2 hk]]
        exact pack_congr fun i hi ↦ by simp [hi]
      have hg : Canonical w (t.off + d) (fun k ↦ if t.off ≤ k then f (k - t.off) else 0) :=
        fun k hk ↦ by
          dsimp only
          split_ifs with h
          · exact hf _ (by omega)
          · exact Nat.two_pow_pos _
      rw [pack_shiftLeft_lanes, hm, pack_and_ind hw hg,
        pack_ext_zero (d := t.off + d) (a := d) (by omega) fun k hk _ ↦ by simp [not_lt.2 hk]]
      refine pack_congr fun i hi ↦ ?_
      simp only [hi, decide_true, Bool.true_and, Term.nb, hup, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hS ho
      · rfl
      · exact absurd ((ht.range i hi hS).2 hup) ho
      · rfl
    · -- column `k + off`
      simp only [↓reduceIte]
      have hg : Canonical w d (fun k ↦ if k + t.off < d then f (k + t.off) else 0) :=
        fun k _ ↦ by
          dsimp only
          split_ifs with h
          · exact hf _ h
          · exact Nat.two_pow_pos _
      rw [pack_shiftRight_lanes hw hf, pack_and_ind hw hg]
      refine pack_congr fun i hi ↦ ?_
      simp only [Term.nb, hup, ↓reduceIte]
      split_ifs with hS ho
      · rfl
      · exact absurd ((ht.range i hi hS).1 hup) ho
      · rfl
  rw [Term.eval, key, ← pack_mul]
  exact pack_congr fun i _ ↦ by simp only [Term.val]; split_ifs <;> simp

/-- The sum of the terms applied to the lanes. -/
def opVal (ts : List Term) (f : ℕ → ℕ) (k : ℕ) : ℕ := (ts.map fun t ↦ t.val f k).sum

theorem opSum_pack (hw : 0 < w) {ts : List Term} (hts : ∀ t ∈ ts, t.Ok w d) {f : ℕ → ℕ}
    (hf : Canonical w d f) : opSum w ts (pack w d f) = pack w d (opVal ts f) := by
  induction ts with
  | nil => rw [show opVal [] f = fun _ ↦ 0 from rfl, pack_zero]; rfl
  | cons t ts ih =>
    have h1 := ih fun t ht ↦ hts t (List.mem_cons_of_mem _ ht)
    simp only [opSum, List.map_cons, List.sum_cons] at h1 ⊢
    rw [h1, Term.eval_pack hw (hts t List.mem_cons_self) hf, ← pack_add]
    exact pack_congr fun i _ ↦ rfl

/-! ### Bounds on the lanes -/

theorem opVal_const (ts : List Term) (c k : ℕ) :
    opVal ts (fun _ ↦ c) k = opVal ts (fun _ ↦ 1) k * c := by
  induction ts with
  | nil => simp [opVal]
  | cons t ts ih =>
    simp only [opVal, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, add_mul]
    congr 1
    simp only [Term.val]
    split_ifs <;> simp

theorem opVal_le {ts : List Term} (hts : ∀ t ∈ ts, t.Ok w d) {f : ℕ → ℕ} {hi : ℕ}
    (hf : ∀ j < d, f j ≤ hi) {k : ℕ} (hk : k < d) :
    opVal ts f k ≤ opVal ts (fun _ ↦ 1) k * hi := by
  induction ts with
  | nil => simp [opVal]
  | cons t ts ih =>
    have h1 := ih fun t ht ↦ hts t (List.mem_cons_of_mem _ ht)
    simp only [opVal, List.map_cons, List.sum_cons] at h1 ⊢
    rw [add_mul]
    refine Nat.add_le_add ?_ h1
    simp only [Term.val]
    split_ifs with hS
    · rw [mul_one]
      exact Nat.mul_le_mul_left _ (hf _ ((hts t List.mem_cons_self).nb_lt hk hS))
    · simp

theorem opVal_ge {ts : List Term} (hts : ∀ t ∈ ts, t.Ok w d) {f : ℕ → ℕ} {lo : ℕ}
    (hf : ∀ j < d, lo ≤ f j) {k : ℕ} (hk : k < d) :
    opVal ts (fun _ ↦ 1) k * lo ≤ opVal ts f k := by
  induction ts with
  | nil => simp [opVal]
  | cons t ts ih =>
    have h1 := ih fun t ht ↦ hts t (List.mem_cons_of_mem _ ht)
    simp only [opVal, List.map_cons, List.sum_cons] at h1 ⊢
    rw [add_mul]
    refine Nat.add_le_add ?_ h1
    simp only [Term.val]
    split_ifs with hS
    · rw [mul_one]
      exact Nat.mul_le_mul_left _ (hf _ ((hts t List.mem_cons_self).nb_lt hk hS))
    · simp

/-- The terms applied to an integer vector. -/
def intVal (ts : List Term) (x : ℕ → ℤ) (k : ℕ) : ℤ :=
  (ts.map fun t ↦ if t.S k then (t.c : ℤ) * x (t.nb k) else 0).sum

/-- The terms on biased lanes: the bias is multiplied by the row sum. -/
theorem opVal_cast {ts : List Term} (hts : ∀ t ∈ ts, t.Ok w d) {f : ℕ → ℕ} {x : ℕ → ℤ} {B : ℕ}
    (hx : ∀ j < d, (f j : ℤ) = x j + B) {k : ℕ} (hk : k < d) :
    (opVal ts f k : ℤ) = intVal ts x k + (opVal ts (fun _ ↦ 1) k : ℕ) * (B : ℤ) := by
  induction ts with
  | nil => simp [opVal, intVal]
  | cons t ts ih =>
    have h1 := ih fun t ht ↦ hts t (List.mem_cons_of_mem _ ht)
    simp only [opVal, intVal, List.map_cons, List.sum_cons, Nat.cast_add] at h1 ⊢
    rw [h1]
    simp only [Term.val]
    split_ifs with hS
    · rw [Nat.cast_mul, hx _ ((hts t List.mem_cons_self).nb_lt hk hS)]
      push_cast
      ring
    · push_cast
      ring

/-! ### The packed recursion of one column -/

namespace Cfg

variable (C : Cfg)

/-- The conditions on the data. -/
structure Ok : Prop where
  hb : 1 ≤ C.b
  hwb : C.S + C.b + 3 ≤ C.w
  pos : ∀ t ∈ C.pos, t.Ok C.w C.d
  neg : ∀ t ∈ C.neg, t.Ok C.w C.d
  row : ∀ k < C.d, opVal C.pos (fun _ ↦ 1) k + opVal C.neg (fun _ ↦ 1) k ≤ 2 ^ (C.S + 1)

/-- The terms are the banded matrix `D`. -/
def Sem (D : Band) : Prop :=
  ∀ (x : ℕ → ℤ) (k : ℕ), k < C.d → D.apply x k = intVal C.pos x k - intVal C.neg x k

/-- `X` is the biased packed vector of `x`, with entries in `[-2^(b-1), 2^(b-1))`. -/
def Inv (X : ℕ) (x : ℕ → ℤ) : Prop :=
  ∃ f : ℕ → ℕ, X = pack C.w C.d f ∧
    (∀ k < C.d, 2 ^ (C.b - 1) ≤ f k ∧ f k < 2 ^ C.b + 2 ^ (C.b - 1)) ∧
    ∀ k < C.d, (f k : ℤ) = x k + (2 ^ C.b : ℕ)

variable {C}

theorem Ok.hw (hC : C.Ok) : 0 < C.w := by have := hC.hwb; omega

theorem Ok.two_half (hC : C.Ok) : 2 ^ C.b = 2 * 2 ^ (C.b - 1) := by
  rw [← pow_succ']
  congr 1
  have := hC.hb
  omega

theorem Ok.bias_lt (hC : C.Ok) : 2 ^ C.b + 2 ^ (C.b - 1) < 2 ^ C.w := by
  have h1 : 2 ^ (C.b + 1) ≤ 2 ^ C.w := Nat.pow_le_pow_right (by norm_num) (by have := hC.hwb; omega)
  have h2 := hC.two_half
  have h3 : 0 < 2 ^ (C.b - 1) := Nat.two_pow_pos _
  rw [pow_succ] at h1
  omega

theorem ones_eq (C : Cfg) : C.ones = repunit C.w C.d := rfl

theorem BV_eq (hC : C.Ok) : C.BV = pack C.w C.d (fun _ ↦ 2 ^ C.b) := by
  rw [pack_const hC.hw]; rfl

theorem K1_eq (hC : C.Ok) : C.K1 = pack C.w C.d
    (fun k ↦ 2 ^ C.S * 2 ^ C.b + opVal C.neg (fun _ ↦ 1) k * 2 ^ C.b) := by
  have hc : Canonical C.w C.d (fun _ ↦ 2 ^ C.b) := fun _ _ ↦
    Nat.pow_lt_pow_right (by norm_num) (by have := hC.hwb; omega)
  rw [K1, BV_eq hC, opSum_pack hC.hw hC.neg hc, ← pack_mul, ← pack_add]
  exact pack_congr fun i _ ↦ by rw [opVal_const]

theorem K2_eq (hC : C.Ok) : C.K2 = pack C.w C.d
    (fun k ↦ opVal C.pos (fun _ ↦ 1) k * 2 ^ C.b) := by
  have hc : Canonical C.w C.d (fun _ ↦ 2 ^ C.b) := fun _ _ ↦
    Nat.pow_lt_pow_right (by norm_num) (by have := hC.hwb; omega)
  rw [K2, BV_eq hC, opSum_pack hC.hw hC.pos hc]
  exact pack_congr fun i _ ↦ by rw [opVal_const]

/-- **One step computes one step of the column recursion.** -/
theorem step_spec {D : Band} (hC : C.Ok) (hD : C.Sem D) {ρ c X Y : ℕ} {x : ℕ → ℤ}
    (hρ : ρ < C.d) (hc : c < 2 ^ C.b) (hinv : C.Inv X x) (hY : C.step ρ X c = some Y) :
    C.Inv Y (specStep D (2 ^ C.S) ρ c x) := by
  obtain ⟨f, rfl, hf, hfx⟩ := hinv
  have hw := hC.hw
  have hwb := hC.hwb
  have hB := hC.two_half
  have hh : 0 < 2 ^ (C.b - 1) := Nat.two_pow_pos _
  have hs : 0 < 2 ^ C.S := Nat.two_pow_pos _
  have hfc : Canonical C.w C.d f := fun k hk ↦ lt_trans (hf k hk).2 hC.bias_lt
  -- the lanes of the positive and of the negative part
  have hP : ∀ k < C.d, opVal C.pos (fun _ ↦ 1) k * 2 ^ (C.b - 1) ≤ opVal C.pos f k ∧
      opVal C.pos f k ≤ opVal C.pos (fun _ ↦ 1) k * (2 ^ C.b + 2 ^ (C.b - 1)) := fun k hk ↦
    ⟨opVal_ge hC.pos (fun j hj ↦ (hf j hj).1) hk, opVal_le hC.pos (fun j hj ↦ (hf j hj).2.le) hk⟩
  have hN : ∀ k < C.d, opVal C.neg f k ≤
      opVal C.neg (fun _ ↦ 1) k * (2 ^ C.b + 2 ^ (C.b - 1)) := fun k hk ↦
    opVal_le hC.neg (fun j hj ↦ (hf j hj).2.le) hk
  have hrow : ∀ k < C.d, (opVal C.pos (fun _ ↦ 1) k + opVal C.neg (fun _ ↦ 1) k) *
      2 ^ (C.b - 1) ≤ 2 * 2 ^ C.S * 2 ^ (C.b - 1) := fun k hk ↦
    Nat.mul_le_mul_right _ (by have := hC.row k hk; rwa [pow_succ, mul_comm] at this)
  -- the difference lane by lane
  have hdom : ∀ k < C.d, opVal C.neg f k + opVal C.pos (fun _ ↦ 1) k * 2 ^ C.b ≤
      opVal C.pos f k + (2 ^ C.S * 2 ^ C.b + opVal C.neg (fun _ ↦ 1) k * 2 ^ C.b) := fun k hk ↦ by
    have h1 := (hP k hk).1
    have h2 := hN k hk
    have h3 := hrow k hk
    rw [hB] at h2 ⊢
    nlinarith
  have h8 : 8 * (2 ^ C.S * 2 ^ (C.b - 1)) < 2 ^ C.w := by
    have : 8 * (2 ^ C.S * 2 ^ (C.b - 1)) = 2 ^ (C.S + (C.b - 1) + 3) := by ring
    rw [this]
    exact Nat.pow_lt_pow_right (by norm_num) (by have := hC.hb; omega)
  have hTlt : ∀ k < C.d, opVal C.pos f k + (2 ^ C.S * 2 ^ C.b +
      opVal C.neg (fun _ ↦ 1) k * 2 ^ C.b) - (opVal C.neg f k +
      opVal C.pos (fun _ ↦ 1) k * 2 ^ C.b) ≤ 2 ^ C.S * (8 * 2 ^ (C.b - 1)) := fun k hk ↦ by
    have h1 := (hP k hk).2
    have h3 := hrow k hk
    refine le_trans (Nat.sub_le _ _) ?_
    rw [hB] at h1 ⊢
    nlinarith
  have hTc : Canonical C.w C.d (fun k ↦ opVal C.pos f k + (2 ^ C.S * 2 ^ C.b +
      opVal C.neg (fun _ ↦ 1) k * 2 ^ C.b) - (opVal C.neg f k +
      opVal C.pos (fun _ ↦ 1) k * 2 ^ C.b)) := fun k hk ↦
    lt_of_le_of_lt (hTlt k hk) (by rw [← mul_assoc, mul_comm (2 ^ C.S), mul_assoc]; exact h8)
  -- the new lanes
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, g = fun k ↦ (opVal C.pos f k + (2 ^ C.S * 2 ^ C.b +
      opVal C.neg (fun _ ↦ 1) k * 2 ^ C.b) - (opVal C.neg f k +
      opVal C.pos (fun _ ↦ 1) k * 2 ^ C.b)) >>> C.S + if k = ρ then c else 0 := ⟨_, rfl⟩
  have hYg : ((((opSum C.w C.pos (pack C.w C.d f) + C.K1) -
      (opSum C.w C.neg (pack C.w C.d f) + C.K2)) >>> C.S) &&& C.low) + c * 2 ^ (C.w * ρ) =
      pack C.w C.d g := by
    rw [opSum_pack hw hC.pos hfc, opSum_pack hw hC.neg hfc, K1_eq hC, K2_eq hC, ← pack_add,
      ← pack_add, ← pack_sub hdom, low, ones_eq, ← pack_const hw,
      pack_shiftRight_and hw hTc (by omega), ← pack_single hρ c, ← pack_add, hg]
  have hglt : ∀ k < C.d, g k < 8 * 2 ^ (C.b - 1) + 2 ^ C.b := fun k hk ↦ by
    rw [hg]
    dsimp only
    rw [Nat.shiftRight_eq_div_pow]
    have h1 := Nat.div_le_of_le_mul (hTlt k hk)
    split_ifs <;> omega
  simp only [step] at hY
  rw [hYg] at hY
  split_ifs at hY with hchk
  obtain rfl := Option.some.inj hY
  have hgc : Canonical C.w C.d (fun k ↦ g k + 2 ^ (C.b - 1)) := fun k hk ↦ by
    have h1 := hglt k hk
    have h2 : 16 * 2 ^ (C.b - 1) ≤ 2 ^ C.w := by
      have : 16 * 2 ^ (C.b - 1) = 2 ^ (C.b - 1 + 4) := by ring
      rw [this]
      exact Nat.pow_le_pow_right (by norm_num) (by have := hC.hb; omega)
    dsimp only
    omega
  rw [half, high, BV, ones_eq, ← pack_const hw, ← pack_const hw, ← pack_const hw,
    ← pack_add] at hchk
  have hmem := lanes_mem_of_and_eq hw (by omega : C.b < C.w) hgc hchk
  refine ⟨g, rfl, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have := hmem k hk
    rw [pow_succ] at this
    omega
  · rw [hg]
    dsimp only
    rw [Nat.shiftRight_eq_div_pow, specStep, hD x k hk]
    have e1 := opVal_cast hC.pos hfx hk
    have e2 := opVal_cast hC.neg hfx hk
    have e3 : ((opVal C.pos f k + (2 ^ C.S * 2 ^ C.b + opVal C.neg (fun _ ↦ 1) k * 2 ^ C.b) -
        (opVal C.neg f k + opVal C.pos (fun _ ↦ 1) k * 2 ^ C.b) : ℕ) : ℤ) =
        intVal C.pos x k - intVal C.neg x k + ((2 ^ C.S : ℕ) : ℤ) * ((2 ^ C.b : ℕ) : ℤ) := by
      rw [Nat.cast_sub (hdom k hk)]
      push_cast at e1 e2 ⊢
      rw [e1, e2]
      ring
    have hs' : ((2 ^ C.S : ℕ) : ℤ) ≠ 0 := by positivity
    rw [Nat.cast_add, Int.natCast_div, e3, Int.add_mul_ediv_left _ _ hs']
    split_ifs <;> push_cast <;> ring

/-- **A successful run computes the column recursion**, biased, lane by lane. -/
theorem run_spec {D : Band} (hC : C.Ok) (hD : C.Sem D) {ρ : ℕ} (hρ : ρ < C.d) :
    ∀ (cs : List ℕ) {X : ℕ}, (∀ c ∈ cs, c < 2 ^ C.b) → C.run ρ cs = some X →
      C.Inv X (specCol D (2 ^ C.S) ρ (cs.map (↑)))
  | [], X, _, h => by
    obtain rfl := Option.some.inj h
    refine ⟨fun _ ↦ 2 ^ C.b, BV_eq hC, fun k _ ↦ ?_, fun k _ ↦ ?_⟩
    · have := hC.two_half
      have : 0 < 2 ^ (C.b - 1) := Nat.two_pow_pos _
      dsimp only
      omega
    · simp [specCol]
  | c :: cs, X, hcs, h => by
    rw [run, Option.bind_eq_some_iff] at h
    obtain ⟨X', hX', hstep⟩ := h
    have ih := run_spec hC hD hρ cs (fun c hc ↦ hcs c (List.mem_cons_of_mem _ hc)) hX'
    have := step_spec hC hD hρ (hcs c List.mem_cons_self) ih hstep
    simpa [specCol] using this

end Cfg

/-! ### The sum of squares -/

theorem sqLane_cast (b v : ℕ) : ((sqLane b v : ℕ) : ℤ) = ((v : ℤ) - (2 ^ b : ℕ)) ^ 2 := by
  unfold sqLane
  split_ifs with h
  · rw [Nat.cast_pow, Nat.cast_sub h]
  · rw [Nat.cast_pow, Nat.cast_sub (not_le.1 h).le]
    ring

theorem sqSum_leaf (b : ℕ) (f : ℕ → ℕ) {e : ℕ} (he : e ≤ 1) :
    (if e = 0 then 0 else sqLane b (pack w e f)) = ∑ k ∈ range e, sqLane b (f k) := by
  interval_cases e <;> simp [pack]

theorem sqSum_pack (hw : 0 < w) (b : ℕ) : ∀ (t e : ℕ) (f : ℕ → ℕ), Canonical w e f → e ≤ 2 ^ t →
    sqSum w b t e (pack w e f) = ∑ k ∈ range e, sqLane b (f k)
  | 0, e, f, _, he => by
    rw [sqSum]
    exact sqSum_leaf b f (by simpa using he)
  | t + 1, e, f, hf, he => by
    rw [sqSum]
    by_cases h1 : e ≤ 1
    · rw [ite_pos h1]
      exact sqSum_leaf b f h1
    · rw [ite_neg h1]
      have hle : e / 2 ≤ e := Nat.div_le_self _ _
      have e0 : pack w e f = pack w (e / 2 + (e - e / 2)) f := by rw [Nat.add_sub_cancel' hle]
      have e1 : pack w e f % 2 ^ (w * (e / 2)) = pack w (e / 2) f := by
        rw [e0]
        exact pack_mod hw fun i hi ↦ hf i (by omega)
      have e2 : pack w e f >>> (w * (e / 2)) = pack w (e - e / 2) (fun i ↦ f (i + e / 2)) := by
        rw [e0]
        exact pack_div hw fun i hi ↦ hf i (by omega)
      rw [pow_succ] at he
      rw [e1, e2, sqSum_pack hw b t _ f (fun i hi ↦ hf i (by omega)) (by omega),
        sqSum_pack hw b t _ _ (fun i hi ↦ hf (i + e / 2) (by omega)) (by omega)]
      conv_rhs => rw [← Nat.add_sub_cancel' hle, sum_range_add]
      congr 1
      exact sum_congr rfl fun i _ ↦ by rw [add_comm]

namespace Cfg

variable {C : Cfg}

/-- **A successful run returns the squared norm of the column recursion.** -/
theorem colSq_spec {D : Band} (hC : C.Ok) (hD : C.Sem D) {t ρ : ℕ} (hρ : ρ < C.d)
    (ht : C.d ≤ 2 ^ t) {cs : List ℕ} (hcs : ∀ c ∈ cs, c < 2 ^ C.b) {v : ℕ}
    (h : C.colSq t ρ cs = some v) :
    (v : ℤ) = ∑ k ∈ range C.d, specCol D (2 ^ C.S) ρ (cs.map (↑)) k ^ 2 := by
  rw [colSq, Option.map_eq_some_iff] at h
  obtain ⟨X, hX, rfl⟩ := h
  obtain ⟨f, rfl, hf, hfx⟩ := run_spec hC hD hρ cs hcs hX
  rw [sqSum_pack hC.hw C.b t C.d f (fun k hk ↦ lt_trans (hf k hk).2 hC.bias_lt) ht,
    Nat.cast_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [sqLane_cast, hfx k (mem_range.1 hk), add_sub_cancel_right]

theorem opVal_one_le (ts : List Term) (k : ℕ) :
    opVal ts (fun _ ↦ 1) k ≤ (ts.map Term.c).sum := by
  induction ts with
  | nil => simp [opVal]
  | cons t ts ih =>
    simp only [opVal, List.map_cons, List.sum_cons] at ih ⊢
    refine Nat.add_le_add ?_ ih
    simp only [Term.val]
    split_ifs <;> simp

/-- **The conditions from the tests**: the masks are those of the sets, the coefficients are
small, and the row test passes. -/
theorem ok_of_check (hb : 1 ≤ C.b) (hwb : C.S + C.b + 3 ≤ C.w)
    (hpos : ∀ t ∈ C.pos, t.Ok C.w C.d) (hneg : ∀ t ∈ C.neg, t.Ok C.w C.d)
    (hsum : (C.pos.map Term.c).sum + (C.neg.map Term.c).sum + 2 ^ (C.S + 1) ≤ 2 ^ C.w)
    (hrow : C.rowCheck = true) : C.Ok := by
  refine ⟨hb, hwb, hpos, hneg, ?_⟩
  have hw : 0 < C.w := by omega
  have h1 : Canonical C.w C.d (fun _ ↦ 1) := fun _ _ ↦ Nat.one_lt_two_pow (by omega)
  have hone : C.ones = pack C.w C.d (fun _ ↦ 1) := by rw [pack_const hw, one_mul]; rfl
  have hc : Canonical C.w C.d (fun k ↦ opVal C.pos (fun _ ↦ 1) k + opVal C.neg (fun _ ↦ 1) k +
      (2 ^ (C.S + 1) - 1)) := fun k _ ↦ by
    have := opVal_one_le C.pos k
    have := opVal_one_le C.neg k
    have : 0 < 2 ^ (C.S + 1) := Nat.two_pow_pos _
    dsimp only
    omega
  have hp : opSum C.w C.pos C.ones = pack C.w C.d (opVal C.pos (fun _ ↦ 1)) := by
    rw [hone, opSum_pack hw hpos h1]
  have hn : opSum C.w C.neg C.ones = pack C.w C.d (opVal C.neg (fun _ ↦ 1)) := by
    rw [hone, opSum_pack hw hneg h1]
  rw [rowCheck, beq_iff_eq, hp, hn, ← pack_add, ones_eq, ← pack_const hw, ← pack_const hw,
    ← pack_const hw, ← pack_add] at hrow
  intro k hk
  have := lanes_mem_of_and_eq hw (by omega : C.S + 1 < C.w) hc hrow k hk
  omega

end Cfg

end Leaderboard.LanePacked
