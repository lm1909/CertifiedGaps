/-
Copyright (c) 2026 thermal-mpo-gap contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: thermal-mpo-gap contributors
-/
import CertifiedGaps.Seed.Scheme

/-!
# A trace at one more length from a table of shorter rings

A table of twisted traces `Z_g(n)` at the lengths `n ≤ N - 2` bounds the traces at the next
length `N`, without any computation on the ring of `N` sites. The sector power sums
`M_s(n) = ∑ᵢ xᵢⁿ` of the transfer eigenvalues in sector `s` are known from the table through the
left inverse of the scheme. If every `|xᵢ| ≤ v` in the sector and `f ≥ 0` on `ℝ`, then

  `∑ᵢ xᵢᴺ ≤ ∑ᵢ (xᵢᴺ + (v² - xᵢ²) f(xᵢ))`,

and the right side is the pairing of the polynomial `Xᴺ + (v² - X²) f` with the moments. For
`f = X^(2a) q²` with `q` monic of degree `d` and `2a + 2d + 2 = N` the coefficient of `Xᴺ`
cancels, so only tabulated moments enter (`upperPoly`, `sum_pow_le_of_abs_le`). A polynomial
`h ≥ 0` gives the lower bound `∑ᵢ xᵢᴺ ≥ -∑ᵢ (h - Xᴺ)(xᵢ)` (`neg_le_sum_pow`), and an even power
sum is nonnegative. Interval arithmetic through the scheme's coefficients then bounds each
twisted trace at `N` (`NextLength.traceLo`, `NextLength.traceHi`).

`NextLength.trace_bounds` passes from sector data to the traces themselves by the limit over the
approximation error, as `TableCertificate.purities` does.

The caps `v` are those of the polynomial filters of `CertifiedGaps.PolynomialFilter`, checked
from the same table.
-/

open Finset

namespace Leaderboard

open CertifiedGaps CertifiedGaps.PolynomialFilter

/-! ### One sector -/

/-- The polynomial `Xᴺ + (v² - X²) f`. -/
def upperPoly (v : ℚ) (f : List ℚ) (N : ℕ) : List ℚ :=
  add (List.replicate N 0 ++ [1]) (mul [v * v, 0, -1] f)

theorem eval_upperPoly (v : ℚ) (f : List ℚ) (N : ℕ) (y : ℝ) :
    eval (upperPoly v f N) y = y ^ N + ((v : ℝ) ^ 2 - y ^ 2) * eval f y := by
  rw [upperPoly, eval_add, eval_replicate_append, eval_mul]
  simp only [eval_cons, eval_nil, Rat.cast_mul, Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
  ring

theorem sq_le_sq_of_abs_le {y : ℝ} {v : ℚ} (h : |y| ≤ v) : y ^ 2 ≤ (v : ℝ) ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- **Upper bound on the next power sum.** If `|x i| ≤ v` on `S`, `f ≥ 0` on `ℝ`, and the power
sums obey optional bounds under which `Xᴺ + (v² - X²) f` pairs to at most `B`, then
`∑ᵢ xᵢᴺ ≤ B`. -/
theorem sum_pow_le_of_abs_le {ι : Type*} (S : Finset ι) (x : ι → ℝ) {v : ℚ} {f : List ℚ}
    {N : ℕ} {lo hi : ℕ → Option ℚ} {B : ℚ} (hf : ∀ y, 0 ≤ eval f y)
    (hx : ∀ i ∈ S, |x i| ≤ v) (hM : MomentBounds (fun k ↦ ∑ i ∈ S, x i ^ k) lo hi)
    (hB : pairingBound (upperPoly v f N) lo hi = some B) : ∑ i ∈ S, x i ^ N ≤ B := by
  have h3 := pairing_le_pairingBound _ lo hi _ hB hM
  rw [← sum_eval] at h3
  refine (sum_le_sum fun i hi ↦ ?_).trans h3
  rw [eval_upperPoly]
  have h1 := sq_le_sq_of_abs_le (hx i hi)
  nlinarith [hf (x i), mul_nonneg (sub_nonneg.2 h1) (hf (x i))]

/-- The polynomial `h - Xᴺ`. -/
def lowerPoly (h : List ℚ) (N : ℕ) : List ℚ :=
  add h (smul (-1) (List.replicate N 0 ++ [1]))

theorem eval_lowerPoly (h : List ℚ) (N : ℕ) (y : ℝ) :
    eval (lowerPoly h N) y = eval h y - y ^ N := by
  rw [lowerPoly, eval_add, eval_smul, eval_replicate_append]
  simp only [eval_cons, eval_nil, Rat.cast_neg, Rat.cast_one]
  ring

/-- **Lower bound on the next power sum.** If `h ≥ 0` on `ℝ` and the power sums obey optional
bounds under which `h - Xᴺ` pairs to at most `B`, then `-B ≤ ∑ᵢ xᵢᴺ`. For `h = X^(2a) q²` with
`q` monic of degree `d` and `2a + 2d = N` the coefficient of `Xᴺ` cancels. -/
theorem neg_le_sum_pow {ι : Type*} (S : Finset ι) (x : ι → ℝ) {h : List ℚ}
    {N : ℕ} {lo hi : ℕ → Option ℚ} {B : ℚ} (hh : ∀ y, 0 ≤ eval h y)
    (hM : MomentBounds (fun k ↦ ∑ i ∈ S, x i ^ k) lo hi)
    (hB : pairingBound (lowerPoly h N) lo hi = some B) : -(B : ℝ) ≤ ∑ i ∈ S, x i ^ N := by
  have h3 := pairing_le_pairingBound _ lo hi _ hB hM
  rw [← sum_eval] at h3
  have h4 : ∑ i ∈ S, -(x i ^ N) ≤ ∑ i ∈ S, eval (lowerPoly h N) (x i) := by
    refine sum_le_sum fun i _ ↦ ?_
    rw [eval_lowerPoly]
    linarith [hh (x i)]
  rw [sum_neg_distrib] at h4
  linarith

/-! ### Certificates -/

/-- The rational data that bound the twisted traces at the length `next` from a table at shorter
lengths: per sector a filter `X^(2a) q²` with its cap, the filter `f = X^(2a) q²` of the upper
bound, and optionally the filter `h = X^(2a) q²` of a lower bound. -/
structure NextLength where
  /-- The tabulated twists and their sector content. -/
  scheme : SectorScheme
  /-- The table of bounds on the twisted traces at the shorter lengths. -/
  table : TraceBounds scheme.t
  /-- The length to bound. -/
  next : ℕ
  /-- The filter `X^(2a) q²` that caps each sector, as `(a, q)`. -/
  capFilter : Fin (scheme.m + 1) → ℕ × List ℚ
  /-- The cap of each sector. -/
  cap : Fin (scheme.m + 1) → ℚ
  /-- The filter of the upper bound of each sector, as `(a, q)`. -/
  upper : Fin (scheme.m + 1) → ℕ × List ℚ
  /-- The filter of the lower bound of each sector, as `(a, q)`; without one the lower bound is
  `0` at an even length and absent at an odd one. -/
  lower : Fin (scheme.m + 1) → Option (ℕ × List ℚ)

namespace NextLength

variable (C : NextLength)

/-- The cap of sector `s` follows from its filter and the table. -/
def CapValid (s : Fin (C.scheme.m + 1)) : Prop :=
  CapCheckOpt (filterPoly (C.capFilter s).1 (C.capFilter s).2) (C.cap s)
    (pairingBound (filterPoly (C.capFilter s).1 (C.capFilter s).2) (C.table.loS C.scheme s)
      (C.table.hiS C.scheme s))

instance (s : Fin (C.scheme.m + 1)) : Decidable (C.CapValid s) := by
  unfold CapValid; infer_instance

/-- The rational conditions: the scheme is valid and every sector is capped. -/
def Valid : Prop := C.scheme.Valid ∧ ∀ s, C.CapValid s

instance : Decidable C.Valid := by unfold Valid; infer_instance

/-- The upper bound on the power sum of sector `s` at the length `next`. -/
def hiNext (s : Fin (C.scheme.m + 1)) : Option ℚ :=
  pairingBound (upperPoly (C.cap s) (filterPoly (C.upper s).1 (C.upper s).2) C.next)
    (C.table.loS C.scheme s) (C.table.hiS C.scheme s)

/-- The lower bound on the power sum of sector `s` at the length `next`. -/
def loNext (s : Fin (C.scheme.m + 1)) : Option ℚ :=
  match C.lower s with
  | some g => (pairingBound (lowerPoly (filterPoly g.1 g.2) C.next)
      (C.table.loS C.scheme s) (C.table.hiS C.scheme s)).map Neg.neg
  | none => if C.next % 2 = 0 then some 0 else none

/-- The upper bound on the trace with twist `g` at the length `next`. -/
def traceHi (g : Fin (C.scheme.t + 1)) : Option ℚ :=
  linBound (fun s ↦ (C.scheme.coeff g s : ℚ)) C.loNext C.hiNext

/-- The lower bound on the trace with twist `g` at the length `next`. -/
def traceLo (g : Fin (C.scheme.t + 1)) : Option ℚ :=
  (linBound (fun s ↦ -(C.scheme.coeff g s : ℚ)) C.loNext C.hiNext).map Neg.neg

variable {C}

/-- The sector power sums at the length `next` obey `loNext` and `hiNext`. -/
theorem sector_bounds (hC : C.Valid) {ι : Type*} {sec : Fin (C.scheme.m + 1) → Finset ι}
    {x : ι → ℝ} (h : C.table.Holds (C.scheme.trace sec x)) (s : Fin (C.scheme.m + 1)) (b : ℚ) :
    (C.loNext s = some b → (b : ℝ) ≤ ∑ i ∈ sec s, x i ^ C.next) ∧
      (C.hiNext s = some b → ∑ i ∈ sec s, x i ^ C.next ≤ b) := by
  obtain ⟨hS, hcap⟩ := hC
  have hM := TraceBounds.momentBounds hS h s
  have hx : ∀ i ∈ sec s, |x i| ≤ C.cap s := by
    intro i hi
    obtain ⟨B, hB, hcapB⟩ := CapCheckOpt.exists (hcap s)
    exact (abs_lt_of_filter_bounds (sec s) x (eval_filterPoly_nonneg _ _) hM hB hcapB hi).le
  refine ⟨fun hb ↦ ?_, fun hb ↦ sum_pow_le_of_abs_le (sec s) x (eval_filterPoly_nonneg _ _) hx
    hM hb⟩
  unfold loNext at hb
  rcases hl : C.lower s with _ | g
  · rw [hl] at hb
    simp only at hb
    split_ifs at hb with hpar
    · cases hb
      obtain ⟨k, hk⟩ : ∃ k, C.next = 2 * k := ⟨C.next / 2, by omega⟩
      simp only [Rat.cast_zero, hk, pow_mul]
      exact sum_nonneg fun i _ ↦ by positivity
  · rw [hl] at hb
    obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 hb
    push_cast
    exact neg_le_sum_pow (sec s) x (eval_filterPoly_nonneg _ _) hM hB

/-- **The next length for sector data that obey the table.** -/
theorem sector_trace_bounds (hC : C.Valid) {ι : Type*}
    {sec : Fin (C.scheme.m + 1) → Finset ι} {x : ι → ℝ}
    (h : C.table.Holds (C.scheme.trace sec x)) (g : Fin (C.scheme.t + 1)) (U : ℚ) :
    (C.traceLo g = some U → (U : ℝ) ≤ C.scheme.trace sec x g C.next) ∧
      (C.traceHi g = some U → C.scheme.trace sec x g C.next ≤ U) := by
  have hlo : ∀ s b, C.loNext s = some b → (b : ℝ) ≤ ∑ i ∈ sec s, x i ^ C.next :=
    fun s b ↦ (sector_bounds hC h s b).1
  have hhi : ∀ s b, C.hiNext s = some b → ∑ i ∈ sec s, x i ^ C.next ≤ b :=
    fun s b ↦ (sector_bounds hC h s b).2
  constructor
  · intro hU
    obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 hU
    have := linBound_spec hB hlo hhi
    simp only [SectorScheme.trace]
    simp only [Rat.cast_neg, Rat.cast_intCast, neg_mul, sum_neg_distrib] at this
    push_cast
    linarith
  · intro hU
    have := linBound_spec hU hlo hhi
    simp only [SectorScheme.trace]
    simpa only [Rat.cast_intCast] using this

/-- **The next length from a table.** If the traces `Z g n` have the sector representation at
the lengths of the table and at `next`, and obey the table strictly, then `Z g next` lies
between `traceLo g` and `traceHi g`. -/
theorem trace_bounds (hC : C.Valid) {Z : Fin (C.scheme.t + 1) → ℕ → ℝ}
    (happ : SectorApprox C.scheme Z (C.table.lengths.toFinset ∪ {C.next}))
    (htab : C.table.HoldsStrict Z) (g : Fin (C.scheme.t + 1)) (U : ℚ) :
    (C.traceLo g = some U → (U : ℝ) ≤ Z g C.next) ∧
      (C.traceHi g = some U → Z g C.next ≤ U) := by
  obtain ⟨μ, hμ, hmargin⟩ := C.table.exists_margin C.table.lengths htab
  -- For each small `δ`, the approximating sector data obey the table and hence the bounds.
  have key : ∀ δ, 0 < δ → ∃ y : ℝ, |y - Z g C.next| ≤ δ ∧
      (C.traceLo g = some U → (U : ℝ) ≤ y) ∧ (C.traceHi g = some U → y ≤ U) := by
    intro δ hδ
    obtain ⟨ι, _, sec, x, hx⟩ := happ (min δ μ) (lt_min hδ hμ)
    have htable : C.table.Holds (C.scheme.trace sec x) := by
      intro n hn k b
      have a := abs_le.1 (hx n (mem_union_left _ (List.mem_toFinset.2 hn)) k)
      have hm := hmargin n hn k b
      have := min_le_right δ μ
      exact ⟨fun hb ↦ by linarith [hm.1 hb], fun hb ↦ by linarith [hm.2 hb]⟩
    exact ⟨_, (hx _ (mem_union_right _ (by simp)) g).trans (min_le_left δ μ),
      sector_trace_bounds hC htable g U⟩
  constructor
  · intro hU
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨y, hy, h1, -⟩ := key δ hδ
    have := abs_le.1 hy
    linarith [h1 hU]
  · intro hU
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨y, hy, -, h2⟩ := key δ hδ
    have := abs_le.1 hy
    linarith [h2 hU]

end NextLength

/-! ### Tables from rows -/

/-- The table with one row `(n, fun g ↦ (lo, hi))` per length. -/
def tableOfRows {t : ℕ} (rows : List (ℕ × (Fin (t + 1) → ℚ × ℚ))) : TraceBounds t where
  lengths := rows.map Prod.fst
  lo g n := (rows.find? (·.1 == n)).map fun r ↦ (r.2 g).1
  hi g n := (rows.find? (·.1 == n)).map fun r ↦ (r.2 g).2

/-- A table of rows holds strictly if every row does. -/
theorem holdsStrict_tableOfRows {t : ℕ} {rows : List (ℕ × (Fin (t + 1) → ℚ × ℚ))}
    {Z : Fin (t + 1) → ℕ → ℝ}
    (h : ∀ r ∈ rows, ∀ g, ((r.2 g).1 : ℝ) < Z g r.1 ∧ Z g r.1 < (r.2 g).2) :
    (tableOfRows rows).HoldsStrict Z := by
  intro n _ g b
  have key : ∀ r, rows.find? (·.1 == n) = some r → r ∈ rows ∧ r.1 = n := fun r hr ↦
    ⟨List.mem_of_find?_eq_some hr, by simpa using List.find?_some hr⟩
  constructor
  · intro hb
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨hmem, rfl⟩ := key r hr
    exact (h r hmem g).1
  · intro hb
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨hmem, rfl⟩ := key r hr
    exact (h r hmem g).2

end Leaderboard
