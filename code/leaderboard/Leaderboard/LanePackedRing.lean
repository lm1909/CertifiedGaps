/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import CertifiedGaps.Heisenberg.ThermalPacked
import Leaderboard.LanePacked

/-!
# The spin-1 ring as a matrix of lane terms

`ringCfg n g` (`Leaderboard/LanePackedDefs.lean`) is, for `3n ≤ 32`, the banded matrix
`ringBand n g` of `Heisenberg/ThermalPacked.lean`: the digit masks are the masks of the digits
(`digMask_eq`),
every term is well formed (`ringCfg_ok`), and the terms sum to the band (`ringCfg_sem_zero`,
`ringCfg_sem_one`).

`specTotal_eq_of_table` (any coefficients below `2^57`) and its instance
`hornerTotal_eq_of_table` then give the integer total `hornerTotal n g` of
`Heisenberg/ThermalTable.lean` from a table of rows `(ρ, ν, v)`: `v` is the squared norm of
column `ρ` returned by the packed recursion, and `ν` the number of words with the
representative `ρ`. The representatives of all words are supplied in pieces (`RepsOk`) and
counted by one equality of packed numbers (`repCheck`, `sum_pow_eq_pack`).
-/

namespace Leaderboard.LanePacked

open Finset CertifiedGaps.Trace CertifiedGaps.Trace.Packed CertifiedGaps.SpinOneHeisenberg
open CertifiedGaps.SpinOneHeisenberg.ThermalPacked

variable {w : ℕ}

/-! ### Digits -/

theorem dig_eq_digit (k j : ℕ) : dig k j = digit k j := rfl

theorem dig_lt (k j : ℕ) : dig k j < 3 := Nat.mod_lt _ (by norm_num)

theorem dig_top {n i t : ℕ} (hi : i < 3 ^ n) (ht : t < 3) : dig (i + t * 3 ^ n) n = t := by
  rw [dig, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hi, zero_add,
    Nat.mod_eq_of_lt ht]

theorem dig_low {n j : ℕ} (hj : j < n) (i t : ℕ) : dig (i + t * 3 ^ n) j = dig i j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = j + 1 + m := ⟨n - j - 1, by omega⟩
  have e : t * 3 ^ (j + 1 + m) = t * 3 ^ m * 3 * 3 ^ j := by ring
  rw [dig, dig, e, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]

/-! ### The masks of the digits -/

theorem pack3 (F : ℕ → ℕ) (n : ℕ) :
    pack w (3 ^ (n + 1)) F = pack w (3 ^ n) F + 2 ^ (w * 3 ^ n) *
      (pack w (3 ^ n) (fun i ↦ F (i + 1 * 3 ^ n)) +
        2 ^ (w * 3 ^ n) * pack w (3 ^ n) (fun i ↦ F (i + 2 * 3 ^ n))) := by
  have h : 3 ^ (n + 1) = 3 ^ n + (3 ^ n + 3 ^ n) := by rw [pow_succ]; omega
  have e1 : (fun i ↦ F (i + 1 * 3 ^ n)) = fun i ↦ F (i + 3 ^ n) := by
    funext i; rw [one_mul]
  have e2 : (fun i ↦ F (i + 2 * 3 ^ n)) = fun i ↦ F (i + 3 ^ n + 3 ^ n) := by
    funext i; rw [two_mul, add_assoc]
  rw [e1, e2, h, pack_split, pack_split]

/-- **The digit masks are the masks of the digits.** -/
theorem digMask_eq (hw : 0 < w) : ∀ (n j v : ℕ), j < n → v < 3 →
    digMask w n j v = ind w (3 ^ n) (fun k ↦ dig k j == v)
  | 0, j, v, hj, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, j, v, hj, hv => by
    rw [digMask, ind, pack3]
    by_cases hjn : j = n
    · subst hjn
      rw [ite_pos rfl, Nat.shiftLeft_eq]
      change ((2 ^ w - 1) * repunit w (3 ^ j)) * _ = _
      rw [← pack_const hw]
      have h0 : pack w (3 ^ j) (fun k ↦ if dig k j == v then 2 ^ w - 1 else 0) =
          pack w (3 ^ j) (fun _ ↦ if 0 = v then 2 ^ w - 1 else 0) :=
        pack_congr fun i hi ↦ by
          have := dig_top hi (by norm_num : 0 < 3)
          rw [zero_mul, add_zero] at this
          simp only [this, beq_iff_eq]
      have h1 : pack w (3 ^ j) (fun i ↦ if dig (i + 1 * 3 ^ j) j == v then 2 ^ w - 1 else 0) =
          pack w (3 ^ j) (fun _ ↦ if 1 = v then 2 ^ w - 1 else 0) :=
        pack_congr fun i hi ↦ by simp only [dig_top hi (by norm_num : 1 < 3), beq_iff_eq]
      have h2 : pack w (3 ^ j) (fun i ↦ if dig (i + 2 * 3 ^ j) j == v then 2 ^ w - 1 else 0) =
          pack w (3 ^ j) (fun _ ↦ if 2 = v then 2 ^ w - 1 else 0) :=
        pack_congr fun i hi ↦ by simp only [dig_top hi (by norm_num : 2 < 3), beq_iff_eq]
      rw [h0, h1, h2]
      interval_cases v
      · simp [pack_zero]
      · simp [pack_zero, mul_comm]
      · simp only [OfNat.zero_ne_ofNat, ↓reduceIte, OfNat.one_ne_ofNat, pack_zero, zero_add]
        rw [show w * (2 * 3 ^ j) = w * 3 ^ j + w * 3 ^ j by ring, pow_add]
        ring
    · rw [ite_neg hjn, digMask_eq hw n j v (by omega) hv, ind]
      have h1 : pack w (3 ^ n) (fun i ↦ if dig (i + 1 * 3 ^ n) j == v then 2 ^ w - 1 else 0) =
          pack w (3 ^ n) (fun k ↦ if dig k j == v then 2 ^ w - 1 else 0) :=
        pack_congr fun i _ ↦ by rw [dig_low (by omega)]
      have h2 : pack w (3 ^ n) (fun i ↦ if dig (i + 2 * 3 ^ n) j == v then 2 ^ w - 1 else 0) =
          pack w (3 ^ n) (fun k ↦ if dig k j == v then 2 ^ w - 1 else 0) :=
        pack_congr fun i _ ↦ by rw [dig_low (by omega)]
      rw [h1, h2, show w * (2 * 3 ^ n) = w * 3 ^ n + w * 3 ^ n by ring, pow_add]
      ring

/-! ### The terms are well formed -/

theorem diagTerm_ok (hw : 0 < w) (n : ℕ) : (diagTerm w n).Ok w (3 ^ n) where
  mask_eq := by
    change (2 ^ w - 1) * repunit w (3 ^ n) = _
    rw [← pack_const hw, ind]
    exact pack_congr fun i _ ↦ by simp [diagTerm]
  range := fun k hk _ ↦ ⟨fun _ ↦ by simpa [diagTerm] using hk, fun h ↦ by simp [diagTerm] at h⟩

theorem plusTerm_ok (hw : 0 < w) {n j k : ℕ} (hj : j < n) (hk : k < n) :
    (plusTerm w n j k).Ok w (3 ^ n) where
  mask_eq := by
    change (digMask w n j 0 &&& digMask w n k 0) + (digMask w n j 2 &&& digMask w n k 2) = _
    rw [digMask_eq hw n j 0 hj (by norm_num), digMask_eq hw n k 0 hk (by norm_num),
      digMask_eq hw n j 2 hj (by norm_num), digMask_eq hw n k 2 hk (by norm_num),
      ind_and hw, ind_and hw, ind_add fun x _ h ↦ by
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        omega]
    rfl
  range := fun x hx _ ↦ ⟨fun _ ↦ by simpa [plusTerm] using hx, fun h ↦ by simp [plusTerm] at h⟩

theorem minusTerm_ok (hw : 0 < w) {n j k : ℕ} (hj : j < n) (hk : k < n) :
    (minusTerm w n j k).Ok w (3 ^ n) where
  mask_eq := by
    change (digMask w n j 0 &&& digMask w n k 2) + (digMask w n j 2 &&& digMask w n k 0) = _
    rw [digMask_eq hw n j 0 hj (by norm_num), digMask_eq hw n k 2 hk (by norm_num),
      digMask_eq hw n j 2 hj (by norm_num), digMask_eq hw n k 0 hk (by norm_num),
      ind_and hw, ind_and hw, ind_add fun x _ h ↦ by
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        omega]
    rfl
  range := fun x hx _ ↦ ⟨fun _ ↦ by simpa [minusTerm] using hx, fun h ↦ by simp [minusTerm] at h⟩

/-- The rows of a hop term are the rows of the hop band. -/
theorem hopTerm_S_iff (n j k x : ℕ) :
    (hopTerm w n j k).S x = true ↔ 1 ≤ digit x j ∧ digit x k ≤ 1 := by
  have h1 := dig_lt x j
  have h2 := dig_lt x k
  change ((dig x j == 1 || dig x j == 2) && (dig x k == 0 || dig x k == 1)) = true ↔
    1 ≤ dig x j ∧ dig x k ≤ 1
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  omega

theorem hopTerm_ok (hw : 0 < w) {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    (hopTerm w n j k).Ok w (3 ^ n) where
  mask_eq := by
    change (digMask w n j 1 + digMask w n j 2) &&& (digMask w n k 0 + digMask w n k 1) = _
    rw [digMask_eq hw n j 1 j.isLt (by norm_num), digMask_eq hw n j 2 j.isLt (by norm_num),
      digMask_eq hw n k 0 k.isLt (by norm_num), digMask_eq hw n k 1 k.isLt (by norm_num),
      ind_add fun x _ h ↦ by
        simp only [beq_iff_eq] at h
        omega,
      ind_add fun x _ h ↦ by
        simp only [beq_iff_eq] at h
        omega,
      ind_and hw]
    rfl
  range := fun x hx hS ↦ by
    refine hopBand_inRange hjk 2 x hx ?_
    change ((List.range (3 ^ n)).map _).getD x 0 ≠ 0
    rw [getD_map_range _ _ _ _ hx, ite_pos ((hopTerm_S_iff n j k x).1 hS)]
    norm_num

/-! ### The terms sum to the band -/

theorem intVal_nil (x : ℕ → ℤ) (r : ℕ) : intVal [] x r = 0 := rfl

theorem intVal_cons (t : Term) (ts : List Term) (x : ℕ → ℤ) (r : ℕ) :
    intVal (t :: ts) x r = (if t.S r then (t.c : ℤ) * x (t.nb r) else 0) + intVal ts x r := rfl

theorem intVal_append (a b : List Term) (x : ℕ → ℤ) (r : ℕ) :
    intVal (a ++ b) x r = intVal a x r + intVal b x r := by
  simp [intVal]

/-- A hop term is the band of the hop. -/
theorem hop_val {n : ℕ} (j k : ℕ) (x : ℕ → ℤ) {r : ℕ} (hr : r < 3 ^ n) :
    (if (hopTerm w n j k).S r then ((hopTerm w n j k).c : ℤ) * x ((hopTerm w n j k).nb r) else 0) =
      ((hopBand n j k 2).mask.getD r 0 : ℤ) * x ((hopBand n j k 2).nb r) := by
  have hnb : (hopTerm w n j k).nb r = (hopBand n j k 2).nb r := rfl
  have hm : (hopBand n j k 2).mask.getD r 0 = if 1 ≤ digit r j ∧ digit r k ≤ 1 then 2 else 0 :=
    getD_map_range _ _ _ _ hr
  rw [hnb, hm]
  by_cases h : 1 ≤ digit r j ∧ digit r k ≤ 1
  · rw [ite_pos ((hopTerm_S_iff n j k r).2 h), ite_pos h]
    rfl
  · rw [ite_neg (fun h' ↦ h ((hopTerm_S_iff n j k r).1 h')), ite_neg h]
    simp

theorem intVal_bulkHops {n : ℕ} (x : ℕ → ℤ) {r : ℕ} (hr : r < 3 ^ n) :
    intVal (bulkHops w n) x r =
      ((bondHops n).map fun h ↦ (h.mask.getD r 0 : ℤ) * x (h.nb r)).sum := by
  rw [intVal, bulkHops, bondHops, sum_map_flatMap, sum_map_flatMap]
  congr 1
  refine List.map_congr_left fun j _ ↦ ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [hop_val _ _ x hr, hop_val _ _ x hr]

theorem intVal_seamHops {n : ℕ} (x : ℕ → ℤ) {r : ℕ} (hr : r < 3 ^ n) :
    intVal (seamHops w n) x r =
      ((hopBand n (n - 1) 0 2).mask.getD r 0 : ℤ) * x ((hopBand n (n - 1) 0 2).nb r) +
      ((hopBand n 0 (n - 1) 2).mask.getD r 0 : ℤ) * x ((hopBand n 0 (n - 1) 2).nb r) := by
  rw [seamHops, intVal_cons, intVal_cons, intVal_nil, add_zero, hop_val _ _ x hr,
    hop_val _ _ x hr]

/-- The two diagonal terms of a bond are `-2 w_a w_b`. -/
theorem bond_val (n a b : ℕ) (x : ℕ → ℤ) (r : ℕ) :
    (if (minusTerm w n a b).S r then ((minusTerm w n a b).c : ℤ) * x ((minusTerm w n a b).nb r)
      else 0) -
    (if (plusTerm w n a b).S r then ((plusTerm w n a b).c : ℤ) * x ((plusTerm w n a b).nb r)
      else 0) = -2 * (letter r a * letter r b) * x r := by
  have ha := dig_lt r a
  have hb := dig_lt r b
  change (if ((dig r a == 0 && dig r b == 2) || (dig r a == 2 && dig r b == 0)) = true
      then ((2 : ℕ) : ℤ) * x (r + 0) else 0) -
    (if ((dig r a == 0 && dig r b == 0) || (dig r a == 2 && dig r b == 2)) = true
      then ((2 : ℕ) : ℤ) * x (r + 0) else 0) =
    -2 * ((((dig r a : ℕ) : ℤ) - 1) * (((dig r b : ℕ) : ℤ) - 1)) * x r
  generalize dig r a = da at *
  generalize dig r b = db at *
  interval_cases da <;> interval_cases db <;> simp

theorem sum_map_lin (L : List ℕ) (f : ℕ → ℤ) (c y : ℤ) :
    (L.map fun j ↦ c * f j * y).sum = c * (L.map f).sum * y := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem intVal_bonds (n : ℕ) (x : ℕ → ℤ) (r : ℕ) (L : List (ℕ × ℕ)) :
    intVal (L.map fun p ↦ minusTerm w n p.1 p.2) x r -
      intVal (L.map fun p ↦ plusTerm w n p.1 p.2) x r =
      (L.map fun p ↦ -2 * (letter r p.1 * letter r p.2) * x r).sum := by
  induction L with
  | nil => simp [intVal]
  | cons p L ih =>
    rw [List.map_cons, List.map_cons, intVal_cons, intVal_cons, List.map_cons, List.sum_cons,
      ← ih, ← bond_val (w := w) n p.1 p.2 x r]
    ring

/-- The diagonal terms are the diagonal of the band. -/
theorem intVal_diag {n : ℕ} (hn : 3 * n ≤ 32) (x : ℕ → ℤ) (r : ℕ) :
    intVal (diagTerm w n :: (bonds n).map fun p ↦ minusTerm w n p.1 p.2) x r -
      intVal ((bonds n).map fun p ↦ plusTerm w n p.1 p.2) x r = ringDiag n r * x r := by
  have h := intVal_bonds (w := w) n x r (bonds n)
  have hd : (if (diagTerm w n).S r then ((diagTerm w n).c : ℤ) * x ((diagTerm w n).nb r) else 0) =
      (32 - 3 * (n : ℤ)) * x r := by
    change (if true = true then ((32 - 3 * n : ℕ) : ℤ) * x (r + 0) else 0) = _
    rw [ite_pos rfl, Nat.cast_sub hn]
    push_cast
    rfl
  rw [intVal_cons, hd, add_sub_assoc, h, bonds, List.map_append, List.sum_append, List.map_map,
    ringDiag]
  have := sum_map_lin (List.range (n - 1)) (fun j ↦ letter r j * letter r (j + 1)) (-2) (x r)
  simp only [Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero] at this ⊢
  rw [this]
  ring

/-- **The terms of `ringCfg` sum to the banded matrix `ringBand`.** -/
theorem ringCfg_sem_zero {n : ℕ} (hn : 3 * n ≤ 32) : (ringCfg n false).Sem (ringBand n 0) := by
  intro x r hr
  change r < 3 ^ n at hr
  have hdiag := intVal_diag (w := 72) hn x r
  have hbulk := intVal_bulkHops (w := 72) x hr
  have hseam := intVal_seamHops (w := 72) x hr
  change _ = intVal (diagTerm 72 n :: ((bonds n).map fun p ↦ minusTerm 72 n p.1 p.2) ++ []) x r -
    intVal (((bonds n).map fun p ↦ plusTerm 72 n p.1 p.2) ++ bulkHops 72 n ++ seamHops 72 n) x r
  rw [List.append_nil, intVal_append, intVal_append, hbulk, hseam]
  simp [Band.apply, ringBand, seamBand, negHop, posHop, seamSign, List.getElem?_range hr]
  linarith

theorem ringCfg_sem_one {n : ℕ} (hn : 3 * n ≤ 32) : (ringCfg n true).Sem (ringBand n 1) := by
  intro x r hr
  change r < 3 ^ n at hr
  have hdiag := intVal_diag (w := 72) hn x r
  have hbulk := intVal_bulkHops (w := 72) x hr
  have hseam := intVal_seamHops (w := 72) x hr
  change _ = intVal (diagTerm 72 n :: ((bonds n).map fun p ↦ minusTerm 72 n p.1 p.2) ++
      seamHops 72 n) x r -
    intVal (((bonds n).map fun p ↦ plusTerm 72 n p.1 p.2) ++ bulkHops 72 n ++ []) x r
  rw [List.append_nil, intVal_append, intVal_append, hbulk, hseam]
  simp [Band.apply, ringBand, seamBand, negHop, posHop, seamSign, List.getElem?_range hr]
  linarith

/-! ### The band stays in range, and the conditions on the data -/

theorem ringBand_inRange {n : ℕ} (hn : 2 ≤ n) (g : Fin 2) : (ringBand n g).InRange (3 ^ n) := by
  intro h hh k hk hm
  have hmem : h ∈ bondHops n ∨ h = hopBand n (n - 1) 0 2 ∨ h = hopBand n 0 (n - 1) 2 := by
    fin_cases g <;> simpa [ringBand, seamBand, negHop, posHop, seamSign, or_assoc] using hh
  have key : ∃ j k' : Fin n, j ≠ k' ∧ h = hopBand n j k' 2 := by
    rcases hmem with h1 | rfl | rfl
    · simp only [bondHops, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at h1
      obtain ⟨a, ha, rfl | rfl⟩ := h1
      · exact ⟨⟨a, by omega⟩, ⟨a + 1, by omega⟩, by simp [Fin.ext_iff], rfl⟩
      · exact ⟨⟨a + 1, by omega⟩, ⟨a, by omega⟩, by simp [Fin.ext_iff], rfl⟩
    · exact ⟨⟨n - 1, by omega⟩, ⟨0, by omega⟩, by simp [Fin.ext_iff]; omega, rfl⟩
    · exact ⟨⟨0, by omega⟩, ⟨n - 1, by omega⟩, by simp [Fin.ext_iff]; omega, rfl⟩
  obtain ⟨j, k', hjk, rfl⟩ := key
  exact hopBand_inRange hjk 2 k hk hm

theorem bonds_lt {n : ℕ} (hn : 2 ≤ n) {p : ℕ × ℕ} (hp : p ∈ bonds n) : p.1 < n ∧ p.2 < n := by
  simp only [bonds, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with ⟨a, ha, rfl⟩ | rfl
  · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  · exact ⟨by dsimp only; omega, by dsimp only; omega⟩

theorem bulkHops_ok (hw : 0 < w) {n : ℕ} : ∀ t ∈ bulkHops w n, t.Ok w (3 ^ n) := by
  intro t ht
  simp only [bulkHops, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at ht
  obtain ⟨a, ha, rfl | rfl⟩ := ht
  · exact hopTerm_ok hw (j := ⟨a, by omega⟩) (k := ⟨a + 1, by omega⟩) (by simp [Fin.ext_iff])
  · exact hopTerm_ok hw (j := ⟨a + 1, by omega⟩) (k := ⟨a, by omega⟩) (by simp [Fin.ext_iff])

theorem seamHops_ok (hw : 0 < w) {n : ℕ} (hn : 2 ≤ n) : ∀ t ∈ seamHops w n, t.Ok w (3 ^ n) := by
  intro t ht
  simp only [seamHops, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact hopTerm_ok hw (j := ⟨n - 1, by omega⟩) (k := ⟨0, by omega⟩)
      (by simp [Fin.ext_iff]; omega)
  · exact hopTerm_ok hw (j := ⟨0, by omega⟩) (k := ⟨n - 1, by omega⟩)
      (by simp [Fin.ext_iff]; omega)

/-- **The conditions on `ringCfg`**, from the two tests of the coefficients and the row sums. -/
theorem ringCfg_ok {n : ℕ} (hn : 2 ≤ n) (g : Bool)
    (hsum : ((ringCfg n g).pos.map Term.c).sum + ((ringCfg n g).neg.map Term.c).sum + 2 ^ 6 ≤
      2 ^ 72)
    (hrow : (ringCfg n g).rowCheck = true) : (ringCfg n g).Ok := by
  have hw : 0 < 72 := by norm_num
  refine Cfg.ok_of_check (show 1 ≤ 57 by norm_num) (show 5 + 57 + 3 ≤ 72 by norm_num)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) hsum hrow
  · change t ∈ diagTerm 72 n :: ((bonds n).map fun p ↦ minusTerm 72 n p.1 p.2) ++
      (if g then seamHops 72 n else []) at ht
    simp only [List.mem_cons, List.mem_append, List.mem_map] at ht
    rcases ht with (rfl | ⟨p, hp, rfl⟩) | hs
    · exact diagTerm_ok hw n
    · exact minusTerm_ok hw (bonds_lt hn hp).1 (bonds_lt hn hp).2
    · cases g
      · simp at hs
      · exact seamHops_ok hw hn t hs
  · change t ∈ ((bonds n).map fun p ↦ plusTerm 72 n p.1 p.2) ++ bulkHops 72 n ++
      (if g then [] else seamHops 72 n) at ht
    simp only [List.mem_append, List.mem_map] at ht
    rcases ht with (⟨p, hp, rfl⟩ | hb) | hs
    · exact plusTerm_ok hw (bonds_lt hn hp).1 (bonds_lt hn hp).2
    · exact bulkHops_ok hw t hb
    · cases g
      · exact seamHops_ok hw hn t hs
      · simp at hs

/-! ### Representatives -/

theorem iter_eq (f : ℕ → ℕ) : ∀ (k y : ℕ), iter f k y = f^[k] y
  | 0, _ => rfl
  | k + 1, y => by rw [iter, iter_eq f k, Function.iterate_succ_apply]

theorem repNumC_eq (n x : ℕ) : repNumC n x = repNum n x := by
  have hr : rotNumC n = rotNum n := rfl
  have hc : ∀ y, codeNumC n y = codeNum n y := fun _ ↦ rfl
  have hwt : ∀ y, weightNumC n y = weightNum n y := fun _ ↦ rfl
  have hd : ∀ y, dihedralNumsC n y = dihedralNums n y := fun y ↦ by
    simp only [dihedralNumsC, dihedralNums, iter_eq, hc, hr]
  have ho : ∀ y, orbitNumsC n y = orbitNums n y := fun y ↦ by
    simp only [orbitNumsC, orbitNums, hwt, hd]
    rfl
  have hl : lexMinNumC n = lexMinNum n := by
    funext a y
    simp only [lexMinNumC, lexMinNum, hc]
  simp only [repNumC, repNum, hwt, ho, hl, hc]
  rfl

theorem tiling_le : ∀ (pieces : List (ℕ × ℕ × List ℕ)) (a e : ℕ), tiling a pieces e = true → a ≤ e
  | [], a, e, h => by
    simp only [tiling, beq_iff_eq] at h
    omega
  | c :: cs, a, e, h => by
    simp only [tiling, Bool.and_eq_true, beq_iff_eq] at h
    have := tiling_le cs _ e h.2
    omega

/-- The pieces list the representatives of the words `a, …, e - 1`. -/
theorem map_range'_of_repsOk (n : ℕ) : ∀ (pieces : List (ℕ × ℕ × List ℕ)) (a e : ℕ),
    RepsOk n pieces → tiling a pieces e = true →
      (List.range' a (e - a)).map (repNumC n) = pieces.flatMap (·.2.2)
  | [], a, e, _, h => by
    simp only [tiling, beq_iff_eq] at h
    simp [h]
  | c :: cs, a, e, hr, h => by
    simp only [tiling, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    have hle := tiling_le cs _ e h2
    have ih := map_range'_of_repsOk n cs _ e hr.2 h2
    have hs : e - a = c.2.1 + (e - (a + c.2.1)) := by omega
    rw [hs, ← List.range'_append_1, List.map_append, ih, List.flatMap_cons, ← hr.1, h1]

/-! ### Counting the representatives with packed numbers -/

/-- The sum of the `ν` of the rows `(ρ, ν, v)` of a table with the given `ρ`. -/
def tcount (table : List (ℕ × ℕ × ℕ)) (ρ : ℕ) : ℕ :=
  (table.map fun e ↦ if e.1 = ρ then e.2.1 else 0).sum

theorem tcount_le (table : List (ℕ × ℕ × ℕ)) (ρ : ℕ) :
    tcount table ρ ≤ (table.map fun e ↦ e.2.1).sum := by
  induction table with
  | nil => simp [tcount]
  | cons e l ih =>
    simp only [tcount, List.map_cons, List.sum_cons] at ih ⊢
    refine Nat.add_le_add ?_ ih
    split_ifs <;> simp

/-- Lane `ρ` of `∑_{x ∈ L} 2^(w x)` counts the occurrences of `ρ` in `L`. -/
theorem sum_pow_eq_pack {d : ℕ} : ∀ (L : List ℕ), (∀ x ∈ L, x < d) →
    (L.map fun x ↦ 2 ^ (w * x)).sum = pack w d (fun ρ ↦ L.count ρ)
  | [], _ => by simp [pack_zero]
  | a :: L, h => by
    have ih := sum_pow_eq_pack L fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    have ha : a < d := h a List.mem_cons_self
    rw [List.map_cons, List.sum_cons, ih, ← one_mul (2 ^ (w * a)), ← pack_single ha 1,
      ← pack_add]
    refine pack_congr fun i _ ↦ ?_
    rw [List.count_cons]
    by_cases hia : a = i
    · subst hia
      simp [add_comm]
    · have : ¬ i = a := fun h ↦ hia h.symm
      simp [hia, this]

/-- Lane `ρ` of `∑ ν 2^(w ρ)` over a table is `tcount`. -/
theorem tablePack_eq_pack {d : ℕ} : ∀ (T : List (ℕ × ℕ × ℕ)), (∀ e ∈ T, e.1 < d) →
    (T.map fun e ↦ e.2.1 * 2 ^ (w * e.1)).sum = pack w d (tcount T)
  | [], _ => by
    rw [show tcount [] = fun _ ↦ 0 from rfl, pack_zero]
    rfl
  | e :: T, h => by
    have ih := tablePack_eq_pack T fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    have he : e.1 < d := h e List.mem_cons_self
    rw [List.map_cons, List.sum_cons, ih, ← pack_single he e.2.1, ← pack_add]
    refine pack_congr fun i _ ↦ ?_
    simp only [tcount, List.map_cons, List.sum_cons]
    by_cases hie : e.1 = i
    · subst hie
      simp
    · have : ¬ i = e.1 := fun h ↦ hie h.symm
      simp [hie, this]

/-- A sum over a list of numbers below `d`, value by value. -/
theorem sum_map_eq_sum_count {d : ℕ} (G : ℕ → ℤ) : ∀ (L : List ℕ), (∀ x ∈ L, x < d) →
    (L.map G).sum = ∑ ρ ∈ range d, (L.count ρ : ℤ) * G ρ
  | [], _ => by simp
  | a :: L, h => by
    have ih := sum_map_eq_sum_count G L fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    have e : ∀ ρ, (((a :: L).count ρ : ℕ) : ℤ) * G ρ =
        (L.count ρ : ℤ) * G ρ + if a = ρ then G ρ else 0 := fun ρ ↦ by
      rw [List.count_cons]
      by_cases h : a = ρ <;> simp [h, add_mul]
    rw [List.map_cons, List.sum_cons, ih]
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq,
      ite_pos (mem_range.2 (h a List.mem_cons_self))]
    ring

/-- A sum weighted by `tcount` is a sum over the rows of the table. -/
theorem sum_tcount (G : ℕ → ℤ) {d : ℕ} : ∀ (T : List (ℕ × ℕ × ℕ)), (∀ e ∈ T, e.1 < d) →
    ∑ ρ ∈ range d, (tcount T ρ : ℤ) * G ρ = (T.map fun e ↦ (e.2.1 : ℤ) * G e.1).sum
  | [], _ => by simp [tcount]
  | e :: T, h => by
    have ih := sum_tcount G T fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    have e' : ∀ ρ, ((tcount (e :: T) ρ : ℕ) : ℤ) * G ρ =
        (if e.1 = ρ then (e.2.1 : ℤ) * G ρ else 0) + (tcount T ρ : ℤ) * G ρ := fun ρ ↦ by
      simp only [tcount, List.map_cons, List.sum_cons]
      by_cases h : e.1 = ρ <;> simp [h, add_mul]
    simp_rw [e']
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq,
      ite_pos (mem_range.2 (h e List.mem_cons_self)), ih, List.map_cons, List.sum_cons]

/-! ### The total -/

theorem colsOk_mem {C : Cfg} {t : ℕ} {cs : List ℕ} : ∀ {table : List (ℕ × ℕ × ℕ)},
    ColsOk C t cs table → ∀ e ∈ table, C.colSq t e.1 cs = some e.2.2
  | [], _, e, he => by simp at he
  | c :: l, h, e, he => by
    rcases List.mem_cons.1 he with rfl | he'
    · exact h.1
    · exact colsOk_mem h.2 e he'

/-- The coefficients of the evaluator are those of `thermal72.tex`. -/
theorem poissonCoeffs_eq : poissonCoeffs 98 280 192 55 = thermalCoeffs := by decide +kernel

theorem poissonCoeffs_lt : ∀ c ∈ poissonCoeffs 98 280 192 55, c < 2 ^ 57 := by decide +kernel

/-- The total as a sum over the word numbers. -/
theorem hornerTotal_eq_sum_range {n : ℕ} (hn : 2 ≤ n) (g : Fin 2) :
    hornerTotal n g = ∑ x ∈ range (3 ^ n), ∑ k ∈ range (3 ^ n),
      specCol (ringBand n g) 32 (repNum n x) (thermalCoeffs.map (↑)) k ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hD := ringBand_inRange hn g
  rw [hornerTotal_eq_sum_rep, ← sum_words (fun x ↦ ∑ k ∈ range (3 ^ (m + 2)),
    specCol (ringBand (m + 2) g) 32 (repNum (m + 2) x) (thermalCoeffs.map (↑)) k ^ 2)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [repNum_wordNum, ← sum_words (fun k ↦ specCol (ringBand (m + 2) g) 32
    (wordNum (m + 2) (thermalRep x)) (thermalCoeffs.map (↑)) k ^ 2)]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [thermalColumn_eq hD]

/-- **The sum over all words of the squared column norms of their representatives**, for any
list of coefficients `cs` below `2^57`: if every row `(ρ, ν, v)` of the table holds the squared
norm `v` of column `ρ` computed by the packed recursion, and the table passes the test of the
representatives, then the sum is `∑ ν v`. -/
theorem specTotal_eq_of_table {n : ℕ} {g : Fin 2} {gb : Bool}
    (hsem : (ringCfg n gb).Sem (ringBand n g)) (hok : (ringCfg n gb).Ok) {t : ℕ}
    (ht : 3 ^ n ≤ 2 ^ t) {cs : List ℕ} (hcs : ∀ c ∈ cs, c < 2 ^ 57)
    {pieces : List (ℕ × ℕ × List ℕ)} {table : List (ℕ × ℕ × ℕ)}
    (hcols : ColsOk (ringCfg n gb) t cs table)
    (hreps : RepsOk n pieces) (hchk : repCheck n pieces table = true) :
    ∑ x ∈ range (3 ^ n), ∑ k ∈ range (3 ^ n),
      specCol (ringBand n g) 32 (repNum n x) (cs.map (↑)) k ^ 2 =
      ((table.map fun e ↦ e.2.1 * e.2.2).sum : ℕ) := by
  simp only [repCheck, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq]
    at hchk
  obtain ⟨⟨⟨⟨htile, hd⟩, hν⟩, hkeys⟩, hpack⟩ := hchk
  have hL : (List.range (3 ^ n)).map (repNum n) = pieces.flatMap (·.2.2) := by
    have := map_range'_of_repsOk n pieces 0 (3 ^ n) hreps htile
    rw [Nat.sub_zero, ← List.range_eq_range'] at this
    rw [← this]
    exact List.map_congr_left fun x _ ↦ (repNumC_eq n x).symm
  have hLlt : ∀ x ∈ pieces.flatMap (·.2.2), x < 3 ^ n := by
    rw [← hL]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact repNum_lt (List.mem_range.1 hy)
  have hcount : ∀ ρ < 3 ^ n, (pieces.flatMap (·.2.2)).count ρ = tcount table ρ := by
    have h1 : countPack pieces =
        pack 32 (3 ^ n) (fun ρ ↦ (pieces.flatMap (·.2.2)).count ρ) := by
      rw [countPack, ← sum_map_flatMap]
      exact sum_pow_eq_pack _ hLlt
    have h2 : tablePack table = pack 32 (3 ^ n) (tcount table) := tablePack_eq_pack table hkeys
    rw [h1, h2] at hpack
    have hlen : (pieces.flatMap (·.2.2)).length = 3 ^ n := by
      rw [← hL, List.length_map, List.length_range]
    exact fun ρ hρ ↦ lane_eq_of_pack_eq (by norm_num)
      (fun i _ ↦ lt_of_le_of_lt List.count_le_length (hlen ▸ hd))
      (fun i _ ↦ lt_of_le_of_lt (tcount_le table i) hν) hpack hρ
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ → ℤ, F = fun ρ ↦ ∑ k ∈ range (3 ^ n),
      specCol (ringBand n g) 32 ρ (cs.map (↑)) k ^ 2 := ⟨_, rfl⟩
  have hF : ∀ e ∈ table, F e.1 = e.2.2 := fun e he ↦ by
    have h1 := Cfg.colSq_spec hok hsem (ρ := e.1) (hkeys e he) ht hcs
      (colsOk_mem hcols e he)
    rw [hFdef]
    exact h1.symm
  have h2 : ((List.range (3 ^ n)).map fun x ↦ F (repNum n x)) =
      (pieces.flatMap (·.2.2)).map F := by
    rw [← hL, List.map_map]
    rfl
  have h3 : ∑ x ∈ range (3 ^ n), ∑ k ∈ range (3 ^ n),
      specCol (ringBand n g) 32 (repNum n x) (cs.map (↑)) k ^ 2 =
      ((List.range (3 ^ n)).map fun x ↦ F (repNum n x)).sum := by
    rw [list_sum_range, hFdef]
  rw [h3, h2, sum_map_eq_sum_count F _ hLlt,
    Finset.sum_congr rfl fun ρ hρ ↦ by rw [hcount ρ (mem_range.1 hρ)],
    sum_tcount F table hkeys, Nat.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun e he ↦ ?_
  simp only [Function.comp_apply]
  rw [hF e he]
  push_cast
  rfl

/-- **The integer total from the columns of the representatives**: with the coefficients of
`thermal72.tex`, `W_{n,g} = ∑ ν v`. -/
theorem hornerTotal_eq_of_table {n : ℕ} (hn : 2 ≤ n) {g : Fin 2} {gb : Bool}
    (hsem : (ringCfg n gb).Sem (ringBand n g)) (hok : (ringCfg n gb).Ok) {t : ℕ}
    (ht : 3 ^ n ≤ 2 ^ t) {pieces : List (ℕ × ℕ × List ℕ)} {table : List (ℕ × ℕ × ℕ)}
    (hcols : ColsOk (ringCfg n gb) t (poissonCoeffs 98 280 192 55) table)
    (hreps : RepsOk n pieces) (hchk : repCheck n pieces table = true) :
    hornerTotal n g = ((table.map fun e ↦ e.2.1 * e.2.2).sum : ℕ) := by
  rw [hornerTotal_eq_sum_range hn g, ← poissonCoeffs_eq]
  exact specTotal_eq_of_table hsem hok ht poissonCoeffs_lt hcols hreps hchk

end Leaderboard.LanePacked
