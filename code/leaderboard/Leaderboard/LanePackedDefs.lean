/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/

/-!
# Integer Horner recursions with one packed number per column: the definitions

The evaluator of `Leaderboard/LanePacked.lean`, without imports, so that the kernel checks of
its runs (`decide +kernel` on closed terms) do not load Mathlib. A column of the recursion
`X ← ⌊D X / 2^S⌋ + c e_ρ` is one natural number: lane `k` (bits `w k, …, w (k + 1) - 1`) holds
the entry of row `k`, biased by `2^b`. The matrix is a list of terms `[k ∈ S] c x_{k ± off}`,
each acting by one shift, one `&&&` and one multiplication.

`ringCfg n g` is, for `3n ≤ 32`, the matrix `D = (32 - 3n) I - 2 H_n(g)` of the spin-1
Heisenberg ring in the `S^z` basis (`CertifiedGaps.SpinOneHeisenberg.ThermalPacked.ringBand`),
with the rows numbered by `∑ⱼ σⱼ 3ʲ` (for `n = 11, 12` the diagonal is negative and the natural
number `32 - 3n` is not it); its masks are built from the masks of the digits. `repNumC` copies the
representatives of the words, and `RepsOk`, `repCheck`, `ColsOk` are the statements that the
generated data modules `Leaderboard/LanePackedData<n>.lean` check in the kernel.
-/

namespace Leaderboard.LanePacked

/-- A term `[k ∈ S] c x_{k ± off}` of a matrix with entries constant on sets of rows. The set
`S` is the meaning of the number `mask` (`Term.Ok`); only `mask` enters the computation. -/
structure Term where
  /-- The magnitude of the entries. -/
  c : Nat
  /-- Whether the column is `k + off` (else `k - off`). -/
  up : Bool
  /-- The distance from the diagonal. -/
  off : Nat
  /-- The mask of the rows. -/
  mask : Nat
  /-- The set of rows. -/
  S : Nat → Bool

/-- The column coupled to row `k`. -/
def Term.nb (t : Term) (k : Nat) : Nat := if t.up then k + t.off else k - t.off

/-- The term applied to a packed column. -/
def Term.eval (w : Nat) (t : Term) (X : Nat) : Nat :=
  t.c * ((if t.up then X >>> (w * t.off) else X <<< (w * t.off)) &&& t.mask)

/-- The sum of the terms applied to a packed column. -/
def opSum (w : Nat) (ts : List Term) (X : Nat) : Nat := (ts.map fun t ↦ t.eval w X).sum

/-- The data of a run: lanes of `w` bits, bias `2^b`, scale `2^S`, `d` rows, and the terms of
the matrix with positive and with negative sign. -/
structure Cfg where
  /-- The lane width. -/
  w : Nat
  /-- The exponent of the bias. -/
  b : Nat
  /-- The exponent of the scale. -/
  S : Nat
  /-- The number of rows. -/
  d : Nat
  /-- The terms with positive sign. -/
  pos : List Term
  /-- The terms with negative sign. -/
  neg : List Term

namespace Cfg

variable (C : Cfg)

/-- The packed vector `(1, …, 1)`: the repunit `(2^(w d) - 1)/(2^w - 1)`. -/
def ones : Nat := (2 ^ (C.w * C.d) - 1) / (2 ^ C.w - 1)

/-- The packed zero vector: the bias in every lane. -/
def BV : Nat := 2 ^ C.b * C.ones

/-- The constant added to the positive part: `2^S 2^b` and the bias of the negative part. -/
def K1 : Nat := 2 ^ C.S * C.BV + opSum C.w C.neg C.BV

/-- The constant added to the negative part: the bias of the positive part. -/
def K2 : Nat := opSum C.w C.pos C.BV

/-- The low `w - S` bits of every lane. -/
def low : Nat := (2 ^ (C.w - C.S) - 1) * C.ones

/-- Half the bias in every lane. -/
def half : Nat := 2 ^ (C.b - 1) * C.ones

/-- The bits `b, …, w - 1` of every lane. -/
def high : Nat := (2 ^ C.w - 2 ^ C.b) * C.ones

/-- **One Horner step**: `X ← ⌊D X / 2^S⌋ + c e_ρ` on a biased packed column. The result is `some`
only if every entry stays in `[-2^(b-1), 2^(b-1))`. -/
def step (ρ X c : Nat) : Option Nat :=
  let Y := ((((opSum C.w C.pos X + C.K1) - (opSum C.w C.neg X + C.K2)) >>> C.S) &&& C.low) +
    c * 2 ^ (C.w * ρ)
  if (Y + C.half) &&& C.high = C.BV then some Y else none

/-- **The packed recursion** of column `ρ` with the coefficients `cs` (last one first). -/
def run (ρ : Nat) : List Nat → Option Nat
  | [] => some C.BV
  | c :: cs => (run ρ cs).bind fun X ↦ C.step ρ X c

/-- The test of the row sums `1 ≤ ∑_t [k ∈ S_t] c_t ≤ 2^(S+1)`, one `&&&` for all rows. -/
def rowCheck : Bool :=
  (opSum C.w C.pos C.ones + opSum C.w C.neg C.ones + (2 ^ (C.S + 1) - 1) * C.ones) &&&
    ((2 ^ C.w - 2 ^ (C.S + 1)) * C.ones) == 2 ^ (C.S + 1) * C.ones

end Cfg

/-- The square of an unbiased lane. -/
def sqLane (b v : Nat) : Nat := if 2 ^ b ≤ v then (v - 2 ^ b) ^ 2 else (2 ^ b - v) ^ 2

/-- The sum of the squares of the `d` unbiased lanes of `X`, by halving (for `d ≤ 2^t`). -/
def sqSum (w b : Nat) : Nat → Nat → Nat → Nat
  | 0, d, X => if d = 0 then 0 else sqLane b X
  | t + 1, d, X =>
    if d ≤ 1 then (if d = 0 then 0 else sqLane b X)
    else sqSum w b t (d / 2) (X % 2 ^ (w * (d / 2))) +
      sqSum w b t (d - d / 2) (X >>> (w * (d / 2)))

/-- **The squared norm of a column**: the packed recursion followed by the sum of the squares of
the lanes (`d ≤ 2^t`). -/
def Cfg.colSq (C : Cfg) (t ρ : Nat) (cs : List Nat) : Option Nat :=
  (C.run ρ cs).map (sqSum C.w C.b t C.d)

/-! ### The spin-1 ring -/

/-- Digit `j` of `k` in base `3`. -/
def dig (k j : Nat) : Nat := k / 3 ^ j % 3

/-- The mask of the words of length `n` with digit `j` equal to `v`. -/
def digMask (w : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, j, v =>
    if j = n then ((2 ^ w - 1) * ((2 ^ (w * 3 ^ n) - 1) / (2 ^ w - 1))) <<< (w * (v * 3 ^ n))
    else digMask w n j v * (1 + 2 ^ (w * 3 ^ n) + 2 ^ (w * (2 * 3 ^ n)))

/-- The diagonal term `(32 - 3n) x_k` (natural subtraction: the diagonal of `D` for `3n ≤ 32`). -/
def diagTerm (w n : Nat) : Term where
  c := 32 - 3 * n
  up := true
  off := 0
  mask := (2 ^ w - 1) * ((2 ^ (w * 3 ^ n) - 1) / (2 ^ w - 1))
  S := fun _ ↦ true

/-- The rows with `w_j w_k = 1`, entry `2`. -/
def plusTerm (w n j k : Nat) : Term where
  c := 2
  up := true
  off := 0
  mask := (digMask w n j 0 &&& digMask w n k 0) + (digMask w n j 2 &&& digMask w n k 2)
  S := fun x ↦ (dig x j == 0 && dig x k == 0) || (dig x j == 2 && dig x k == 2)

/-- The rows with `w_j w_k = -1`, entry `2`. -/
def minusTerm (w n j k : Nat) : Term where
  c := 2
  up := true
  off := 0
  mask := (digMask w n j 0 &&& digMask w n k 2) + (digMask w n j 2 &&& digMask w n k 0)
  S := fun x ↦ (dig x j == 0 && dig x k == 2) || (dig x j == 2 && dig x k == 0)

/-- The hop `j → k` (digit `j` decreases, digit `k` increases), entry `2`. -/
def hopTerm (w n j k : Nat) : Term where
  c := 2
  up := decide (j < k)
  off := if j < k then 3 ^ k - 3 ^ j else 3 ^ j - 3 ^ k
  mask := (digMask w n j 1 + digMask w n j 2) &&& (digMask w n k 0 + digMask w n k 1)
  S := fun x ↦ (dig x j == 1 || dig x j == 2) && (dig x k == 0 || dig x k == 1)

/-- The bonds of the ring. -/
def bonds (n : Nat) : List (Nat × Nat) :=
  (List.range (n - 1)).map (fun j ↦ (j, j + 1)) ++ [(n - 1, 0)]

/-- The hops of the open chain. -/
def bulkHops (w n : Nat) : List Term :=
  (List.range (n - 1)).flatMap fun j ↦ [hopTerm w n j (j + 1), hopTerm w n (j + 1) j]

/-- The hops of the seam bond. -/
def seamHops (w n : Nat) : List Term := [hopTerm w n (n - 1) 0, hopTerm w n 0 (n - 1)]

/-- **The matrix `D = (32 - 3n) I - 2 H_n(g)`** of the ring of `n ≤ 10` sites (`g`: the seam
hops change sign), in lanes of `72` bits with bias `2^57` and scale `2^5`. -/
def ringCfg (n : Nat) (g : Bool) : Cfg where
  w := 72
  b := 57
  S := 5
  d := 3 ^ n
  pos := diagTerm 72 n :: ((bonds n).map fun p ↦ minusTerm 72 n p.1 p.2) ++
    (if g then seamHops 72 n else [])
  neg := ((bonds n).map fun p ↦ plusTerm 72 n p.1 p.2) ++ bulkHops 72 n ++
    (if g then [] else seamHops 72 n)

/-! ### Poisson coefficients -/

/-- `k!`. -/
def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

/-- The numerator `M^j J!/j!` of the Poisson weight of mean `M` conditioned to `j ≤ J`. -/
def poissonNum (M J j : Nat) : Nat := M ^ j * (fact J / fact j)

/-- The integer coefficients `⌊2^q p_j⌋`, `j < K`, of the Poisson weights of mean `M`
conditioned to `j ≤ J`. -/
def poissonCoeffs (M J K q : Nat) : List Nat :=
  (List.range K).map fun j ↦
    2 ^ q * poissonNum M J j / ((List.range (J + 1)).map (poissonNum M J)).sum

/-! ### Representatives of the words

Copies without imports of `rotNum`, …, `repNum` of `Heisenberg/ThermalPacked.lean`
(`repNumC_eq` in `Leaderboard/LanePackedRing.lean`). -/

/-- The cyclic shift of the word numbered `x`. -/
def rotNumC (n x : Nat) : Nat := x / 3 + x % 3 * 3 ^ (n - 1)

/-- The code of the word numbered `x`: its digits with site `0` most significant. -/
def codeNumC (n x : Nat) : Nat := ((List.range n).map fun i ↦ dig x i * 3 ^ (n - 1 - i)).sum

/-- The number of the negated word. -/
def negNumC (n x : Nat) : Nat := 3 ^ n - 1 - x

/-- The weight of the word numbered `x`. -/
def weightNumC (n x : Nat) : Int := ((List.range n).map fun i ↦ (dig x i : Int) - 1).sum

/-- `f` applied `k` times. -/
def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, y => y
  | k + 1, y => iter f k (f y)

/-- The numbers of the cyclic shifts of the word numbered `y` and of their reversals. -/
def dihedralNumsC (n y : Nat) : List Nat :=
  (List.range n).flatMap fun k ↦
    [iter (rotNumC n) k y, codeNumC n (iter (rotNumC n) k y)]

/-- The numbers of the words of the orbit. -/
def orbitNumsC (n x : Nat) : List Nat :=
  (if 0 ≤ weightNumC n x then dihedralNumsC n x else []) ++
    (if weightNumC n x ≤ 0 then dihedralNumsC n (negNumC n x) else [])

/-- The step of the search for the smallest code. -/
def lexMinNumC (n : Nat) (a : Nat × Nat) (y : Nat) : Nat × Nat :=
  if codeNumC n y < a.1 then (codeNumC n y, y) else a

/-- The representative of the word numbered `x`. -/
def repNumC (n x : Nat) : Nat :=
  let x₀ := if 0 ≤ weightNumC n x then x else negNumC n x
  ((orbitNumsC n x).foldl (lexMinNumC n) (codeNumC n x₀, x₀)).2

/-- Rows `(a, len, reps)`: `reps` lists the representatives of the words `a, …, a + len - 1`.
The representatives of all words are checked in pieces, because the kernel keeps every
intermediate term of a declaration. -/
def RepsOk (n : Nat) : List (Nat × Nat × List Nat) → Prop
  | [] => True
  | c :: cs => (List.range' c.1 c.2.1).map (repNumC n) = c.2.2 ∧ RepsOk n cs

/-- Whether the pieces `(a, len, _)` follow each other from `a` to `d`. -/
def tiling (a : Nat) : List (Nat × Nat × List Nat) → Nat → Bool
  | [], d => a == d
  | c :: cs, d => c.1 == a && tiling (a + c.2.1) cs d

/-- `∑ 2^(32 x)` over the pieces: lane `ρ` (of `32` bits) counts the words with the
representative `ρ`. -/
def countPack (pieces : List (Nat × Nat × List Nat)) : Nat :=
  (pieces.map fun p ↦ (p.2.2.map fun x ↦ 2 ^ (32 * x)).sum).sum

/-- `∑ ν 2^(32 ρ)` over the rows `(ρ, ν, v)` of a table. -/
def tablePack (table : List (Nat × Nat × Nat)) : Nat :=
  (table.map fun e ↦ e.2.1 * 2 ^ (32 * e.1)).sum

/-- **The test of a table** of rows `(ρ, ν, v)` against the list of the representatives of all
words, given in pieces: the pieces cover the words `0, …, 3^n - 1`, the `ρ` are below `3^n`, and
`ν` counts the words represented by `ρ`. The counts are compared as packed numbers with lanes
of `32` bits, in one equality. -/
def repCheck (n : Nat) (pieces : List (Nat × Nat × List Nat)) (table : List (Nat × Nat × Nat)) :
    Bool :=
  tiling 0 pieces (3 ^ n) && decide (3 ^ n < 2 ^ 32) &&
    decide ((table.map fun e ↦ e.2.1).sum < 2 ^ 32) &&
    table.all (fun e ↦ decide (e.1 < 3 ^ n)) && countPack pieces == tablePack table

/-- Every row of a table holds the squared norm of its column. -/
def ColsOk (C : Cfg) (t : Nat) (cs : List Nat) : List (Nat × Nat × Nat) → Prop
  | [] => True
  | e :: es => C.colSq t e.1 cs = some e.2.2 ∧ ColsOk C t cs es

end Leaderboard.LanePacked
