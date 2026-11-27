inductive Bit where
  | zero
  | one
deriving Repr, DecidableEq

abbrev Word := List Bit

open Bit

/--
A one-pass, non-overlapping scanner for the string replacement used in the
OEIS Mathematica program.  The Boolean state records whether a single zero is
pending.  A pending zero is emitted unchanged unless the next input bit is a
second zero, in which case the pair is replaced by `001`.
-/
def scanFrom (pending : Bool) : Word → Word × Bool
  | [] => ([], pending)
  | zero :: rest =>
      if pending then
        let r := scanFrom false rest
        ([zero, zero, one] ++ r.1, r.2)
      else
        scanFrom true rest
  | one :: rest =>
      let r := scanFrom false rest
      ((if pending then [zero] else []) ++ [zero, one, one] ++ r.1, r.2)

def step (w : Word) : Word :=
  let r := scanFrom false w
  r.1 ++ (if r.2 then [zero] else [])

def iterateStep : Nat → Word
  | 0 => [zero, zero]
  | n + 1 => step (iterateStep n)

inductive Tok where
  | A  -- 00
  | B  -- 01
  | C  -- 1
deriving Repr, DecidableEq

open Tok

def encodeTok : Tok → Word
  | A => [zero, zero]
  | B => [zero, one]
  | C => [one]

def encode : List Tok → Word
  | [] => []
  | t :: ts => encodeTok t ++ encode ts

def substTok : Tok → List Tok
  | A => [A, C]
  | B => [A, C, C]
  | C => [B, C]

def subst : List Tok → List Tok
  | [] => []
  | t :: ts => substTok t ++ subst ts

def tokenIter : Nat → List Tok
  | 0 => [A]
  | n + 1 => subst (tokenIter n)

theorem scanFrom_append (p : Bool) (xs ys : Word) :
    scanFrom p (xs ++ ys) =
      let r1 := scanFrom p xs
      let r2 := scanFrom r1.2 ys
      (r1.1 ++ r2.1, r2.2) := by
  induction xs generalizing p with
  | nil =>
      simp [scanFrom]
  | cons x xs ih =>
      cases x <;> cases p <;>
        simp [scanFrom, ih]

theorem scan_encodeTok (t : Tok) :
    scanFrom false (encodeTok t) = (encode (substTok t), false) := by
  cases t <;> rfl

theorem encode_append (xs ys : List Tok) :
    encode (xs ++ ys) = encode xs ++ encode ys := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
      simp [encode, ih, List.append_assoc]

theorem subst_append (xs ys : List Tok) :
    subst (xs ++ ys) = subst xs ++ subst ys := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
      simp [subst, ih, List.append_assoc]

theorem scan_encode (ts : List Tok) :
    scanFrom false (encode ts) = (encode (subst ts), false) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      simp [encode, subst, scanFrom_append, scan_encodeTok, ih, encode_append]

theorem step_encode (ts : List Tok) :
    step (encode ts) = encode (subst ts) := by
  simp [step, scan_encode]

theorem iterateStep_eq_encode_tokenIter (n : Nat) :
    iterateStep n = encode (tokenIter n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [iterateStep, tokenIter, ih, step_encode]

def countTok (needle : Tok) : List Tok → Nat
  | [] => 0
  | x :: xs => (if x = needle then 1 else 0) + countTok needle xs

theorem countTok_append (needle : Tok) (xs ys : List Tok) :
    countTok needle (xs ++ ys) = countTok needle xs + countTok needle ys := by
  induction xs with
  | nil => simp [countTok]
  | cons x xs ih =>
      simp [countTok, ih, Nat.add_assoc]

theorem countA_subst (ts : List Tok) :
    countTok A (subst ts) = countTok A ts + countTok B ts := by
  induction ts with
  | nil => simp [subst, countTok]
  | cons t ts ih =>
      cases t <;> simp [subst, substTok, countTok, ih] <;> omega

theorem countB_subst (ts : List Tok) :
    countTok B (subst ts) = countTok C ts := by
  induction ts with
  | nil => simp [subst, countTok]
  | cons t ts ih =>
      cases t <;> simp [subst, substTok, countTok, ih] <;> omega

theorem countC_subst (ts : List Tok) :
    countTok C (subst ts) = countTok A ts + 2 * countTok B ts + countTok C ts := by
  induction ts with
  | nil => simp [subst, countTok]
  | cons t ts ih =>
      cases t <;> simp [subst, substTok, countTok, ih] <;> omega

def countsA (n : Nat) : Nat := countTok A (tokenIter n)
def countsB (n : Nat) : Nat := countTok B (tokenIter n)
def countsC (n : Nat) : Nat := countTok C (tokenIter n)

theorem countsA_succ (n : Nat) :
    countsA (n + 1) = countsA n + countsB n := by
  simp [countsA, countsB, tokenIter, countA_subst]

theorem countsB_succ (n : Nat) :
    countsB (n + 1) = countsC n := by
  simp [countsB, countsC, tokenIter, countB_subst]

theorem countsC_succ (n : Nat) :
    countsC (n + 1) = countsA n + 2 * countsB n + countsC n := by
  simp [countsA, countsB, countsC, tokenIter, countC_subst]

theorem encode_length (ts : List Tok) :
    (encode ts).length = 2 * countTok A ts + 2 * countTok B ts + countTok C ts := by
  induction ts with
  | nil => simp [encode, countTok]
  | cons t ts ih =>
      cases t <;> simp [encode, encodeTok, countTok, ih] <;> omega

theorem iterate_length (n : Nat) :
    (iterateStep n).length =
      2 * countsA n + 2 * countsB n + countsC n := by
  rw [iterateStep_eq_encode_tokenIter]
  exact encode_length (tokenIter n)

/-- The OEIS A286062 conjecture, with `iterateStep n` denoting the `n`-th
non-overlapping string iteration of `00 -> 001`, `1 -> 011` starting from `00`. -/
theorem oeis_A286062_conjecture (n : Nat) :
    (iterateStep (n + 3)).length =
      2 * (iterateStep (n + 2)).length +
        (iterateStep (n + 1)).length - (iterateStep n).length := by
  simp only [iterate_length, countsA_succ, countsB_succ, countsC_succ]
  omega

/-- The same recurrence in subtraction-free form.  This is often the cleaner
natural-number formulation because it avoids Lean's truncated subtraction. -/
theorem oeis_A286062_conjecture_additive (n : Nat) :
    (iterateStep (n + 3)).length + (iterateStep n).length =
      2 * (iterateStep (n + 2)).length + (iterateStep (n + 1)).length := by
  simp only [iterate_length, countsA_succ, countsB_succ, countsC_succ]
  omega

theorem initial_length_zero : (iterateStep 0).length = 2 := rfl
theorem initial_length_one : (iterateStep 1).length = 3 := rfl
theorem initial_length_two : (iterateStep 2).length = 6 := rfl

/-- The complete conjectured characterization: the length sequence has the
three initial values of A286062 and thereafter obeys its conjectured recurrence. -/
theorem oeis_A286062_length_characterization :
    (iterateStep 0).length = 2 ∧
    (iterateStep 1).length = 3 ∧
    (iterateStep 2).length = 6 ∧
    ∀ n : Nat,
      (iterateStep (n + 3)).length =
        2 * (iterateStep (n + 2)).length +
          (iterateStep (n + 1)).length - (iterateStep n).length :=
  ⟨rfl, rfl, rfl, oeis_A286062_conjecture⟩
