# A Lean proof of the OEIS A286062 length conjecture

This repository contains a machine-checked Lean 4 proof of the conjectured length recurrence for the string iteration appearing in [OEIS A286059](https://oeis.org/A286059) and [OEIS A286062](https://oeis.org/A286062).

## The conjecture

Start with the bit string `00` and repeatedly apply the non-overlapping replacement rules

```text
00 -> 001
1  -> 011
```

with unmatched characters carried through unchanged, as in the Mathematica `StringReplace` program quoted by the OEIS. The first iterations are

```text
00
001
001011
0010110011011
00101100110110010110110011011
```

A286062 conjectures that their lengths `a(n)` are

```text
2, 3, 6, 13, 29, 65, 146, ...
```

and obey

```text
a(n+3) = 2*a(n+2) + a(n+1) - a(n)
```

for every natural number `n`.

The main checked theorem is `oeis_A286062_length_characterization` in [`OeisA286062Lean/Basic.lean`](OeisA286062Lean/Basic.lean). There is also a subtraction-free formulation, `oeis_A286062_conjecture_additive`:

```lean
(iterateStep (n + 3)).length + (iterateStep n).length =
  2 * (iterateStep (n + 2)).length + (iterateStep (n + 1)).length
```

## Proof idea

The bit-level rewrite is context-sensitive because `00` is a two-bit replacement. The proof renormalizes the bit strings into three tokens:

```text
A = 00
B = 01
C = 1
```

On these tokens the iteration is the ordinary substitution

```text
A -> A C
B -> A C C
C -> B C
```

For example, the input token `B = 01` contributes an unmatched `0` followed by the replacement of `1`, giving `0 ++ 011 = 0011`, which is `A C C`. The Lean development proves this token simulation formally, rather than treating it as a visual pattern.

Let `a_n`, `b_n`, and `c_n` count the tokens `A`, `B`, and `C` after `n` iterations. The substitution gives

```text
a(n+1) = a(n) + b(n)
b(n+1) = c(n)
c(n+1) = a(n) + 2*b(n) + c(n)
```

and the bit length is

```text
L(n) = 2*a(n) + 2*b(n) + c(n).
```

Linear algebra on these four equations gives

```text
L(n+3) + L(n) = 2*L(n+2) + L(n+1),
```

which is the subtraction-free form of the conjectured recurrence.

The proof has no `sorry`, no `admit`, and no project-specific axioms. `#print axioms oeis_A286062_length_characterization` reports only Lean's standard logical axioms `propext` and `Quot.sound`.

## Reproduce the check

Install [elan](https://github.com/leanprover/elan), then run:

```sh
lake build
lake exe oeis-a286062-lean
```

Expected output:

```text
a(0) = 2
a(1) = 3
a(2) = 6
a(3) = 13
a(4) = 29
a(5) = 65
a(6) = 146
```

## Source-note

A286062 currently says “see A286939”, but A286939 is the fixed point for the different rule `1 -> 000`. The fixed point for the rule in this proof, `1 -> 011`, is A286059; A286059 explicitly conjectures that its iteration lengths are A286062.

This repository makes the proof public and reproducible. A correction and proof note was emailed to the OEIS administrators on November 26, 2026; the published entries remain unchanged until editorial review.
