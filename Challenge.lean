/-
The statement of `Erdos398.erdos_398` below is taken unchanged from
FormalConjectures/ErdosProblems/398.lean in google-deepmind/formal-conjectures,
commit 24fc04406e4499e8d972cea132361e7fa540a082:

  Copyright 2025 The Formal Conjectures Authors.
  Licensed under the Apache License, Version 2.0.

Changes in this file: the import of FormalConjecturesUtil is replaced by three
Mathlib imports, `@[expose]` and the `@[category research open, question, AMS 11]`
attribute are dropped, and the docstrings are rewritten. The namespace,
`open Nat` and the proposition are unchanged.

Mathlib.Algebra.Group.Nat.Defs makes `m ^ 2` elaborate with Mathlib's monoid
power instance on ℕ, as it does when all of Mathlib is imported and in
Solution.lean. Without it the core instance is chosen, and Comparator rejects
the two statements as different terms.
-/
module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Algebra.Group.Nat.Defs

public section

/-!
# Brocard–Ramanujan (Erdős #398)

For natural numbers, including zero, the equation n! + 1 = m² has a
solution in m precisely for the three indices 4, 5 and 7.
The existential quantifier is over natural numbers; there is no bound on n.
-/

open Nat
namespace Erdos398

/-- All indices for which one more than a factorial is a square. -/
theorem erdos_398 : {n | ∃ m, n ! + 1 = m ^ 2} = {4, 5, 7} := by
  sorry

end Erdos398
