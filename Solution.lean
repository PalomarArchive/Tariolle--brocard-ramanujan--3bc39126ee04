/-
The statement of `Erdos398.erdos_398` below is taken unchanged from
FormalConjectures/ErdosProblems/398.lean in google-deepmind/formal-conjectures,
commit 24fc04406e4499e8d972cea132361e7fa540a082:

  Copyright 2025 The Formal Conjectures Authors.
  Licensed under the Apache License, Version 2.0.

Changes in this file: the import of FormalConjecturesUtil is replaced by the
project module Erdos398Pure, the `@[category research open, question, AMS 11]`
attribute and the module docstring are dropped, the theorem docstring is
rewritten, the placeholder proof is replaced by a complete proof, and `#print axioms` and `#check`
commands are added. The namespace, `open Nat` and the proposition are unchanged.
-/
module

public import Erdos398Pure

@[expose] public section

open Nat

namespace Erdos398

/-- Exact statement of Erdős Problem #398 from `google-deepmind/formal-conjectures`. -/
theorem erdos_398 : {n | ∃ m, n ! + 1 = m ^ 2} = {4, 5, 7} := by
  ext n
  simpa only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] using
    _root_.erdos_398 n

#print axioms erdos_398
#check @erdos_398

end Erdos398
