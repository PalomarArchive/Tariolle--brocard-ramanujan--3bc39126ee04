import Erdos398Pure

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
