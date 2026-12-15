module

public import BrocardBound
public import KernelSmall

@[expose] public section

/-- Brocard–Ramanujan, Erdős #398. Both the analytical bound and
the finite certificate are checked without native_decide. -/
theorem erdos_398 (n : ℕ) :
    (∃ m : ℕ, n.factorial + 1 = m^2) ↔ n = 4 ∨ n = 5 ∨ n = 7 :=
  brocard_iff_of_small (@BrocardKernel.finite) n

theorem erdos_398_isSquare (n : ℕ) :
    IsSquare (n.factorial + 1) ↔ n = 4 ∨ n = 5 ∨ n = 7 := by
  simpa only [IsSquare, sq] using erdos_398 n

theorem erdos_398_set : {n : ℕ | IsSquare (n.factorial + 1)} = {4,5,7} := by
  ext n
  simpa only [Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff] using
    erdos_398_isSquare n

#print axioms brocard_bound
#print axioms BrocardKernel.complete
#print axioms BrocardKernel.finite
#print axioms erdos_398
#print axioms erdos_398_isSquare
#print axioms erdos_398_set
#check @erdos_398
#check @erdos_398_isSquare
#check @erdos_398_set

