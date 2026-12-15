import BrocardBound
import FiniteLink

/-- The Brocard–Ramanujan classification. The finite sieve uses native_decide
    only for the equality of its survivor list. -/
theorem erdos_398 (n : ℕ) :
    (∃ m : ℕ, n.factorial + 1 = m^2) ↔ n = 4 ∨ n = 5 ∨ n = 7 :=
  brocard_iff_of_small brocard_small n

theorem erdos_398_isSquare (n : ℕ) :
    IsSquare (n.factorial + 1) ↔ n = 4 ∨ n = 5 ∨ n = 7 := by
  simpa only [IsSquare, sq] using erdos_398 n

#print axioms brocard_bound
#print axioms Brocard.sieve_sound
#print axioms Brocard.survivors_eq
#print axioms erdos_398
#print axioms erdos_398_isSquare


#check @erdos_398
#check @erdos_398_isSquare
