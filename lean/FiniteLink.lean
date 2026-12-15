import Conditional
import BrocardSmall

/-- Identify the standalone recursive factorial with Mathlib's standard one. -/
theorem brocard_factorial (n : ℕ) : Brocard.factorial n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Brocard.factorial, Nat.factorial_succ, ih, Nat.mul_comm]

theorem brocard_small : OAI.NumberTheory.Beal.Cyclic.Brocard.Small := by
  intro n m hn he
  exact Brocard.brocard (m:=m) hn (by rw [brocard_factorial]; exact he)

theorem brocard_iff_of_global (hg : OAI.NumberTheory.Beal.Cyclic.Global
    OAI.NumberTheory.Beal.Cyclic.Shape.Local) (n : ℕ) :
    (∃ m : ℕ, n.factorial + 1 = m^2) ↔ n = 4 ∨ n = 5 ∨ n = 7 :=
  brocard_iff_of_global_small hg brocard_small n

#print axioms brocard_factorial
#print axioms brocard_small
#print axioms brocard_iff_of_global

