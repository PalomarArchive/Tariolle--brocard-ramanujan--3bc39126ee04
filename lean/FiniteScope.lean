import FiniteLink

#check @brocard_bound_of_global
#check @brocard_small
#check @brocard_iff_of_global
#print OAI.NumberTheory.Beal.Cyclic.Brocard.Small
#print Brocard.survivors_eq._native.native_decide.ax_1_1
#print Brocard.survivors_eq

example (hg : OAI.NumberTheory.Beal.Cyclic.Global OAI.NumberTheory.Beal.Cyclic.Shape.Local)
    (n : ℕ) : IsSquare (n.factorial + 1) ↔ n = 4 ∨ n = 5 ∨ n = 7 := by
  simpa only [IsSquare, sq] using brocard_iff_of_global hg n

