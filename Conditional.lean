module

public import LargeReduce
public import BrocardEndpoint

@[expose] public section

open OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Brocard

/-- Entire large case conditional on the public typed global spectral inequality. -/
theorem brocard_bound_of_global (hg : Global Shape.Local)
    {n m : ℕ} (he : n.factorial + 1 = m^2) : n < 1000000 :=
  bounded hg @brocard_endpoint he

theorem brocard_iff_of_global_small (hg : Global Shape.Local) (hs : Small) (n : ℕ) :
    (∃ m : ℕ, n.factorial + 1 = m^2) ↔ n = 4 ∨ n = 5 ∨ n = 7 :=
  classification hg @brocard_endpoint hs n

#print axioms brocard_bound_of_global
#print axioms brocard_iff_of_global_small

