module

public import Conditional
public import OAI.NumberTheory.Beal.SpectralBound.Inequality
public import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
public import OAI.NumberTheory.Beal.Cyclic.Bridge

@[expose] public section

open OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Brocard

/-- The actual public proof of the global inequality on the cyclic local predicate. -/
theorem brocard_global : Global Shape.Local :=
  global_of_spectral @Spectral.inequality localBridge

/-- Every natural-number solution lies below one million. -/
theorem brocard_bound {n m : ℕ} (he : n.factorial + 1 = m^2) : n < 1000000 :=
  brocard_bound_of_global brocard_global he

/-- Only the finite sieve remains as an explicit input to this theorem. -/
theorem brocard_iff_of_small (hs : Small) (n : ℕ) :
    (∃ m : ℕ, n.factorial + 1 = m^2) ↔ n = 4 ∨ n = 5 ∨ n = 7 :=
  brocard_iff_of_global_small brocard_global hs n

#print axioms Spectral.inequality
#print axioms brocard_global
#print axioms brocard_bound
#print axioms brocard_iff_of_small


#check @brocard_bound
#check @brocard_global
