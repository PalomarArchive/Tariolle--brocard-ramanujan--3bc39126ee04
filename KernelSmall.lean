module

public import KernelSound
public import BrocardKernel.Certificate

@[expose] public section

namespace BrocardKernel

private theorem early :
    ∀ i : Fin 8, ∀ j : Fin 72, i.val.factorial + 1 = j.val^2 →
      i.val = 4 ∨ i.val = 5 ∨ i.val = 7 := by
  decide +kernel

theorem finite {n m : ℕ} (hn : n < 1000000) (he : n.factorial + 1 = m^2) :
    n = 4 ∨ n = 5 ∨ n = 7 := by
  by_cases h : n < 8
  · have hm : m < 72 := by
      by_contra! h72
      have hh := Nat.pow_le_pow_left h72 2
      have h7 : n.factorial ≤ 5040 :=
        (Nat.factorial_le (show n ≤ 7 by omega)).trans (by decide)
      omega
    exact early ⟨n,h⟩ ⟨m,hm⟩ he
  · have hz := complete.sound (by decide)
    exact (hz.2 (by omega : 8 ≤ n) hn he).elim

#print axioms early
#print axioms complete
#print axioms finite
#check @finite
end BrocardKernel

