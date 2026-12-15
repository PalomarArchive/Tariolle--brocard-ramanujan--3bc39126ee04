module
public import PrimeBook
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.Beal.Cyclic.Brocard
open Shape Real
variable {n m : ℕ}

public lemma split_factorial (hn : 2 ≤ n) (he : n.factorial + 1 = m^2) :
    ∃ X : ℕ, 0 < X ∧ n.factorial = 4 * (X * (X+1)) ∧ PrimitiveSum X (X+1) 1 := by
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (by decide : 0 < 2) hn
  have hm : m = 2 * (m / 2) + 1 := by
    have t : m ^ 2 % 2 = 1 := by rw [← he,hk]; omega
    rw [sq,Nat.mul_mod] at t
    by_cases h : m % 2 = 0
    · simp [h] at t
    · omega
  let X := m / 2
  have hm' : m = 2 * X + 1 := hm
  have hf : n.factorial = 4 * (X * (X+1)) := by
    rw [hm'] at he
    exact Nat.add_right_cancel (he.trans (by ring))
  have hx : 0 < X := by
    by_contra! hz
    have eq : X = 0 := by omega
    apply n.factorial_ne_zero
    simp [hf,eq]
  exact ⟨X,hx,hf,hx,by omega,by omega,by simp [Nat.coprime_self_add_right],
    by simp, by simp, Or.inr (Or.inl rfl)⟩

public theorem obstruction (hg : Global Shape.Local)
    (hn : 15 ≤ n) (he : n.factorial + 1 = m^2) :
    ∃ X : ℕ, 0 < X ∧ n.factorial = 4 * (X * (X+1)) ∧
      0.464 * (log X + log ((X+1:ℕ):ℝ)) ≤
      2 * (max (log ((X+1:ℕ):ℝ) / 3) 10 + 2.333) +
      0.928 * log (primorial n) +
      0.536 * log ((n.choose (n/2) * (n+1) : ℕ) : ℝ) + 1.392 * log 3 := by
  obtain ⟨X,hx,hf,hs⟩ := split_factorial (by omega) he
  refine ⟨X,hx,hf,?_⟩
  have h := pair_bound hg hn hs hf
  rwa [logHt,max_eq_left (show 1 ≤ X+1 by omega),max_eq_right (show X ≤ X+1 by omega)] at h

@[expose] public def Endpoint : Prop :=
  ∀ {n X : ℕ}, 1000000 ≤ n → 0 < X → n.factorial = 4 * (X * (X+1)) →
    2 * (max (log ((X+1:ℕ):ℝ) / 3) 10 + 2.333) +
    0.928 * log (primorial n) +
    0.536 * log ((n.choose (n/2) * (n+1) : ℕ) : ℝ) + 1.392 * log 3 <
    0.464 * (log X + log ((X+1:ℕ):ℝ))

@[expose] public def Small : Prop :=
  ∀ {n m : ℕ}, n < 1000000 → n.factorial + 1 = m^2 → n = 4 ∨ n = 5 ∨ n = 7

public theorem bounded (hg : Global Shape.Local) (hend : Endpoint)
    (he : n.factorial + 1 = m^2) : n < 1000000 := by
  by_contra! hn
  obtain ⟨X,hx,hf,hs⟩ := obstruction hg (by omega) he
  exact not_lt.mpr hs (hend hn hx hf)

public theorem classification (hg : Global Shape.Local) (hend : Endpoint)
    (hs : Small) (n : ℕ) :
    (∃ m : ℕ, n.factorial + 1 = m^2) ↔ n = 4 ∨ n = 5 ∨ n = 7 := by
  constructor
  · rintro ⟨m,he⟩
    exact hs (bounded hg hend he) he
  · rintro (rfl | rfl | rfl)
    · exact ⟨5, by decide⟩
    · exact ⟨11, by decide⟩
    · exact ⟨71, by decide⟩

#print axioms obstruction
#print axioms classification
end OAI.NumberTheory.Beal.Cyclic.Brocard

