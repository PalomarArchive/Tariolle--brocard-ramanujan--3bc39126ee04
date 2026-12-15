module
public import LowJets
import all OAI.NumberTheory.Beal.Cyclic.DegreeSixBound
import OAI.NumberTheory.Beal.Cyclic.Shape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace OAI.NumberTheory.Beal.Cyclic.Brocard
open Shape DegreeSix Real

variable {p : Nat.Primes} {x y : PadicAlgCl p.val} {X Y : ℤ} {A J : ℕ}

lemma unitRoot (hX : X.natAbs = A) (ha : 0 < A) (hx : x^2 = X)
    (pa : A.factorization p.val = 0) (p2 : p.val ≠ 2) : JExact x 0 0 := by
  have hh := int_exact p hX ha
  rw [pa, Nat.cast_zero] at hh
  have hu : JExact (x^2) 0 (0-0) := by
    rw [hx, sub_zero]
    exact (JBound.intCast X).exact hh.val
  simpa [w, p2] using hu.of_pow (two p)

@[expose] public def contribution (A J : ℕ) (p : Nat.Primes) : ℝ :=
  gain p true (A.factorization p.val) + gain p false (J.factorization p.val)

public lemma finite_contribution (A J : ℕ) : (contribution A J).HasFiniteSupport := by
  refine ((HasPrimeSum.factorization A).fin.union (HasPrimeSum.factorization J).fin).subset ?_
  intro p h
  by_contra he
  simp [Function.mem_support] at he
  exact h (by simp [contribution, gain, he.1, he.2])

public theorem oriented_local (h : PrimitiveSum A J 1)
    (h2 : 1 ≤ A.factorization 2 + J.factorization 2)
    (h3 : 5 ≤ A.factorization 3 + J.factorization 3)
    (hX : X.natAbs = A) (hY : Y.natAbs = J)
    (hd : Y-X = (1:ℕ)) (hx : x^2 = X) (hy : y^2 = Y) :
    hex.Local p 4 ((y+x)/(y-x)) (contribution A J p) ∧ hex.padMin (y+x) (y-x) = 0 := by
  obtain ⟨hr, ht, near, far⟩ := jets (p:=p) h hX hY hd hx hy
  refine ⟨?_, by rw [padMin,hr.padVal,ht.padVal,min_self,mul_zero]⟩
  have hp3 : p.val = 3 → 5 ≤ A.factorization p.val + J.factorization p.val := by
    intro hp; rwa [hp]
  unfold contribution
  by_cases pa : p.val ∣ A
  · have pj : ¬p.val ∣ J := fun hj =>
      p.property.not_dvd_one (h.ab.gcd_eq_one ▸ Nat.dvd_gcd pa hj)
    rw [Nat.factorization_eq_zero_of_not_dvd pj] at hp3 ⊢
    rw [show gain p false 0 = 0 from rfl, add_zero]
    exact marked true (p.property.factorization_pos_of_dvd h.a_pos.ne' pa)
      (by simpa using hp3) near
  have pa' := Nat.factorization_eq_zero_of_not_dvd pa
  rw [pa'] at hp3 ⊢
  rw [show gain p true 0 = 0 from rfl, zero_add]
  by_cases pj : p.val ∣ J
  · exact marked false (p.property.factorization_pos_of_dvd h.b_pos.ne' pj)
      (by simpa using hp3) far
  have pj' := Nat.factorization_eq_zero_of_not_dvd pj
  have p3 : p.val ≠ 3 := by rw [pj'] at hp3; omega
  have p2 : p.val ≠ 2 := by
    intro pe; rw [pe] at pa' pj'; omega
  have hu := (unitRoot hX h.a_pos hx pa' p2).bound
  have hv := (unitRoot hY h.b_pos hy pj' p2).bound
  have hz : JExact ((y+x)/(y-x)) 0 (0-0) := by
    simpa using ((hv.add hu).exact hr).div ((hv.sub hu).exact ht)
  rw [pj', show gain p false 0 = 0 from rfl]
  exact Local.inactive hz le_rfl (by norm_num [vd,wild,n,p3])

/-- Only the global spectral inequality is assumed. The low-order places are
    included; neither A nor J is required to be powerful. -/
public theorem height_of_global (hg : Global Shape.Local)
    (h : PrimitiveSum A J 1) (h2 : 1 ≤ A.factorization 2 + J.factorization 2)
    (h3 : 5 ≤ A.factorization 3 + J.factorization 3) :
    primeSum (contribution A J) ≤ max (logHt A J 1 / 3) 10 + 2.333 := by
  obtain ⟨X, Y, hX, hY, hd⟩ := signed h
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 2 by decide)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 2 by decide)
  obtain ⟨ω, hω⟩ := hex.exists_root Qbar
  obtain ⟨R, card, mem, stable, avoid⟩ :=
    envelope ω hx hy (by have := h.a_pos; omega) (by have := h.b_pos; omega)
      (by have := h.c_pos; omega)
  let L := max (logHt A J 1 / 3) 10
  have hb : primeSum (contribution A J) ≤
      log 2 + L + hex.delta + max 0 (log ((hex.n : ℝ)*R.card/2) + budget 4) := by
    apply hg hex ω R (fun _ : Unit ↦ y+x) (fun _ ↦ y-x) 4 _ (contribution A J)
      (fun _ ↦ 0) hω stable avoid (fun _ ↦ mem) (by norm_num)
      (finite_contribution A J) HasPrimeSum.zero.fin
    · intro _ σ
      rw [map_add, map_sub]
      exact (arch h hX hY hd (by rw [← map_pow, hx, map_intCast])
        (by rw [← map_pow, hy, map_intCast])).trans (add_le_add le_rfl (le_max_left ..))
    · intro q σ
      simp only [map_add, map_sub]
      obtain ⟨loc, pad⟩ := oriented_local (p:=q) (x:=σ x) (y:=σ y) h h2 h3 hX hY hd
        (by rw [← map_pow, hx, map_intCast]) (by rw [← map_pow, hy, map_intCast])
      exact ⟨fun _ ↦ contribution A J q, fun _ ↦ ⟨loc, pad.le⟩, by simp [pad]⟩
    · have hL : 10 ≤ L := le_max_right ..
      rw [HasPrimeSum.zero.eq]
      linarith [log_pos (show (1:ℝ) < 2 by norm_num)]
  rw [card, show (hex.n : ℝ)*((2:ℕ):ℝ)/2 = 3 by norm_num [n]] at hb
  change _ ≤ L + _
  linarith [overhead, log_pos (show (1:ℝ) < 3 by norm_num)]

#print axioms oriented_local
#print axioms height_of_global
end OAI.NumberTheory.Beal.Cyclic.Brocard

