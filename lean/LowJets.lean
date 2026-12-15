module
import all OAI.NumberTheory.Beal.Cyclic.DegreeSixBound
public import OAI.NumberTheory.Beal.Cyclic.Local
public import OAI.NumberTheory.Beal.Cyclic.PrimeSum
public import OAI.NumberTheory.Beal.Cyclic.Score
public import OAI.NumberTheory.Beal.PrimitiveSum
public import OAI.NumberTheory.Beal.Jets.Peel
import OAI.NumberTheory.Beal.Numerics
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

lemma weakRoot (hX : X.natAbs = A) (ha : 0 < A) (hx : x^2 = X) :
    JExact x ((A.factorization p.val : ℝ)/2) ((A.factorization p.val : ℝ)/2 - 1 - w p) := by
  have hh := int_exact p hX ha
  rw [← hx] at hh
  simpa only [Nat.cast_ofNat] using hh.of_pow (two p)

lemma coarseRoot (hX : X.natAbs = A) (ha : 0 < A) (hx : x^2 = X) :
    JBound x 0 (-1 - w p) := by
  have h := weakRoot (p:=p) hX ha hx
  exact h.bound.mono (by positivity) (by linarith [(show (0:ℝ) ≤ A.factorization p.val by positivity)])

lemma weakTwoDiv {m : ℝ} (h : JExact x (m/2) (m/2 - 1 - w p))
    (hy : JExact y 0 (-1 - w p)) : JBound (2*x/y) (m/2) (m/2 - 1) := by
  have h₂ := ((JBound.natCast (p:=p.val) 2).exact (two p))
  rw [Nat.cast_ofNat] at h₂
  apply ((h₂.mul h).div hy).bound.mono (by linarith [w_bounds p])
  simp only [neg_zero, zero_add]
  exact le_min (by linarith) (le_min (by linarith) (by linarith))

/-- Uniform two-sided jet, valid also at valuation one and at 2. -/
public theorem jets (h : PrimitiveSum A J 1) (hX : X.natAbs = A) (hY : Y.natAbs = J)
    (hd : Y-X = (1:ℕ)) (hx : x^2 = X) (hy : y^2 = Y) :
    VExact p.val (y+x) 0 ∧ VExact p.val (y-x) 0 ∧
    JBound ((y+x)/(y-x) - 1) ((A.factorization p.val : ℝ)/2)
      ((A.factorization p.val : ℝ)/2 - 1) ∧
    JBound ((y+x)/(y-x) - -1) ((J.factorization p.val : ℝ)/2)
      ((J.factorization p.val : ℝ)/2 - 1) := by
  have ha := coarseRoot (p:=p) hX h.a_pos hx
  have hb := coarseRoot (p:=p) hY h.b_pos hy
  have hc : (y+x)*(y-x) = 1 := by rw [← sq_sub_sq, hy, hx, ← Int.cast_sub, hd]; simp
  have ht' := hb.sub ha
  obtain ⟨hr, ht⟩ := unit_factors (p:=p) (x:=y+x) (y:=y-x)
    (by rw [hc]; exact JExact.one.val) (hb.add ha).val ht'.val
  have ht'' := ht'.exact ht
  refine ⟨hr,ht,?_,?_⟩
  · rw [show (y+x)/(y-x) - 1 = 2*x/(y-x) by field_simp [ht.ne]; ring]
    exact weakTwoDiv (weakRoot hX h.a_pos hx) ht''
  · rw [show (y+x)/(y-x) - -1 = 2*y/(y-x) by field_simp [ht.ne]; ring]
    exact weakTwoDiv (weakRoot hY h.b_pos hy) ht''

@[expose] public def rate (s : Bool) : ℝ := if s then 0.309 else 0.155

lemma rate_ok (s : Bool) : 2 * rate s ≤ score 4 (hex.weightLog s) 1 1 := by
  cases s <;> simp only [rate, score, weightLog, Bool.false_eq_true, ite_false, ite_true] <;> beal_num

/-- This avoids any Full condition, including for primes dividing exactly once. -/
@[expose] public def gain (p : Nat.Primes) (s : Bool) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k = 1 then -1/2 else
  rate s * ((k:ℝ) - 2 - if p.val = 3 then 3 else 0)

public theorem marked (s : Bool) {k : ℕ} (hk : 0 < k) (h3 : p.val = 3 → 5 ≤ k)
    (h : JBound (x - ε s) ((k:ℝ)/2) ((k:ℝ)/2 - 1)) :
    hex.Local p 4 x (gain p s k) := by
  rw [gain, ite_eq_right hk.ne']
  by_cases hp : p.val = 3
  · have hk' : (5:ℝ) ≤ k := by exact_mod_cast h3 hp
    rw [ite_eq_right (show k ≠ 1 by have := h3 hp; omega), ite_eq_left hp]
    refine Local.scaled s ((k:ℝ)/2 - 5/2) 1 (2 * rate s) h ?_
      (by linarith) (by norm_num) le_rfl ?_ ?_ (rate_ok s) ?_
    · norm_num [vd, wild, n, hp]; linarith
    · cases s <;> norm_num [depth, vd, vf, wild, n, hp] <;> linarith
    · cases s <;> norm_num [depth, vd, vf, wild, n, hp] <;> linarith
    · cases s <;> norm_num [rate, vd, vf, wild, n, hp] <;> linarith
  · rw [ite_eq_right hp]
    by_cases h1 : k = 1
    · rw [ite_eq_left h1]
      refine .light s h ?_ ?_
      · norm_num [h1, vd, wild, n, hp]
      · cases s <;> norm_num [h1, depth, vd, vf, wild, n, hp]
    rw [ite_eq_right h1]
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    refine Local.scaled s ((k:ℝ)/2 - 1) 1 (2 * rate s) h ?_
      (by linarith) (by norm_num) le_rfl ?_ ?_ (rate_ok s) ?_
    · norm_num [vd, wild, n, hp]; linarith
    · cases s <;> norm_num [depth, vd, vf, wild, n, hp]
    · cases s <;> norm_num [depth, vd, vf, wild, n, hp]
    · cases s <;> norm_num [rate, vd, vf, wild, n, hp] <;> linarith

#print axioms jets
#print axioms marked
end OAI.NumberTheory.Beal.Cyclic.Brocard

