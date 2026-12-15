module
public import HeightBridge
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace OAI.NumberTheory.Beal.Cyclic.Brocard
open Shape Real
variable {n A J : ℕ}

lemma val_mul (h : PrimitiveSum A J 1) (hf : n.factorial = 4 * (A * J)) (p : ℕ) :
    n.factorial.factorization p =
    (if p = 2 then 2 else 0) + (A.factorization p + J.factorization p) := by
  have ha := h.a_pos.ne'
  have hj := h.b_pos.ne'
  rw [hf, Nat.factorization_mul (by decide) (mul_ne_zero ha hj),
      Nat.factorization_mul ha hj, show 4 = 2^2 from rfl, Nat.prime_two.factorization_pow]
  simp [Finsupp.single_apply, eq_comm]

lemma fac_ge {p k : ℕ} (hp : p.Prime) (hk : p*k ≤ n) :
    k ≤ n.factorial.factorization p := by
  have h := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero (p*k))
    (Nat.factorial_ne_zero n)).mpr (Nat.factorial_dvd_factorial hk) p
  rw [Nat.factorization_factorial_mul hp] at h
  omega

lemma small_vals (hn : 15 ≤ n) (h : PrimitiveSum A J 1)
    (hf : n.factorial = 4 * (A * J)) :
    2 ≤ A.factorization 2 + J.factorization 2 ∧
    5 ≤ A.factorization 3 + J.factorization 3 := by
  have h2 := fac_ge (n:=n) (k:=4) Nat.prime_two (by omega)
  have h3 := fac_ge (n:=n) (k:=5) Nat.prime_three (by omega)
  rw [val_mul h hf] at h2 h3
  norm_num at h2 h3
  omega

lemma prime_cost (hn : 15 ≤ n) (h : PrimitiveSum A J 1)
    (hf : n.factorial = 4 * (A * J)) (p : Nat.Primes) :
    let k := A.factorization p.val + J.factorization p.val
    (0 < k → 1 ≤ (primorial n).factorization p.val) ∧
    (k = 1 → 1 ≤ (n.choose (n/2) * (n+1)).factorization p.val) := by
  have hp := p.property
  have aux := val_mul h hf p.val
  have small : 0 < A.factorization p.val + J.factorization p.val → p.val ≤ n := by
    intro hk
    by_contra! hnp
    rw [Nat.factorization_factorial_eq_zero_of_lt hnp] at aux
    omega
  constructor
  · intro hk
    exact hp.factorization_pos_of_dvd (primorial_ne_zero _) (hp.dvd_primorial_iff.mpr (small hk))
  · intro h1
    have pne : p.val ≠ 2 := by
      intro pe
      have hh := (small_vals hn h hf).1
      rw [pe] at h1
      omega
    rw [ite_eq_right pne, zero_add, h1] at aux
    have low : n/2 < p.val := by
      by_contra! hp'
      have := fac_ge (n:=n) (k:=2) hp (by omega)
      omega
    have lim := small (by omega)
    have hpos := Nat.choose_pos (show n/2 ≤ n by omega)
    apply hp.factorization_pos_of_dvd (by positivity)
    by_cases hc : n - n/2 < p.val
    · exact dvd_mul_of_dvd_left (hp.dvd_choose low hc lim) _
    · apply dvd_mul_of_dvd_right
      exact ⟨2, by omega⟩

lemma numerical_cost (p : Nat.Primes) (k a b : ℕ)
    (ha : 0 < k → 1 ≤ a) (hb : k = 1 → 1 ≤ b) :
    0.464 * (k:ℝ) - 0.928 * a - 0.536 * b - 1.392 * (if p.val = 3 then 1 else 0) ≤
      gain p true k + gain p false k := by
  have ha0 : (0:ℝ) ≤ a := by positivity
  have hb0 : (0:ℝ) ≤ b := by positivity
  by_cases hk0 : k = 0
  · subst k
    by_cases hp : p.val = 3 <;> norm_num [gain,hp] <;> linarith
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha (by omega)
  by_cases hk1 : k = 1
  · have h2 : (1:ℝ) ≤ b := by exact_mod_cast hb hk1
    subst k
    by_cases hp : p.val = 3 <;> norm_num [gain,hp] <;> linarith
  by_cases hp : p.val = 3 <;> norm_num [gain, rate, hp, hk0, hk1] <;> linarith

lemma pair_cost (hn : 15 ≤ n) (h : PrimitiveSum A J 1)
    (hf : n.factorial = 4 * (A * J)) (p : Nat.Primes) :
    0.464 * ((A.factorization p.val : ℝ) + J.factorization p.val) -
      0.928 * (primorial n).factorization p.val -
      0.536 * (n.choose (n/2) * (n+1)).factorization p.val -
      1.392 * (if p.val = 3 then 1 else 0) ≤
      contribution A J p + contribution J A p := by
  have ⟨ha,hb⟩ := prime_cost hn h hf p
  have cost := numerical_cost p _ _ _ ha hb
  push_cast at cost
  by_cases pa : p.val ∣ A
  · have pj : ¬p.val ∣ J := fun hj =>
      p.property.not_dvd_one (h.ab.gcd_eq_one ▸ Nat.dvd_gcd pa hj)
    simpa [contribution, Nat.factorization_eq_zero_of_not_dvd pj,
      show gain p false 0 = 0 from rfl, show gain p true 0 = 0 from rfl] using cost
  · simpa [contribution, Nat.factorization_eq_zero_of_not_dvd pa,
      show gain p false 0 = 0 from rfl, show gain p true 0 = 0 from rfl,
      add_comm] using cost

lemma compare {f g : Nat.Primes → ℝ} {a b : ℝ}
    (hf : HasPrimeSum f a) (hg : HasPrimeSum g b) (h : ∀ p, f p ≤ g p) : a ≤ b := by
  rw [← hf.eq, ← hg.eq, primeSum, primeSum]
  refine finsum_le_finsum (hf.fin.mul_left _) (hg.fin.mul_left _) ?_
  intro p
  exact mul_le_mul_of_nonneg_right (h p) (log_nonneg (by exact_mod_cast p.property.one_le))

public theorem pair_bound (hg : Global Shape.Local)
    (hn : 15 ≤ n) (h : PrimitiveSum A J 1)
    (hf : n.factorial = 4 * (A * J)) :
    0.464 * (log A + log J) ≤
      2 * (max (logHt A J 1 / 3) 10 + 2.333) +
      0.928 * log (primorial n) +
      0.536 * log ((n.choose (n/2) * (n+1) : ℕ) : ℝ) + 1.392 * log 3 := by
  have hp := ((((HasPrimeSum.factorization A).add (HasPrimeSum.factorization J)).const_mul 0.464).sub
    ((HasPrimeSum.factorization (primorial n)).const_mul 0.928))
  have hs := (hp.sub ((HasPrimeSum.factorization (n.choose (n/2) * (n+1))).const_mul 0.536)).sub
    (HasPrimeSum.three.const_mul 1.392)
  have hf1 : HasPrimeSum (contribution A J) (primeSum (contribution A J)) :=
    ⟨finite_contribution A J, rfl⟩
  have hf2 : HasPrimeSum (contribution J A) (primeSum (contribution J A)) :=
    ⟨finite_contribution J A, rfl⟩
  have hsum := compare hs (hf1.add hf2) (pair_cost hn h hf)
  obtain ⟨h2,h3⟩ := small_vals hn h hf
  have hleft := height_of_global hg h (by omega) h3
  have hright := height_of_global hg h.bac (by omega) (by omega)
  have eq : logHt J A 1 = logHt A J 1 := by rw [logHt,logHt,max_left_comm]
  rw [eq] at hright
  linarith

#print axioms pair_bound
end OAI.NumberTheory.Beal.Cyclic.Brocard

