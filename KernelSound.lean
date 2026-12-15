module

public import BrocardKernel.Base
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

/- The correctness of the finite certificate. No native computation is used.
   A digit produces w² ≡ -(n!+1) mod p with p prime, p ≡ 3 mod 4, w ≠ 0.
   A second square n!+1 would make -1 a square modulo p. -/
namespace BrocardKernel
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

def validPrime (p : ℕ) : Bool :=
  bigM % p == 0 && p % 4 == 3 && 2 < p && p < 1001 * 1001 &&
    (List.range' 2 999).all (fun i => p % i != 0)

private theorem checked : (List.range 32).all (fun i => validPrime (primeFor i)) = true := by
  decide +kernel

theorem facts (w : ℕ) :
    (primeFor w).Prime ∧ primeFor w % 4 = 3 ∧ primeFor w ∣ bigM ∧ 2 < primeFor w := by
  have h := List.all_eq_true.mp checked (w % 32) (List.mem_range.mpr (Nat.mod_lt w (by decide)))
  have eq : primeFor (w % 32) = primeFor w := by simp [primeFor]
  rw [eq] at h
  simp only [validPrime,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩ := h
  refine ⟨Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩,h1,Nat.dvd_of_mod_eq_zero h0,h2⟩
  intro i hi hle hdiv
  have hlim : Nat.sqrt (primeFor w) < 1001 := Nat.sqrt_lt.mpr h3
  have hm : i ∈ List.range' 2 999 := by simp; omega
  specialize h4 i hm
  simp [Nat.mod_eq_zero_of_dvd hdiv] at h4

theorem negOne {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (hp2 : 2 < p)
    {x : ZMod p} (hx : x^2 = -1) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : x ≠ 0 := by
    intro h
    simp [h] at hx
  have ht := ZMod.pow_card_sub_one_eq_one hn
  have he : p - 1 = 2 * (2 * (p / 4) + 1) := by omega
  rw [he,pow_mul,hx,pow_succ,pow_mul] at ht
  have hterr : (-1 : ZMod p) = 1 := by simpa using ht
  have hmod : p ∣ 2 := by
    apply (ZMod.natCast_eq_zero_iff 2 p).mp
    rw [Nat.cast_ofNat,show (2:ZMod p) = 1 + 1 from one_add_one_eq_two.symm]
    exact neg_eq_iff_add_eq_zero.mp hterr
  exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hmod)

theorem noSquare {i w m : ℕ} (h : test (i.factorial % bigM) w = true)
    (he : i.factorial + 1 = m^2) : False := by
  let p := primeFor w
  let a := (w >>> 5) % 1048576
  obtain ⟨hp,hp3,hpm,hp2⟩ := facts w
  let _ : Fact p.Prime := ⟨hp⟩
  change (((i.factorial % bigM + 1 + a*a) % p == 0) && (0 < a && a < p)) = true at h
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have ha : (a : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun hd => not_le_of_gt h.2.2 (Nat.le_of_dvd h.2.1 hd)
  have hc : ((i.factorial % bigM : ℕ) : ZMod p) = (i.factorial : ZMod p) := by
    rw [← ZMod.natCast_mod (i.factorial % bigM) p, Nat.mod_mod_of_dvd _ hpm, ZMod.natCast_mod]
  have hz : (m : ZMod p)^2 + (a : ZMod p)^2 = 0 := by
    have hh := (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero h.1)
    rw [Nat.cast_add,Nat.cast_add,hc,← Nat.cast_add,he,Nat.cast_pow,Nat.cast_mul,← sq] at hh
    exact hh
  apply negOne hp hp3 hp2 (x := (m : ZMod p) / (a : ZMod p))
  rw [div_pow,div_eq_iff (pow_ne_zero 2 ha),neg_one_mul]
  exact eq_neg_of_add_eq_zero_left hz

def Safe (start stop x y : ℕ) : Prop :=
  x = start.factorial % bigM →
    y = stop.factorial % bigM ∧
      ∀ {i m : ℕ}, start ≤ i → i < stop → i.factorial + 1 ≠ m^2

theorem scan_sound {k n x w y : ℕ} (h : scan k n x w y = true) :
    Safe n (n+k) x y := by
  induction k generalizing n x w with
  | zero =>
    simp only [scan,beq_iff_eq] at h
    intro hx
    refine ⟨h.symm.trans hx,?_⟩
    intro i m hi hj
    omega
  | succ k ih =>
    rw [scan,Bool.and_eq_true] at h
    intro hx
    have hnext : x * (n+1) % bigM = (n+1).factorial % bigM := by
      rw [hx,Nat.mod_mul_mod,Nat.factorial_succ,Nat.mul_comm]
    obtain ⟨hy,hz⟩ := ih h.2 hnext
    rw [show n+(k+1)=n+1+k by omega]
    refine ⟨hy,?_⟩
    intro i m hi hj he
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact noSquare (hx ▸ h.1) he
    · exact hz hi hj he

theorem Cert.sound {start stop x y : ℕ} (h : Cert start stop x y) :
    Safe start stop x y := by
  induction h with
  | chunk n k x y w ok => exact scan_sound ok
  | @join n j k x y z _ _ h1 h2 =>
    intro hx
    obtain ⟨hy,h₁⟩ := h1 hx
    obtain ⟨hz,h₂⟩ := h2 hy
    refine ⟨hz,?_⟩
    intro i m hi hk
    rcases Nat.lt_or_ge i j with hj | hj
    · exact h₁ hi hj
    · exact h₂ hj hk

#print axioms checked
#print axioms Cert.sound
end BrocardKernel

