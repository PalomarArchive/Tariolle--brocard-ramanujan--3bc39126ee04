import Init

/-!
# L'équation n! + 1 = m² pour n < 1 000 000

Port privé pour Lean 4.34.1 de la version 4.19.0. Compilation avec `lean BrocardSmall.lean`.
Le seul calcul par `native_decide` est isolé dans `survivors_eq`.
-/

namespace Brocard

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => factorial n * (n + 1)

local notation:100 n "!" => factorial n

/-- On marque tous les carrés de 0 à (p - 1)² modulo p, y compris 0². -/
def squares (p : Nat) : Array Bool :=
  (List.range p).foldl (fun t x => t.setIfInBounds (x * x % p) true)
    (Array.replicate p false)

private theorem mark_spec (p r : Nat) (xs : List Nat) (a : Array Bool) (hr : r < a.size) :
    (xs.foldl (fun t x => t.setIfInBounds (x * x % p) true) a)[r]? = some true ↔
      a[r]? = some true ∨ ∃ x ∈ xs, x * x % p = r := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih _ (by simpa using hr)]
    have set_spec : (a.setIfInBounds (x * x % p) true)[r]? = some true ↔
        a[r]? = some true ∨ x * x % p = r := by
      by_cases h : x * x % p = r
      · simp [h, Array.getElem?_setIfInBounds_self, hr]
      · rw [Array.getElem?_setIfInBounds_ne h, or_iff_left h]
    rw [set_spec]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, or_assoc]

/-- Spécification exacte de la table des résidus carrés. -/
theorem squares_spec {p r : Nat} (hr : r < p) :
    (squares p)[r]? = some true ↔ ∃ x < p, x * x % p = r := by
  unfold squares
  rw [mark_spec _ _ _ _ (by simpa using hr)]
  simp [hr]

theorem square_passes {p : Nat} (hp : 0 < p) (m : Nat) :
    (squares p)[m ^ 2 % p]? = some true := by
  apply (squares_spec (Nat.mod_lt _ hp)).2
  exact ⟨m % p, Nat.mod_lt m hp, by rw [Nat.pow_two, ← Nat.mul_mod]⟩

/-- À l'indice i, r est i! modulo p. Seuls les non-carrés sont éliminés. -/
def scan (p : Nat) (sq : Array Bool) : Nat → Nat → Nat → Array Bool → Array Bool
  | 0, _, _, a => a
  | k + 1, i, r, a =>
    let next := if sq[(r + 1) % p]? = some true then a else a.setIfInBounds i false
    scan p sq k (i + 1) (r * (i + 1) % p) next

private theorem scan_preserves {n m p : Nat} (hp : 0 < p) (h : n ! + 1 = m ^ 2)
    (k i r : Nat) (a : Array Bool) (hr : r = i ! % p) (ha : a[n]? = some true) :
    (scan p (squares p) k i r a)[n]? = some true := by
  induction k generalizing i r a with
  | zero => exact ha
  | succ k ih =>
    rw [scan]
    apply ih
    · rw [hr, factorial, Nat.mod_mul_mod]
    · by_cases hi : i = n
      · subst i
        rw [hr, Nat.mod_add_mod, h, ite_eq_left (square_passes hp m)]
        exact ha
      · split
        · exact ha
        · exact (Array.getElem?_setIfInBounds_ne hi).trans ha

def sieve (bound : Nat) (ps : List Nat) (a : Array Bool) : Array Bool :=
  ps.foldl (fun t p => scan p (squares p) bound 0 (1 % p) t) a

private theorem sieve_preserves {n m : Nat} (h : n ! + 1 = m ^ 2)
    (bound : Nat) (ps : List Nat) (hp : ∀ p ∈ ps, 0 < p)
    (a : Array Bool) (ha : a[n]? = some true) :
    (sieve bound ps a)[n]? = some true := by
  induction ps generalizing a with
  | nil => exact ha
  | cons p ps ih =>
    simp only [List.forall_mem_cons] at hp
    exact ih hp.2 _ (scan_preserves hp.1 h bound 0 (1 % p) a rfl ha)

def survivors (bound : Nat) (ps : List Nat) : List Nat :=
  let a := sieve bound ps (Array.replicate bound true)
  (List.range bound).filter (fun n => a[n]? == some true)

/-- Toute solution sous la borne est conservée, pour tous modules positifs. -/
theorem sieve_sound {n m bound : Nat} (ps : List Nat) (hp : ∀ p ∈ ps, 0 < p)
    (hn : n < bound) (h : n ! + 1 = m ^ 2) : n ∈ survivors bound ps := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr hn, ?_⟩
  apply beq_iff_eq.mpr
  exact sieve_preserves h bound ps hp _ (by simp [hn])

/-- Les 22 premiers nombres premiers strictement supérieurs à 1 000 000. -/
def primes : List Nat := [
  1_000_003, 1_000_033, 1_000_037, 1_000_039, 1_000_081, 1_000_099,
  1_000_117, 1_000_121, 1_000_133, 1_000_151, 1_000_159, 1_000_171,
  1_000_183, 1_000_187, 1_000_193, 1_000_199, 1_000_211, 1_000_213,
  1_000_231, 1_000_249, 1_000_253, 1_000_273
]

-- Contrôle de la liste par divisions d'essai. Comme 1 001² > 1 000 273,
-- tout composé de cet intervalle possède un diviseur entre 2 et 1 000 inclus.
#guard primes.length == 22 &&
  ((List.range' 1_000_001 273).filter fun p =>
    (List.range' 2 999).all fun d => p % d != 0) == primes

/-- Le calcul porte sur les indices de 0 à 999 999 inclus. -/
theorem survivors_eq : survivors 1_000_000 primes = [4, 5, 7] := by
  native_decide

theorem brocard {n m : Nat} (hn : n < 1_000_000) (h : n ! + 1 = m ^ 2) :
    n = 4 ∨ n = 5 ∨ n = 7 := by
  have hn' := sieve_sound primes (by decide) hn h
  rw [survivors_eq] at hn'
  simpa using hn'

#print axioms sieve_sound
#print axioms survivors_eq
#print axioms brocard

end Brocard

