module

public import Init

@[expose] public section

/- A 25-bit certificate digit selects one of 32 primes by its low five bits.
The next 20 bits give a nonzero square root of the negative of n!+1.
All factorial residues are advanced together modulo the product bigM. -/
namespace BrocardKernel
def bigM : Nat := 1014544332847215324444267127588651960810703896027679137248283649626474862040208976111031886478717246374192118048577018829345238198916297707360028976538497195229908745448573367077267150991024037
def mods : Nat := 4355085235197841668573491238580541002071758051520896802995475071615316533614350387347064708569059023449967161518788760439244080707623123298328896346849114036461384753490485619194532267548426819
def primeFor (w : Nat) : Nat := (mods >>> (w % 32 * 20)) % 1048576
def test (f w : Nat) : Bool :=
  let p := primeFor w
  let a := (w >>> 5) % 1048576
  ((f + 1 + a*a) % p == 0) && (0 < a && a < p)
def scan : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, x, _, y => x == y
  | k + 1, n, x, w, y =>
    test x w && scan k (n+1) (x*(n+1) % bigM) (w >>> 25) y

/-- A chain of fully checked segments from initial to final residue.
The end index is excluded. -/
inductive Cert : Nat → Nat → Nat → Nat → Prop
  | chunk (n k x y w : Nat) (ok : scan k n x w y = true) : Cert n (n+k) x y
  | join {n j k x y z : Nat} : Cert n j x y → Cert j k y z → Cert n k x z
end BrocardKernel
