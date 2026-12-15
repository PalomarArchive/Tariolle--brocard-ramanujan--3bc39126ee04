"""Emit certificate data only, not a trusted part of the proof.
Lean checks each residue, each prime, every transition and the interval."""
from pathlib import Path
import math
out=Path('BrocardKernel')
out.mkdir(exist_ok=True)
def prime(p):return all(p%i for i in range(2,math.isqrt(p)+1))
ps=[p for p in range(1000003,1002500,4) if prime(p)][:32]
assert len(ps)==32
M=math.prod(ps);T=sum(p<<(20*i) for i,p in enumerate(ps))
pre=f"""import Init

/- A 25-bit certificate digit selects one of 32 primes by its low five bits.
The next 20 bits give a nonzero square root of the negative of n!+1.
All factorial residues are advanced together modulo the product bigM. -/
namespace BrocardKernel
def bigM : Nat := {M}
def mods : Nat := {T}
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
  | join {{n j k x y z : Nat}} : Cert n j x y → Cert j k y z → Cert n k x z
end BrocardKernel
"""
(out/'Base.lean').write_text(pre,encoding='utf-8',newline='\n')
def join(names):
 if len(names)==1:return names[0]
 m=len(names)//2
 return f'(.join {join(names[:m])} {join(names[m:])})'
f=math.factorial(8)
parts=[];imports=''
for b,lo in enumerate(range(8,1000000,1024*24)):
 hi=min(1000000,lo+1024*24)
 prefix=f"{b:02d}"
 begin=f
 body="import BrocardKernel.Base\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\nnamespace BrocardKernel\n"
 names=[]
 for low in range(lo,hi,1024):
  word=0
  start=f
  high=min(hi,low+1024)
  for n in range(low,high):
   for i,p in enumerate(ps):
    r=pow((-f-1)%p,(p+1)//4,p)
    if r and (r*r+f+1)%p==0:break
   else:raise ValueError(n)
   word+=(i+32*r)<<(25*(n-low))
   f=f*(n+1)%M
  name=f"row{low}";names.append(name)
  body+=f"private theorem {name} : Cert {low} {high} {start} {f} :=\n  Cert.chunk {low} {high-low} {start} {f} {hex(word)} (by decide +kernel)\n"
 name=f"part{prefix}";parts.append(name)
 body+=f"theorem {name} : Cert {lo} {hi} {begin} {f} :=\n  {join(names)}\nend BrocardKernel\n"
 (out/f'Part{prefix}.lean').write_text(body,encoding='utf-8',newline='\n')
 imports+=f"import BrocardKernel.Part{prefix}\n"
(out/'Certificate.lean').write_text(imports+f"""
namespace BrocardKernel
theorem complete : Cert 8 1000000 40320 {f} :=
  {join(parts)}
#print axioms complete
end BrocardKernel
""",encoding='utf-8',newline='\n')
print('Generated',len(parts),'parts; final residue',f,flush=True)
