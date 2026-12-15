"""Exact arithmetic for constants in SpectralPullback.txt (not the source theorem)."""
from fractions import Fraction as Q
a0=Q("0.29349")/2
a1=Q("0.107545")/2
a=(a0+a1)/2
gap=a-Q(1,12)
loss=[
    a+Q(5,26),2*a,
    3*(a-(Q(".09989")+Q(".04202"))/2),
    4*(a-(Q(".12199")+Q(".05112"))/2)]
assert all(x<y for x,y in zip(loss,map(Q,(".293",".201",".088",".055"))))
upper=Q(".293")+Q(".201")/2+Q(".055")/2
assert upper==Q(".421")
# log 2=2 atanh(1/3): geometric upper bound on the tail
A=sum(Q(2,(2*i+1)*3**(2*i+1)) for i in range(5))
B=A+Q(2,11*3**11)*Q(9,8)
assert Q(".693")<A<B<Q(".694")
# log 3 < 1.1, from the exponential Taylor series
from math import factorial
assert sum(Q("1.1")**i/factorial(i) for i in range(8))>3
assert Q(".75")*Q("1.1")<1
assert gap>Q(".01692")
margin=Q(".01692")*(27*Q(".693")-1)-upper*Q(".694")
assert margin>Q(".007")
assert Q(".494")*27*Q(".694")+3 < 2**27*Q(".001")
print("mean rate",a,"gap",gap)
print("loss ceilings by order 1, 2, 3, 4+:",loss)
print("central binomial coefficient",upper)
print("linear margin conservative",margin)
print("PASS")
