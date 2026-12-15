from fractions import Fraction as Q
from math import factorial
# Directed rational log bounds via the atanh series
def logbounds(x):
    y = (x-1)/(x+1)
    assert 0 < y < 1
    k = 20
    b = 2*sum(y**(2*i+1)/(2*i+1) for i in range(k))
    return b, b + 2*y**(2*k+1)/(2*k+1)/(1-y*y)
lo2,hi2 = logbounds(Q(2))
lox,hix = logbounds(Q(5,4))
lo = 6*(3*lo2+lox)
hi = 6*(3*hi2+hix)
g = Q(232,1000)
N = 1000000
assert ((3*Q(309,1000)+1)/2)**8 < Q(3,4)
assert ((3*Q(155,1000)+1)/2)**8 < Q(1,12)
assert (g-Q(1,6))*(lo-1)/2 > Q(418,1000)
assert Q(598,1000)*hi2 + (Q(134,1000)*hi+11)/N < Q(416,1000)
print("PASS: elementary constants")
alive = bytearray([1])*N
rows = [[1000003,500786],[1000033,249808],[1000037,124762],[1000039,62372],[1000081,31276],[1000099,15725],[1000117,7896],[1000121,3959],[1000133,1978],[1000151,1011],[1000159,504],[1000171,264],[1000183,129],[1000187,64],[1000193,35],[1000199,17],[1000211,7],[1000213,6],[1000231,5],[1000249,4],[1000253,4],[1000273,3]]
for q, expected in rows:
    squares = bytearray(q)
    for i in range(q//2+1):
        squares[i*i%q] = 1
    f = 1
    for n in range(N):
        if n: f=f*n%q
        if alive[n]: alive[n]=squares[(f+1)%q]
    count = sum(alive)
    print(q,count)
    assert count == expected
assert [i for i in range(N) if alive[i]] == [4,5,7]
for n,m in [(4,5),(5,11),(7,71)]: assert factorial(n)+1 == m*m
print("PASS: survivors 4, 5, 7 only")
