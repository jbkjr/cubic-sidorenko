"""Small sanity tests: matching estimate (exact expectation over all bijections), contraction algebra, exponent 126."""
import random
from itertools import permutations,combinations as co
from math import prod,factorial
random.seed(4)
worst=0
for _ in range(300):
    k=random.choice((2,3));N=random.randint(1,6)
    mu=[random.random()+.02 for _ in range(k)];s=sum(mu);mu=[a/s for a in mu]
    W=[[0]*k for _ in range(k)]
    for i in range(k):
        for j in range(i,k):W[i][j]=W[j][i]=random.random()**4*9
    x=[random.randrange(k) for _ in range(N)];y=[random.randrange(k) for _ in range(N)]
    f=[(y.count(z)/(N*mu[z]))**(1/3) for z in range(k)]
    lhs=sum(prod(W[a][y[p]] for a,p in zip(x,q)) for q in permutations(range(N)))/factorial(N)
    rhs=(N+1)**k*prod(sum(mu[z]*W[a][z]*f[z]**2 for z in range(k)) for a in x)*prod(f[b] for b in y)
    worst=max(worst,lhs/rhs)
assert worst<=1
print('matching estimate max lhs/rhs',worst)
for _ in range(20000):   # E(f-1)^2(2f+1)=3(1-a), ||f^2-1||_{3/2}<=sqrt(6(1-a))
    k=random.randint(2,5);mu=[random.random()**3+1e-6 for _ in range(k)];s=sum(mu);mu=[a/s for a in mu]
    f=[random.random()**random.choice((.05,1,6)) for _ in range(k)];c=sum(m*t**3 for m,t in zip(mu,f))**(1/3);f=[t/c for t in f]
    a=sum(m*t*t for m,t in zip(mu,f))
    assert abs(sum(m*(t-1)**2*(2*t+1) for m,t in zip(mu,f))-3*(1-a))<1e-9*max(1,max(f)**3)
    assert sum(m*abs(t*t-1)**1.5 for m,t in zip(mu,f))**(2/3)<=(6*max(0,1-a))**.5+1e-6
for i in range(10001):
    a=i/10000;d=6*(1-a);assert a**3+3*a*d/100+d**1.5/1000<=a**3+(1-a)+1e-15<=1+2e-15
print('contraction algebra ok; internal factors',21*sum(1 for r in(1,2,3) for S in co(range(7),r) if 0 in S and 1 in S))
