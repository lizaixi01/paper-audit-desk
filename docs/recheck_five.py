"""独立的小规模交叉检查。运行 python3 docs/recheck_five.py，不需要联网。"""
from itertools import combinations, product
from fractions import Fraction as F
from math import prod

# N=8 的完整小波树，另留尺度系数 v0=0。0 是小波根，1、2 为左右子节点。
def best(t,k):
    x=[0,0,1,t,0,0,0]
    choices=[s for s in combinations(range(7),k) if all(i==0 or (i-1)//2 in s for i in s)]
    score=lambda s:sum(x[i]**2 for i in s)
    return [s for s in choices if score(s)==max(map(score,choices))]
for t in range(2,102):
    assert best(t,2)==[(0,2)] and best(t,3)==[(0,1,3)]
# 组合法直接算 q 二项式。r 是原文求和指标。
def gauss(q,n,k):
    return prod((1-q**(n-i))/(1-q**(i+1)) for i in range(k))
def sides(q,m,n):
    a=sum(q**(r*(r+1)//2)*gauss(q,2*m+r-1,r)*gauss(q,2*m+2*n,n-r)
          for r in range(n+1))*gauss(q*q,m+n,n)
    b=(1-q**(n+1))*gauss(q,2*m+2*n,2*n+1)*gauss(q,2*n+1,n)
    return a,b
assert sides(F(1,2),1,1)==(F(105,32),F(315,128))
for q,m,n in product([F(1,2),F(2,3),F(-1,3)],range(1,7),range(1,7)):
    a,b=sides(q,m,n)
    assert a*(1-q**(2*m))==b

# 双循环码例 5。分别循环移位两个分块。
def shifts(x):
    for _ in range(9):
        yield tuple(i%4 for i in x)
        x = x[2:3]+x[:2]+x[-1:]+x[3:-1]

def span(rows):
    words = {(0,)*12}
    for row in rows:
        words = {tuple((x+k*y)%4 for x,y in zip(w,row)) for k in range(4) for w in words}
    return words

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))%4

base = (1,1,1)+(0,)*9
g = (1,1,0)+(1,0,0)*3
tail = (-1,1)+(0,)*7
assert dot((-1,0,1)+tail,g)==2
corrected = list(shifts((1,0,-1)+tail))
rows = [base]+list(shifts(g))
assert len(span(rows))==4**4
assert all(dot(a,b)==0 for a,b in product(rows,corrected))
dual = span(corrected[:8])
assert len(dual)==4**8 and corrected[8] in dual

# 五元格直接用 f 值标记。e₁=a=e₂=0，故 (iii)、(v) 没有满足前提的点。
L = range(-3,2)
def le(x,y):
    return x<=y and (x,y)!=(-2,-1)
def summands(x):
    return {a for a in L if x-a in L and a*(x-a)>0}
for x,y in product(L, repeat=2):
    if x<=0 and y<=0:
        assert x+y in L or x+y < min(L)
        if summands(x)&summands(y):
            assert le(x,y) or le(y,x)
    if 0<=x<y:
        assert le(x,y)
def U(x,y):
    assert x<=0 and y<=0
    return max(min(L), x+y)
assert le(-1,0) and not le(U(-1,-1), U(-1,0))

# Nash 两个开集例子。对任意正有理数 y，y/2 仍在策略集中且严格改善。
for n in range(2,102):
    y = F(1,n)
    assert 0 < y/2 < y < 1
    assert y-y/2 > 0
print('OK')
