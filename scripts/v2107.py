# 独立复核 2107.11599 Corollary 1（Lemma 5、Thm 2 都由它推出）：穷举小参数
import itertools, cmath
def rho1(A,B,u):  # Definition 1 的非周期互相关（复数序列）
    L=len(A)
    if u>=0: return sum(A[i+u]*B[i].conjugate() for i in range(L-u)) if u<L else 0
    return sum(A[i]*B[i-u].conjugate() for i in range(L+u)) if -u<L else 0
def zcp(A,B,Z): return all(abs(rho1(A,A,u)+rho1(B,B,u))<1e-9 for u in range(1,Z))
def rho2(S,T,u1,u2):
    L1,L2=len(S),len(S[0]); s=0
    for i in range(L1):
        for g in range(L2):
            if 0<=i+u1<L1 and 0<=g+u2<L2: s+=S[i+u1][g+u2]*T[i][g].conjugate()
    return s
tot=bad=0; ex=None
for q in (2,4):
    w=cmath.exp(2j*cmath.pi/q); E=lambda x:w**(x%q)
    for L1,Z1 in [(2,2),(4,4),(3,2),(4,3)]:
        bins=[(a,b) for a in itertools.product((0,1),repeat=L1) for b in itertools.product((0,1),repeat=L1)
              if zcp([(-1)**x for x in a],[(-1)**x for x in b],Z1)]
        for L2,Z2 in [(2,2),(4,4),(4,2)]:
            qs=[(c,d) for c in itertools.product(range(q),repeat=L2) for d in itertools.product(range(q),repeat=L2)
                if zcp([E(x) for x in c],[E(x) for x in d],Z2)]
            for (a,b) in bins:
                for (c,d) in qs:
                    dr=d[::-1]
                    s=[[c[g]-(dr[g]+c[g])*(a[i]^b[i])+(q//2)*a[i] for g in range(L2)] for i in range(L1)]
                    t=[[d[g]-(dr[g]+c[g])*(a[i]^b[i])+(q//2)*a[i] for g in range(L2)] for i in range(L1)]
                    S=[[E(x) for x in r] for r in s]; T=[[E(x) for x in r] for r in t]
                    ok=all(abs(rho2(S,S,u1,u2)+rho2(T,T,u1,u2))<1e-9 for u1 in range(-Z1+1,Z1) for u2 in range(-Z2+1,Z2) if (u1,u2)!=(0,0))
                    tot+=1; bad+=not ok
                    if not ok and ex is None: ex=(q,L1,Z1,L2,Z2,a,b,c,d)
print('PAPER  instances',tot,'fail',bad,'first',ex)

# 对照：按 Theorem 1 正确翻译成相位，t=d+(q/2−←c−d)(a⊕b)+(q/2)a
tot=bad=0
for q in (2,4):
    w=cmath.exp(2j*cmath.pi/q); E=lambda x:w**(x%q)
    for L1,Z1 in [(2,2),(4,4),(3,2),(4,3)]:
        bins=[(a,b) for a in itertools.product((0,1),repeat=L1) for b in itertools.product((0,1),repeat=L1) if zcp([(-1)**x for x in a],[(-1)**x for x in b],Z1)]
        for L2,Z2 in [(2,2),(4,4),(4,2)]:
            qs=[(c,d) for c in itertools.product(range(q),repeat=L2) for d in itertools.product(range(q),repeat=L2) if zcp([E(x) for x in c],[E(x) for x in d],Z2)]
            for (a,b) in bins:
                for (c,d) in qs:
                    dr,cr=d[::-1],c[::-1]
                    s_=[[c[g]-(dr[g]+c[g])*(a[i]^b[i])+(q//2)*a[i] for g in range(L2)] for i in range(L1)]
                    t_=[[d[g]+(q//2-cr[g]-d[g])*(a[i]^b[i])+(q//2)*a[i] for g in range(L2)] for i in range(L1)]
                    S=[[E(x) for x in r] for r in s_]; T=[[E(x) for x in r] for r in t_]
                    ok=all(abs(rho2(S,S,u1,u2)+rho2(T,T,u1,u2))<1e-9 for u1 in range(-Z1+1,Z1) for u2 in range(-Z2+1,Z2) if (u1,u2)!=(0,0))
                    tot+=1; bad+=not ok
print('FIXED  instances',tot,'fail',bad)
