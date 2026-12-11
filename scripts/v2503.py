# 独立复核 2503.09172 Thm 2：K=35, N=12, R=1, K1=41, α=2（mod 35 的阶为 12）
K,N,R,K1,al=35,12,1,41,2
assert [pow(al,x,K) for x in range(1,N+1)].index(1)==N-1   # 阶为 N
f=lambda x: pow(al,x%N,K) or K                              # 模 K 的最小正代表元
Zx=min((p-1)//__import__('math').gcd(p-1,R) for p in (5,7)); Zy=K1-K+2
bad=[]
for a in range(-Zx+1,Zx):
    if a==0: continue
    for b in range(-Zy+1,Zy):
        sols=[x for x in range(N) if (f(x+a)-f(x)-b)%K1==0]
        if len(sols)>1: bad.append((a,b,sols))
print('Zx',Zx,'Zy',Zy,'violations',len(bad),bad[:5])
# 扫描：K 为若干奇数（素数幂乘积），N | E，α 取所有阶为 N 的元素，K1 取 K..K+6
from math import gcd
def phi_pp(p,e): return p**(e-1)*(p-1)
def lcm(a,b): return a*b//gcd(a,b)
tot=fail=0; ex=None
for fac in [{3:1},{5:1},{7:1},{9:1},{11:1},{13:1},{3:1,5:1},{3:1,7:1},{5:1,7:1},{3:2,5:1}]:
    K=1;E=1
    for p,e in fac.items(): K*=p**e; E=lcm(E,phi_pp(p,e))
    for N in [d for d in range(2,E+1) if E%d==0]:
        R=E//N; Zx=min((p-1)//gcd(p-1,R) for p in fac)
        for al in range(2,K):
            if gcd(al,K)!=1: continue
            o=next(k for k in range(1,K) if pow(al,k,K)==1)
            if o!=N: continue
            for K1 in range(K,K+7):
                Zy=K1-K+2; f=lambda x: pow(al,x%N,K) or K; tot+=1
                ok=all(sum((f(x+a)-f(x)-b)%K1==0 for x in range(N))<=1 for a in range(-Zx+1,Zx) if a for b in range(-Zy+1,Zy))
                if not ok:
                    fail+=1; ex=ex or (K,N,al,K1)
print('instances',tot,'fail',fail,'first',ex)
