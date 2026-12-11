# 独立复核 2111.11901 Thm 4.6：直接构造生成矩阵 G，检查 G·Gᵀ=0（k=n/2 时等价于自对偶）
import itertools
def field(p,m):
    for c in itertools.product(range(p),repeat=m):  # 找一个 m 次首一不可约多项式（无次数≤m/2 的因子：用"x^(p^m)=x 且元素阶"判断太繁，这里穷举乘法群生成）
        mod=list(c)+[1]
        def mul(a,b):
            r=[0]*(2*m-1)
            for i in range(m):
                for j in range(m): r[i+j]=(r[i+j]+a[i]*b[j])%p
            for d in range(2*m-2,m-1,-1):
                f=r[d]
                for i in range(m+1): r[d-m+i]=(r[d-m+i]-f*mod[i])%p
            return tuple(r[:m])
        one=(1,)+(0,)*(m-1); x=(0,1)+(0,)*(m-2) if m>1 else (c[0]*-1%p,)
        # 检验：x 生成的元素个数 = p^m-1 则 mod 是本原多项式（也就不可约）
        seen=set(); y=one
        for _ in range(p**m): 
            seen.add(y); y=mul(y,x)
        if len(seen)==p**m-1 and (0,)*m not in seen: return mul, one
def run(p,s,m):
    mul,one=field(p,m); q=p**m; Z=(0,)*m
    E=list(itertools.product(range(p),repeat=m)); E1=[e for e in E if e!=Z]
    add=lambda a,b:tuple((u+v)%p for u,v in zip(a,b)); neg=lambda a:tuple(-u%p for u in a)
    def pw(a,k):
        r=one
        for _ in range(k): r=mul(r,a)
        return r
    inv=lambda a:pw(a,q-2)
    sq={mul(a,a) for a in E1}
    Fs=[e for e in E if pw(e,p**s)==e]                       # 子域 F_{p^s}
    sc=lambda k:(k%p,)+(0,)*(m-1)
    n=p**s-1; k=n//2; h=k-1; t=1; res=[]
    for beta in E1:
        if beta in Fs: continue
        al=[add(beta,a) for a in Fs if a!=Z]
        if any(inv(a) not in sq for a in al): res.append('vacuous'); continue
        for eta in [mul(neg(sc(2)),inv(beta)), mul(sc(2),inv(beta))]:   # 论文 η=-2/β；对照 η=+2/β
            v=[next(r for r in E1 if mul(r,r)==inv(a)) for a in al]
            rows=[]
            for i in range(k):
                f=lambda a:add(pw(a,i),mul(eta,pw(a,k-1+t))) if i==h else pw(a,i)
                rows.append([mul(v[j],f(al[j])) for j in range(n)])
            def dot(r1,r2):
                s_=Z
                for x,y in zip(r1,r2): s_=add(s_,mul(x,y))
                return s_
            res.append(('paper' if eta==mul(neg(sc(2)),inv(beta)) else 'plus', all(dot(a,b)==Z for a in rows for b in rows)))
    from collections import Counter; print(p,s,m,'n=',n,Counter(res))
for p,s,m in [(3,1,2),(5,1,2),(7,1,2),(3,1,4),(5,1,4),(3,2,4)]: run(p,s,m)
