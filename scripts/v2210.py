# 独立复核 2210.12249 Thm 2.3(i)：F_p 上 p≡1 mod 4，F(x)=x^((p+1)/2)，c≠0,±1 且 η(1-c²)=1
from fractions import Fraction as Fr
from collections import Counter
def eta(x,p): x%=p; return 0 if x==0 else (1 if pow(x,(p-1)//2,p)==1 else -1)
tot=bad=nonint=0; fix=0
for p in [5,13,17,29,37,41,53,61]:
    d=(p+1)//2; F=[pow(x,d,p) for x in range(p)]
    for c in range(2,p-1):
        if eta(1-c*c,p)!=1: continue
        cnt=Counter((F[(x+1)%p]-c*F[x])%p for x in range(p))
        sp=Counter(cnt[b] for b in range(p))
        E=1+sum(1+eta(x*(x-1)*(x-c*c),p) for x in range(p)); a=E-(p+1); a2=-a
        pred={0:Fr(p+a+5,8),1:Fr(3*p-a-5,4),2:Fr(p+a+5,8)}
        fixd={0:Fr(p+a2+5,8),1:Fr(3*p-a2-5,4),2:Fr(p+a2+5,8)}
        true={i:sp.get(i,0) for i in range(max(sp)+1)}
        tot+=1; bad+= pred!={k:Fr(v) for k,v in true.items()}
        nonint+=any(v.denominator!=1 for v in pred.values()); fix+= fixd=={k:Fr(v) for k,v in true.items()}
        if tot<=3: print(p,c,'a',a,'true',true,'paper',{k:str(v) for k,v in pred.items()})
print('cases',tot,'paper wrong',bad,'non-integer',nonint,'a=(p+1)-#E matches',fix)
