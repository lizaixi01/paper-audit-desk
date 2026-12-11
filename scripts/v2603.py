# 独立复核 2603.04912 §6：严格按 Definition 2.1 原文，穷举 5×4 limited augmented 图（|E1|=z(5,4)=10）
import itertools
M,N=5,4
cells=[(i,j) for i in range(M) for j in range(N)]
def c4free(E):
    S=set(E)
    return not any((i,j) in S and (i,l) in S and (k,j) in S and (k,l) in S
                   for i,k in itertools.combinations(range(M),2) for j,l in itertools.combinations(range(N),2))
E1s=[E for E in itertools.combinations(cells,10) if c4free(E)]
twoedges=[(a,b) for a,b in itertools.combinations(cells,2)]   # 两个半边是不同的格
def kind(e): (i,j),(k,l)=e; return 'non' if i!=k and j!=l else 'deg'
def bad(E1,E2):  # 是否存在 generalized C4（条件 1 已由 c4free 排除）
    occ=set(E1)|{h for e in E2 for h in e}
    for e in E2:
        (i,j),(p,q)=e
        if kind(e)=='non' and (i,q) in occ and (p,j) in occ: return True          # 条件 2
        for k in range(M):
            for l in range(N):
                if k in (i,p) or l in (j,q): continue
                five=[(k,l),(k,j),(k,q),(i,l),(p,l)]
                if all(c in occ for c in five):
                    if kind(e)=='non' and len(set(five))<5: continue
                    return True                                                   # 条件 3
    return False
def best(E1,allowed):
    free=[c for c in cells if c not in set(E1)]
    cand=[e for e in twoedges if e[0] in free and e[1] in free and kind(e) in allowed]
    b=0;wit=None
    for r in range(1,5):
        found=False
        for E2 in itertools.combinations(cand,r):
            hs=[h for e in E2 for h in e]
            if len(set(hs))<len(hs): continue                                      # 条件 (S)
            if not bad(E1,E2): b=r;wit=E2;found=True;break
        if not found: break
    return b,wit
print('C4-free E1 with 10 edges:',len(E1s))
# 1) 论文自己的 Thm 6.1 构造（1 起始编号 → 0 起始）
P1=[(0,0),(0,1),(0,2),(1,0),(1,3),(2,1),(2,3),(3,2),(3,3),(4,0)]
P2=[((1,2),(4,3)),((3,1),(4,1))]
print('paper construction: E1 C4-free',c4free(P1),'contains generalized C4:',bad(P1,P2))
# 2) 只允许非退化 2-edge 时的最大值；3) 允许任意类型时的最大值
for allowed in [('non',),('non','deg')]:
    m=0;w=None
    for E1 in E1s:
        b,wit=best(E1,allowed)
        if b>m: m,w=b,(E1,wit)
    print('allowed',allowed,'max |E1|+|E2| =',10+m,'witness',w)
