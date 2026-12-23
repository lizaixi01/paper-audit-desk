import Mathlib
import Audit.A7603

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9499

open Finset SimpleGraph Audit.A7603
open scoped Classical
lemma dle {n:ℕ} {G:Graph n} (u v:Fin n):G.dist u v≤ ecc G u :=by
 unfold ecc
 exact le_sup (mem_univ v)
lemma elf {n:ℕ} {G:Graph n} {u:Fin n} {k:ℕ}
  (h:∀ v,G.dist u v≤ k):ecc G u≤ k :=by
 unfold ecc
 apply Finset.sup_le
 intro v _
 exact h v
lemma sdt {n:ℕ} {G:Graph n} (hG:G.IsTree):∑ x:Fin n,G.degree x=2*n-2 :=by
 have h1:G.edgeFinset.card+1=n :=by
  have h:=hG.card_edgeFinset
  rwa [Fintype.card_fin] at h
 have h2:=sum_degrees_eq_twice_card_edges G
 omega
lemma d1 {n:ℕ} {G:Graph n} {x y:Fin n} (h:G.Adj x y):G.dist x y=1:=dist_eq_one_iff_adj.mpr h
lemma dtl {n:ℕ} {G:Graph n} (hG:G.IsTree) (x y z:Fin n):G.dist x z≤ G.dist x y+G.dist y z:=hG.connected.dist_triangle
lemma ne1 {n:ℕ} {G:Graph n} {w a b:Fin n}
  (zt:G.degree w=1) (ha:G.Adj w a) (hb:G.Adj w b):a=b :=by
 have zb:G.neighborFinset w={a}:=by
  apply eq_singleton_iff_unique_mem.mpr
  constructor
  ·exact (mem_neighborFinset G w _).mpr ha
  ·intro x hx
   have h1:G.neighborFinset w={a}∨ True:=Or.inr trivial
   by_contra hne
   have za:({a,x}:Finset (Fin n)) ⊆ G.neighborFinset w :=by
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl | rfl
    ·exact (mem_neighborFinset G w _).mpr ha
    ·exact hx
   have hc:=card_le_card za
   rw [card_pair (Ne.symm hne)] at hc;unfold degree at zt;omega
 have zc:b∈G.neighborFinset w:=(mem_neighborFinset G w b).mpr hb
 rw [zb] at zc
 exact (mem_singleton.mp zc).symm
lemma d1s {n:ℕ} {G:Graph n} {w a:Fin n}
  (ha:G.Adj w a) (za:∀ v,G.Adj w v→ v=a):G.degree w=1 :=by
 unfold degree
 have hset:G.neighborFinset w={a}:=by
  ext v;simp only [mem_neighborFinset,mem_singleton];exact ⟨za v,fun h=>h.symm ▸ ha⟩
 rw [hset,card_singleton]
lemma dl {n:ℕ} {G:Graph n} (hG:G.IsTree) {w u v:Fin n}
  (zt:G.degree w=1) (hu:G.Adj w u) (hv:v≠w):G.dist w v=G.dist u v+1 :=by
 obtain ⟨p,hp⟩:=hG.connected.exists_walk_length_eq_dist w v
 cases p with
 | nil=>exact absurd rfl hv
 | cons h p=>
  have zd:_=u:=ne1 zt h hu
  have ze:G.dist u v≤ p.length :=by
   rw [← zd];exact dist_le p
  have hbH:G.dist w v≤ G.dist u v+1 :=by
    calc G.dist w v≤ G.dist w u+G.dist u v:=dtl hG w u v
    _=G.dist u v+1 :=by rw [d1 hu]; omega
  simp only [Walk.length_cons] at hp;omega
lemma spi {n d:ℕ} {G:Graph n} {p:Fin (d+1)→ Fin n}
  (zf:geo G p):Function.Injective p :=by
 intro i j hij
 have h:=zf i j
 rw [hij] at h
 simp at h
 exact Fin.ext (by unfold Nat.dist at h; omega)
lemma ssc {n d:ℕ} {p:Fin (d+1)→ Fin n}
  (zg:Function.Injective p) (f:Fin n→ℕ):∑ x:Fin n,f x=(∑ i,f (p i))+∑ w∈(image p univ)ᶜ,f w :=by
 rw [← sum_add_sum_compl (image p univ) f]
 congr 1
 rw [sum_image]
 intro i _ j _ hij
 exact zg hij
lemma cci {n d:ℕ} {p:Fin (d+1)→ Fin n}
  (zg:Function.Injective p):((image p univ)ᶜ).card=n-(d+1):=by
 rw [card_compl,card_image_of_injective _ zg,card_univ,Fintype.card_fin,Fintype.card_fin]
lemma dsp {n d:ℕ} (hn:0< n) {G:Graph n}
    (hG:G.IsTree) (hd:diamG G=d):∃ p:ℕ→ Fin n,(∀ i≤ d,∀ j≤ d,G.dist (p i) (p j)=Nat.dist i j):=by
  obtain ⟨a,-,ha⟩:=exists_max_image univ (ecc G)
    ⟨⟨0,hn⟩,mem_univ _⟩
  have zh:ecc G a=d :=by
    apply le_antisymm
    · rw [← hd]
      unfold diamG;exact le_sup (mem_univ a)
    · rw [← hd]
      unfold diamG;apply Finset.sup_le;intro x _;exact ha x (mem_univ x)
  obtain ⟨b,-,hb⟩:=exists_max_image univ (G.dist a)
    ⟨⟨0,hn⟩,mem_univ _⟩
  have zi:G.dist a b=d :=by
    have h1:G.dist a b≤ ecc G a:=dle a b;have h2:ecc G a≤ G.dist a b :=by
      unfold ecc;apply Finset.sup_le;intro x _;exact hb x (mem_univ x)
    omega
  obtain ⟨walk,zD⟩:=hG.connected.exists_walk_length_eq_dist a b
  rw [zi] at zD
  refine ⟨walk.getVert,?_⟩
  intro i hi j hj
  have ze:∀ x y:ℕ,x≤ d→ y≤ d→ x≤ y→ G.dist (walk.getVert x) (walk.getVert y)≤ y-x :=by
    intro x y hx hy hxy;obtain ⟨hbj,hlen⟩:∃ q:G.Walk (walk.getVert x) (walk.getVert y),q.length≤ y-x :=by
      refine ⟨((walk.drop x).take (y-x)).copy rfl ?_,?_⟩
      · rw [Walk.drop_getVert,Nat.add_sub_cancel' hxy]
      · rw [Walk.length_copy,Walk.take_length]
        exact min_le_left _ _
    exact le_trans (dist_le hbj) hlen
  rcases le_total i j with hij | hij
  · apply le_antisymm
    · have h:=ze i j hi hj hij
      unfold Nat.dist;omega
    · have h1:G.dist a (walk.getVert i)≤ i :=by
        have h:=ze 0 i (by omega) hi (by omega)
        simpa using h
      have h2:G.dist (walk.getVert j) b≤ d-j :=by
        have h:=ze j d hj le_rfl hj;have hbd:walk.getVert d=b :=by
          rw [← zD];exact Walk.getVert_length walk
        rwa [hbd] at h
      have htri:G.dist a b≤ G.dist a (walk.getVert i)+G.dist (walk.getVert i) (walk.getVert j)+G.dist (walk.getVert j) b :=by
          calc G.dist a b≤ G.dist a (walk.getVert i)+G.dist (walk.getVert i) b:=dtl hG a _ b
          _≤ G.dist a (walk.getVert i)+(G.dist (walk.getVert i) (walk.getVert j)+G.dist (walk.getVert j) b):=by
            have:=dtl hG (walk.getVert i) (walk.getVert j) b;omega
          _=_ :=by ring
      unfold Nat.dist;omega
  · have h:=ze j i hj hi hij
    have hsymm:G.dist (walk.getVert i) (walk.getVert j)=G.dist (walk.getVert j) (walk.getVert i):=SimpleGraph.dist_comm;have h1:G.dist a (walk.getVert j)≤ j :=by
      have hh:=ze 0 j (by omega) hj (by omega)
      simpa using hh
    have h2:G.dist (walk.getVert i) b≤ d-i :=by
      have hh:=ze i d hi le_rfl hi;have hbd:walk.getVert d=b :=by
        rw [← zD];exact Walk.getVert_length walk
      rwa [hbd] at hh
    have htri:G.dist a b≤ G.dist a (walk.getVert j)+G.dist (walk.getVert j) (walk.getVert i)+G.dist (walk.getVert i) b :=by
        calc G.dist a b≤ G.dist a (walk.getVert j)+G.dist (walk.getVert j) b:=dtl hG a _ b
        _≤ G.dist a (walk.getVert j)+(G.dist (walk.getVert j) (walk.getVert i)+G.dist (walk.getVert i) b):=by
          have:=dtl hG (walk.getVert j) (walk.getVert i) b;omega
        _=_ :=by ring
    unfold Nat.dist;omega
lemma dgl {n:ℕ} {G:Graph n} {u v:Fin n}
    (walk:G.Walk u v) (i:ℕ):G.dist u (walk.getVert i)≤ i :=by
  have h:=dist_le (walk.take i);rw [Walk.take_length] at h;exact le_trans h (min_le_left _ _)
lemma dgl' {n:ℕ} {G:Graph n} {u v:Fin n}
    (walk:G.Walk u v) (i:ℕ):G.dist (walk.getVert i) v≤ walk.length-i :=by
  have h:=dist_le (walk.drop i)
  rwa [Walk.drop_length] at h
lemma rdn {n:ℕ} {G:Graph n} {u v:Fin n}
    {e:Sym2 (Fin n)} (walk:G.Walk u v) (he:e ∉ walk.edges):(G.deleteEdges {e}).Reachable u v :=by
  by_contra h;exact he (Walk.mem_edges_of_not_reachable_deleteEdges walk h)
lemma sar {n d:ℕ} {G:Graph n} (hG:G.IsTree)
    {p:ℕ→ Fin n}
    (hp:∀ i≤ d,∀ j≤ d,G.dist (p i) (p j)=Nat.dist i j)
    {w:Fin n} {j k:ℕ} (hj:j< d) (hk:k≤ d) (hjk:j≤ k)
    (zo:G.dist w (p (j+1))=G.dist w (p j)+1):G.dist w (p k)=G.dist w (p j)+(k-j):=by
  rcases eq_or_lt_of_le hjk with rfl | hjk'
  · simp
  have zj:G.Adj (p j) (p (j+1)):=by
    apply dist_eq_one_iff_adj.mp;rw [hp j (by omega) (j+1) (by omega)];unfold Nat.dist;omega
  set e:Sym2 (Fin n):=s(p j,p (j+1)) with he
  have haK:G.IsBridge e:=isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic zj
  have ham:¬ (G.deleteEdges {e}).Reachable (p j) (p (j+1)):=haK
  have hbH:G.dist w (p k)≤ G.dist w (p j)+(k-j):=by
      calc G.dist w (p k)≤ G.dist w (p j)+G.dist (p j) (p k):=dtl hG w (p j) (p k)
      _=G.dist w (p j)+(k-j):=by
          rw [hp j (by omega) k hk];unfold Nat.dist;omega
  apply le_antisymm hbH
  by_contra hlt
  push_neg at hlt
  obtain ⟨walk1,haZ⟩:=hG.connected.exists_walk_length_eq_dist w (p j)
  have he1:e ∉ walk1.edges :=by
    intro hbs;obtain ⟨i,hi,heq⟩:=(Walk.mk_mem_edges_iff_exists walk1).mp hbs;rw [Sym2.eq_iff] at heq;rcases heq with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have ze:=dgl walk1 (i+1)
      rw [h2] at ze;omega
    · have ze:=dgl walk1 i
      rw [h1] at ze;omega
  have haR:(G.deleteEdges {e}).Reachable w (p j):=rdn walk1 he1
  obtain ⟨walk2,hbj⟩:=hG.connected.exists_walk_length_eq_dist (p (j+1)) (p k)
  have haW:G.dist (p (j+1)) (p k)=k-j-1 :=by
    rw [hp (j+1) (by omega) k hk];unfold Nat.dist;omega
  rw [haW] at hbj
  have he2:e ∉ walk2.edges :=by
    intro hbs;obtain ⟨i,hi,heq⟩:=(Walk.mk_mem_edges_iff_exists walk2).mp hbs;rw [Sym2.eq_iff] at heq;rcases heq with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have ze:=dgl' walk2 i
      rw [h1,hbj] at ze;have haI:G.dist (p j) (p k)=k-j :=by
        rw [hp j (by omega) k hk];unfold Nat.dist;omega
      omega
    · have ze:=dgl' walk2 (i+1)
      rw [h2,hbj] at ze;have haI:G.dist (p j) (p k)=k-j :=by
        rw [hp j (by omega) k hk];unfold Nat.dist;omega
      omega
  have haO:(G.deleteEdges {e}).Reachable (p (j+1)) (p k):=rdn walk2 he2
  obtain ⟨walk3,hbw⟩:=hG.connected.exists_walk_length_eq_dist w (p k)
  have haI:G.dist (p j) (p k)=k-j :=by
    rw [hp j (by omega) k hk];unfold Nat.dist;omega
  have hav:G.dist (p (j+1)) (p k)=k-j-1:=haW
  by_cases he3:e ∈ walk3.edges
  · obtain ⟨i,hi,heq⟩:=(Walk.mk_mem_edges_iff_exists walk3).mp he3
    rw [Sym2.eq_iff] at heq;rcases heq with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have hle1:=dgl walk3 i
      rw [h1] at hle1;have hle2:=dgl' walk3 (i+1);rw [h2,hbw] at hle2;omega
    · have hle1:=dgl walk3 i
      rw [h1] at hle1;have hle2:=dgl' walk3 (i+1);rw [h2,hbw] at hle2;omega
  · have haS:(G.deleteEdges {e}).Reachable w (p k):=rdn walk3 he3
    exact ham ((haR.symm.trans haS).trans haO.symm)
lemma sal {n d:ℕ} {G:Graph n} (hG:G.IsTree)
    {p:ℕ→ Fin n}
    (hp:∀ i≤ d,∀ j≤ d,G.dist (p i) (p j)=Nat.dist i j)
    {w:Fin n} {j k:ℕ} (hj:j< d) (hk:k≤ d) (hkj:k≤ j+1)
    (zo:G.dist w (p j)=G.dist w (p (j+1))+1):G.dist w (p k)=G.dist w (p (j+1))+(j+1-k):=by
  have hp':∀ i≤ d,∀ j'≤ d,G.dist (p (d-i)) (p (d-j'))=Nat.dist i j':=by
    intro i hi j' hj';rw [hp (d-i) (by omega) (d-j') (by omega)];unfold Nat.dist;omega
  have h:=sar hG hp' (w:=w) (j:=d-(j+1))
    (k:=d-k) (by omega) (by omega) (by omega) (by
      show G.dist w (p (d-(d-(j+1)+1)))=G.dist w (p (d-(d-(j+1))))+1;have e1:d-(d-(j+1)+1)=j :=by omega
      have e2:d-(d-(j+1))=j+1 :=by omega
      rw [e1,e2];exact zo)
  have e1:d-(d-k)=k :=by omega
  have e2:d-(d-(j+1))=j+1 :=by omega
  have e3:(d-k)-(d-(j+1))=j+1-k :=by omega
  rw [e1,e2,e3] at h;exact h
lemma asp {n d:ℕ} {G:Graph n} {p:ℕ→ Fin n}
    (hp:∀ i≤ d,∀ j≤ d,G.dist (p i) (p j)=Nat.dist i j)
    {j:ℕ} (hj:j< d):G.Adj (p j) (p (j+1)):=by
  apply dist_eq_one_iff_adj.mp
  rw [hp j (by omega) (j+1) (by omega)];unfold Nat.dist;omega
lemma prj {n d:ℕ} {G:Graph n} (hG:G.IsTree)
    {p:ℕ→ Fin n}
    (hp:∀ i≤ d,∀ j≤ d,G.dist (p i) (p j)=Nat.dist i j)
    (w:Fin n):∃ i≤ d,G.dist w (p 0)=G.dist w (p i)+i∧ G.dist w (p d)=G.dist w (p i)+(d-i)∧(∀ j< d, j< i → G.dist w (p j)=G.dist w (p (j+1))+1)∧(∀ j< d,i≤ j→ G.dist w (p (j+1))=G.dist w (p j)+1):=by
  obtain ⟨i,hi,zk⟩:=exists_min_image (range (d+1))
    (fun t => G.dist w (p t)) ⟨0,mem_range.mpr (by omega)⟩
  rw [mem_range] at hi
  have hi':i≤ d :=by omega
  have zk':∀ t≤ d,G.dist w (p i)≤ G.dist w (p t):=by
    intro t ht;exact zk t (mem_range.mpr (by omega))
  have zl:∀ j< d, j< i → G.dist w (p j)=G.dist w (p (j+1))+1 :=by
    intro j hj hji;rcases hG.dist_eq_dist_add_one_of_adj w (asp hp hj) with h | h
    · exact h
    · have zn:=sar hG hp hj hi' (le_of_lt hji) h
      have:=zk' j (by omega);omega
  have hbC:∀ j< d,i≤ j→ G.dist w (p (j+1))=G.dist w (p j)+1 :=by
    intro j hj hij;rcases hG.dist_eq_dist_add_one_of_adj w (asp hp hj) with h | h
    · have zn:=sal hG hp hj hi' (by omega) h
      have:=zk' (j+1) (by omega);omega
    · exact h
  refine ⟨i,hi',?_,?_,zl,hbC⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hbz
    · simp
    · have zo:=zl (i-1) (by omega) (by omega)
      have e:i-1+1=i :=by omega
      have zn:=sal hG hp (j:=i-1) (k:=0)
        (by omega) (by omega) (by omega) zo
      rw [e] at zn;omega
  · rcases eq_or_lt_of_le hi' with rfl | hi_lt
    · simp
    · have zo:=hbC i hi_lt le_rfl
      have zn:=sar hG hp (j:=i) (k:=d)
        hi_lt le_rfl hi' zo
      omega
lemma dsf {n d:ℕ} {G:Graph n} (hG:G.IsTree)
    {p:ℕ→ Fin n}
    (hp:∀ i≤ d,∀ j≤ d,G.dist (p i) (p j)=Nat.dist i j)
    (w:Fin n) (i:ℕ) (hi:i≤ d):∃ j≤ d,G.dist w (p i)=G.dist w (p j)+Nat.dist i j∧ G.dist w (p 0)=G.dist w (p j)+j∧ G.dist w (p d)=G.dist w (p j)+(d-j):=by
  obtain ⟨j,hj,h0,hd,zl,hbC⟩:=prj hG hp w
  refine ⟨j,hj,?_,h0,hd⟩
  rcases lt_trichotomy i j with h | h | h
  · have zo:=zl (j-1) (by omega) (by omega)
    have e:j-1+1=j :=by omega
    have zn:=sal hG hp (j:=j-1) (k:=i)
      (by omega) hi (by omega) zo
    rw [e] at zn;unfold Nat.dist;omega
  · subst h
    simp
  · have zo:=hbC j (by omega) le_rfl
    have zn:=sar hG hp (j:=j) (k:=i)
      (by omega) hi (le_of_lt h) zo
    unfold Nat.dist;omega
lemma dld {n:ℕ} {G:Graph n} (u v:Fin n):G.dist u v≤ diamG G :=by
  calc G.dist u v≤ ecc G u:=dle u v
    _≤ diamG G :=by
        unfold diamG;exact le_sup (mem_univ u)
lemma ese {n d:ℕ} {G:Graph n} (hG:G.IsTree)
    {p:ℕ→ Fin n}
    (hp:∀ i≤ d,∀ j≤ d,G.dist (p i) (p j)=Nat.dist i j)
    (hd:diamG G=d) {i:ℕ} (hi:i≤ d):ecc G (p i)=max i (d-i):=by
  apply le_antisymm
  · apply elf
    intro w;obtain ⟨j,hj,hform,h0,hd'⟩:=dsf hG hp w i hi;have hle0:G.dist w (p 0)≤ d :=by
      have:=dld (G:=G) w (p 0);omega
    have hled:G.dist w (p d)≤ d :=by
      have:=dld (G:=G) w (p d);omega
    have zp:G.dist (p i) w=G.dist w (p i):=SimpleGraph.dist_comm;rw [zp,hform];unfold Nat.dist at*;omega
  · apply max_le
    · have h:G.dist (p i) (p 0)=i :=by
        rw [hp i hi 0 (by omega)];unfold Nat.dist;omega
      calc i=G.dist (p i) (p 0):=h.symm
        _≤ ecc G (p i):=dle _ _
    · have h:G.dist (p i) (p d)=d-i :=by
        rw [hp i hi d le_rfl];unfold Nat.dist;omega
      calc d-i=G.dist (p i) (p d):=h.symm
        _≤ ecc G (p i):=dle _ _
def bd (d i:ℕ):ℕ:=if i=0∨ i=d then 1 else 2
lemma dpt {n:ℕ} {G:Graph n} (hG:G.IsTree)
    (hn:2≤ n) (w:Fin n):1≤ G.degree w :=by
  obtain ⟨v,hv⟩:∃ v:Fin n,v ≠ w :=by
    by_contra h;push_neg at h;have:n≤1 :=by
      have zb:Fintype.card (Fin n)≤1 :=by
        apply Fintype.card_le_one_iff.mpr;intro a b;rw [h a,h b]
      rwa [Fintype.card_fin] at zb
    omega
  obtain ⟨walk,-⟩:=hG.connected.exists_walk_length_eq_dist w v
  cases walk with
  | nil => exact absurd rfl hv
  | cons h walk =>
    unfold degree;rw [Finset.one_le_card];exact ⟨_,(mem_neighborFinset G w _).mpr h⟩
lemma dsg {n d:ℕ} {G:Graph n} {p:ℕ→ Fin n}
    (hp:∀ i≤ d,∀ j≤ d,G.dist (p i) (p j)=Nat.dist i j)
    (hd:2≤ d) {i:ℕ} (hi:i≤ d):bd d i≤ G.degree (p i):=by
  unfold bd degree
  by_cases h:i=0∨ i=d
  · rw [if_pos h]
    rw [Finset.one_le_card];rcases h with rfl | h
    · exact ⟨p 1,(mem_neighborFinset G (p 0) (p 1)).mpr
        (asp hp (by omega))⟩
    · rw [h]
      have zj:G.Adj (p (d-1)) (p d):=by
        have h:=asp hp (j:=d-1) (by omega);have e:d-1+1=d :=by omega
        rwa [e] at h
      exact ⟨p (d-1),(mem_neighborFinset G (p d) (p (d-1))).mpr
        zj.symm⟩
  · rw [if_neg h]
    push_neg at h;have za:({p (i-1),p (i+1)}:Finset (Fin n)) ⊆
        G.neighborFinset (p i):=by
      intro x hx;simp only [mem_insert,mem_singleton] at hx;rw [mem_neighborFinset];rcases hx with rfl | rfl
      · have zj:=asp hp (j:=i-1) (by omega)
        have e:i-1+1=i :=by omega
        rw [e] at zj;exact zj.symm
      · exact asp hp (by omega)
    have zb:=card_le_card za;have hne:p (i-1) ≠ p (i+1):=by
      intro heq;have zi:=hp (i-1) (by omega) (i+1) (by omega);rw [heq] at zi;simp at zi;unfold Nat.dist at zi;omega
    rw [card_pair hne] at zb;exact zb
lemma sbd {d:ℕ} (hd:1≤ d):∑ i ∈ range (d+1),bd d i=2*d :=by
  have zq:∀ i:ℕ,bd d i=1+(if i=0∨ i=d then 0 else 1):=by
    intro i;unfold bd;by_cases h:i=0∨ i=d <;> simp [h]
  rw [sum_congr rfl (fun i _ => zq i),sum_add_distrib]
  have h1:∑ _i ∈ range (d+1),(1:ℕ)=d+1 :=by simp
  have h2:∑ i ∈ range (d+1),(if i=0∨ i=d then 0 else 1)=d-1 :=by
    have heq:∀ i:ℕ,(if i=0∨ i=d then 0 else 1)=if ¬ (i=0∨ i=d) then 1 else 0 :=by
      intro i;by_cases h:i=0∨ i=d <;> simp [h]
    rw [sum_congr rfl (fun i _ => heq i),sum_boole];have haE:(range (d+1)).filter (fun i => ¬ (i=0∨ i=d))=range (d+1) \ {0,d}:=by
      ext i;simp only [mem_filter,mem_range,mem_sdiff,mem_insert,mem_singleton]
    rw [haE,card_sdiff];have za:({0,d}:Finset ℕ) ⊆ range (d+1):=by
      intro x hx;simp only [mem_insert,mem_singleton] at hx;rw [mem_range];rcases hx with rfl | rfl <;> omega
    rw [inter_eq_left.mpr za];have zb:({0,d}:Finset ℕ).card=2 :=by
      rw [card_pair];omega
    rw [zb,card_range];simp only [Nat.cast_id];omega
  omega
lemma sbi {d:ℕ} (hd:1≤ d):∑ i ∈ range d,bd d i*(if 2*i≤ d then 1 else 0)=1+2*(d / 2):=by
  have zq:∀ i:ℕ,bd d i*(if 2*i≤ d then 1 else 0)=if 2*i≤ d then bd d i else 0 :=by
    intro i;by_cases h:2*i≤ d <;> simp [h]
  rw [sum_congr rfl (fun i _ => zq i),← sum_filter]
  have haE:(range d).filter (fun i => 2*i≤ d)=range (d / 2+1):=by
    ext i;simp only [mem_filter,mem_range];omega
  rw [haE,sum_range_succ']
  have hbr:bd d 0=1 :=by
    unfold bd;simp
  rw [hbr]
  have zr:∑ i ∈ range (d / 2),bd d (i+1)=2*(d / 2):=by
    rw [sum_congr rfl (g:=fun _ => 2) ?_]
    · simp [sum_const,card_range]
      ring
    · intro i hi
      rw [mem_range] at hi;unfold bd;rw [if_neg];push_neg;constructor
      · omega
      · omega
  omega
lemma sbm (d:ℕ):∑ i ∈ range (d+1),bd d i*max i (d-i)=pathIndex d :=by
  induction d with
  | zero => simp [bd,pathIndex]
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [bd,pathIndex,sum_range_succ]
    · have haF:∑ i ∈ range (d+1+1),bd (d+1) i*max i (d+1-i)=(∑ i ∈ range (d+1),bd d i*max i (d-i))+(2*d+2+2*(d / 2)):=by
        have zl:∑ i ∈ range (d+1+1),bd (d+1) i*max i (d+1-i)=(∑ i ∈ range d,bd (d+1) i*max i (d+1-i))+bd (d+1) d*max d (d+1-d)+bd (d+1) (d+1)*max (d+1) (d+1-(d+1)):=by
          rw [sum_range_succ,sum_range_succ]
        have hbC:∑ i ∈ range (d+1),bd d i*max i (d-i)=(∑ i ∈ range d,bd d i*max i (d-i))+bd d d*max d (d-d):=by
          rw [sum_range_succ]
        have hbp:∀ i ∈ range d,bd (d+1) i*max i (d+1-i)=bd d i*max i (d-i)+bd d i*(if 2*i≤ d then 1 else 0):=by
          intro i hi;rw [mem_range] at hi;have zu:bd (d+1) i=bd d i :=by
            unfold bd;by_cases h:i=0
            · simp [h]
            · have h1:¬ (i=0∨ i=d+1):=by
                push_neg;exact ⟨h,by omega⟩
              have h2:¬ (i=0∨ i=d):=by
                push_neg;exact ⟨h,by omega⟩
              rw [if_neg h1,if_neg h2]
          rw [zu];by_cases h:2*i≤ d
          · rw [if_pos h]
            have e1:max i (d+1-i)=d+1-i :=by
              apply max_eq_right;omega
            have e2:max i (d-i)=d-i :=by
              apply max_eq_right;omega
            rw [e1,e2];have:bd d i*(d+1-i)=bd d i*(d-i)+bd d i :=by
              rw [← Nat.mul_succ]
              congr 1
              omega
            omega
          · rw [if_neg h]
            have e1:max i (d+1-i)=i :=by
              apply max_eq_left;omega
            have e2:max i (d-i)=i :=by
              apply max_eq_left;omega
            rw [e1,e2];simp
        rw [zl,hbC,sum_congr rfl hbp,sum_add_distrib,sbi hd];have hb1:bd (d+1) d=2 :=by
          unfold bd;rw [if_neg];push_neg;omega
        have hb2:bd (d+1) (d+1)=1 :=by
          unfold bd;simp
        have hb3:bd d d=1 :=by
          unfold bd;simp
        rw [hb1,hb2,hb3];have e1:max d (d+1-d)=d :=by
          have:d+1-d=1 :=by omega
          rw [this];exact max_eq_left hd
        have e2:max (d+1) (d+1-(d+1))=d+1 :=by simp
        have e3:max d (d-d)=d :=by simp
        rw [e1,e2,e3];ring
      rw [haF,ih];unfold pathIndex;have hexp:3*(d+1) ^ 2+1=3*d ^ 2+6*d+4 :=by ring
      rw [hexp];rcases Nat.even_or_odd d with ⟨m,hm⟩ | ⟨m,hm⟩
      · have hd_eq:d=2*m :=by omega
        rw [hd_eq];simp only [Nat.mul_div_cancel_left _ (by norm_num:0<2)]
        ring_nf
        omega
      · have hd_eq:d=2*m+1 :=by omega
        rw [hd_eq];have hdiv:(2*m+1) / 2=m :=by omega
        rw [hdiv]
        ring_nf
        omega
lemma dgb {n d:ℕ} {G:Graph n}
    {p:ℕ→ Fin n}
    (hp:∀ i≤ d,∀ j≤ d,G.dist (p i) (p j)=Nat.dist i j)
    (hd:2≤ d) {i:ℕ} (hi:i≤ d)
    (hno:∀ u,G.Adj (p i) u→∃ j≤ d,u=p j):G.degree (p i)=bd d i :=by
  have hge:=dsg hp hd hi
  apply le_antisymm _ hge
  unfold bd degree
  by_cases h:i=0∨ i=d
  · rw [if_pos h]
    rcases h with rfl | h
    · have za:G.neighborFinset (p 0) ⊆ {p 1}:=by
        intro x hx;rw [mem_neighborFinset] at hx;obtain ⟨j,hj,rfl⟩:=hno x hx;have zi:G.dist (p 0) (p j)=1:=d1 hx;rw [hp 0 (by omega) j hj] at zi;unfold Nat.dist at zi;have:j=1 :=by omega
        subst this
        exact mem_singleton_self _
      calc (G.neighborFinset (p 0)).card≤({p 1}:Finset (Fin n)).card:=card_le_card za
        _=1:=card_singleton _
    · rw [h] at hno ⊢
      have za:G.neighborFinset (p d) ⊆ {p (d-1)}:=by
        intro x hx;rw [mem_neighborFinset] at hx;obtain ⟨j,hj,rfl⟩:=hno x hx;have zi:G.dist (p d) (p j)=1:=d1 hx;rw [hp d le_rfl j hj] at zi;unfold Nat.dist at zi;have:j=d-1 :=by omega
        subst this
        exact mem_singleton_self _
      calc (G.neighborFinset (p d)).card≤({p (d-1)}:Finset (Fin n)).card:=card_le_card za
        _=1:=card_singleton _
  · rw [if_neg h]
    push_neg at h;have za:G.neighborFinset (p i) ⊆ {p (i-1),p (i+1)}:=by
      intro x hx;rw [mem_neighborFinset] at hx;obtain ⟨j,hj,rfl⟩:=hno x hx;have zi:G.dist (p i) (p j)=1:=d1 hx;rw [hp i hi j hj] at zi;unfold Nat.dist at zi;simp only [mem_insert,mem_singleton]
      have hjj:j=i-1∨ j=i+1 :=by omega
      rcases hjj with hjj | hjj
      · subst hjj;exact Or.inl rfl
      · subst hjj;exact Or.inr rfl
    calc (G.neighborFinset (p i)).card≤({p (i-1),p (i+1)}:Finset (Fin n)).card:=card_le_card za
      _≤2 :=by
          have:=card_insert_le (p (i-1)) ({p (i+1)}:Finset (Fin n));simp at this ⊢;omega
lemma deo {n d:ℕ} {G:Graph n} (hG:G.IsTree)
    (hd:2≤ d) (hdiam:diamG G=d) (hn:2≤ n) {w:Fin n}
    (hecc:ecc G w=d):G.degree w=1 :=by
  obtain ⟨v,-,hv⟩:=exists_max_image univ (G.dist w)
    ⟨w,mem_univ w⟩
  have zi:G.dist w v=d :=by
    have h1:G.dist w v≤ ecc G w:=dle w v;have h2:ecc G w≤ G.dist w v :=by
      unfold ecc;apply Finset.sup_le;intro x _;exact hv x (mem_univ x)
    omega
  obtain ⟨walk,zD⟩:=hG.connected.exists_walk_length_eq_dist w v;rw [zi] at zD;have hpath:walk.IsPath :=by
    apply Walk.isPath_of_length_eq_dist;rw [zD,zi]
  set x:Fin n:=walk.getVert 1 with hx;have haL:G.Adj w x :=by
    have h:=Walk.adj_getVert_succ walk (i:=0) (by omega)
    simpa [hx] using h
  have hap:1≤ G.degree w:=dpt hG hn w;by_contra haG;have hdeg2:2≤ G.degree w :=by omega
  obtain ⟨u,hby,hu_ne⟩:∃ u,G.Adj w u∧ u ≠ x :=by
    by_contra hcon;push_neg at hcon;have za:G.neighborFinset w ⊆ {x}:=by
      intro y hy;rw [mem_neighborFinset] at hy;have:y=x:=hcon y hy;simp [this]
    have zb:=card_le_card za;simp only [card_singleton] at zb;unfold degree at hdeg2;omega
  have har:G.dist u v=d-1 :=by
    rcases hG.dist_eq_dist_add_one_of_adj v hby with h | h
    · have ze:G.dist v u≤ d :=by
        have ze':=dld (G:=G) v u
        rwa [hdiam] at ze'
      have hbx:G.dist v u=G.dist u v:=SimpleGraph.dist_comm;have hbD:G.dist v w=G.dist w v:=SimpleGraph.dist_comm;rw [hbx,hbD,zi] at h;omega
    · have ze:G.dist v u≤ d :=by
        have ze':=dld (G:=G) v u
        rwa [hdiam] at ze'
      have hbx:G.dist v u=G.dist u v:=SimpleGraph.dist_comm;have hbD:G.dist v w=G.dist w v:=SimpleGraph.dist_comm;rw [hbx,hbD,zi] at h;rw [hbx] at ze;omega
  obtain ⟨walk2,hbj⟩:=hG.connected.exists_walk_length_eq_dist u v;rw [har] at hbj;have hbe:walk2.IsPath :=by
    apply Walk.isPath_of_length_eq_dist;rw [hbj,har]
  have hai:u ∉ walk.support :=by
    intro hbg;obtain ⟨t,htu,ht⟩:=Walk.mem_support_iff_exists_getVert.mp hbg;have hle1:G.dist w u≤ t :=by
      have h:=dgl walk t
      rwa [htu] at h
    have hle2:G.dist u v≤ d-t :=by
      have h:=dgl' walk t;rw [htu,zD] at h;exact h
    have haq:G.dist w u=1:=d1 hby;have ht1:t=1 :=by omega
    apply hu_ne;rw [← htu,ht1]
  have hbc:(Walk.cons hby.symm walk).IsPath:=hpath.cons hai;have heq:=hG.isAcyclic.path_unique ⟨walk2,hbe⟩
    ⟨Walk.cons hby.symm walk,hbc⟩
  have hlen:walk2.length=(Walk.cons hby.symm walk).length:=congrArg (fun P:G.Path u v => P.1.length) heq;simp only [Walk.length_cons,zD,hbj] at hlen;omega
lemma deb {n d:ℕ} {G:Graph n} (hG:G.IsTree)
    (hd:2≤ d) (hdiam:diamG G=d) {p:ℕ→ Fin n}
    (hp:∀ i≤ d,∀ j≤ d,G.dist (p i) (p j)=Nat.dist i j)
    {i:ℕ} (hi:i=0∨ i=d):G.degree (p i)=bd d i :=by
  apply dgb hp hd (by omega)
  intro u hu;by_contra hcon;push_neg at hcon;have hbA:∀ j≤ d,u ≠ p j:=fun j hj huj => hcon j hj huj;obtain ⟨j,hj,h0,hd',-,-⟩:=prj hG hp u;have zG:1≤ G.dist u (p j):=by
    rcases Nat.eq_zero_or_pos (G.dist u (p j)) with h | h
    · exfalso
      exact hbA j hj (hG.connected.dist_eq_zero_iff.mp h)
    · exact h
  rcases hi with rfl | hi
  · have zi:G.dist u (p 0)=1 :=by
      rw [SimpleGraph.dist_comm];exact d1 hu
    have ze:G.dist u (p d)≤ d :=by
      have:=dld (G:=G) u (p d);omega
    omega
  · rw [hi] at hu
    have zi:G.dist u (p d)=1 :=by
      rw [SimpleGraph.dist_comm];exact d1 hu
    have ze:G.dist u (p 0)≤ d :=by
      have:=dld (G:=G) u (p 0);omega
    omega
lemma sud {n d:ℕ} {G:Graph n} (hG:G.IsTree)
    (hd:2≤ d) (hdiam:diamG G=d) (hn:d+1≤ n)
    {p:ℕ→ Fin n}
    (hp:∀ i≤ d,∀ j≤ d,G.dist (p i) (p j)=Nat.dist i j):xi G≤ pathIndex d+(n-d-1)*(2*d-1):=by
  set q:Fin (d+1)→ Fin n:=fun i => p i.val with hq;have zf:geo G q :=by
    intro i j;exact hp i.val (by omega) j.val (by omega)
  have zg:Function.Injective q:=spi zf;set S:Finset (Fin n):=(image q univ)ᶜ with hS;have hbb:S.card=n-(d+1):=cci zg;have hS_iff:∀ w:Fin n,w ∈ S↔∀ i≤ d,w ≠ p i :=by
    intro w;constructor
    · intro hw i hi hwi
      rw [hS,mem_compl,mem_image] at hw;apply hw;exact ⟨⟨i,by omega⟩,mem_univ _,hwi.symm⟩
    · intro hw
      rw [hS,mem_compl,mem_image];push_neg;intro i _;exact Ne.symm (hw i.val (by omega))
  have haF:∀ f:Fin n→ℕ,∑ x:Fin n,f x=(∑ i ∈ range (d+1),f (p i))+∑ w ∈ S,f w :=by
    intro f;rw [ssc zg f]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun i => f (p i)) (d+1)
  have hxi:xi G=(∑ i ∈ range (d+1),G.degree (p i)*ecc G (p i))+∑ w ∈ S,G.degree w*ecc G w:=haF _;have hah:(∑ i ∈ range (d+1),G.degree (p i))+(∑ w ∈ S,G.degree w)=2*n-2 :=by
    rw [← haF (fun x => G.degree x)];exact sdt hG
  have hbu:(∑ i ∈ range (d+1),(G.degree (p i)-bd d i))+(∑ w ∈ S,(G.degree w-1))=n-d-1 :=by
    have h1:∑ i ∈ range (d+1),(G.degree (p i)-bd d i)=(∑ i ∈ range (d+1),G.degree (p i))-2*d :=by
      rw [sum_tsub_distrib]
      · rw [sbd (by omega)]
      · intro i hi
        rw [mem_range] at hi;exact dsg hp hd (by omega)
    have h2:∑ w ∈ S,(G.degree w-1)=(∑ w ∈ S,G.degree w)-S.card :=by
      rw [sum_tsub_distrib]
      · simp
      · intro w _
        exact dpt hG (by omega) w
    have hac:2*d≤∑ i ∈ range (d+1),G.degree (p i):=by
      rw [← sbd (d:=d) (by omega)];apply sum_le_sum;intro i hi;rw [mem_range] at hi;exact dsg hp hd (by omega)
    have hae:S.card≤∑ w ∈ S,G.degree w :=by
      have h:=sum_le_sum (s:=S) (f:=fun _ => 1)
        (g:=fun w => G.degree w) (fun w _ =>
          dpt hG (by omega) w)
      simpa using h
    rw [h1,h2,hbb] at*;omega
  have had:∀ i ∈ range (d+1),G.degree (p i)*ecc G (p i)≤ bd d i*max i (d-i)+(G.degree (p i)-bd d i)*(d-1):=by
    intro i hi;rw [mem_range] at hi;have hi':i≤ d :=by omega
    have hecc:ecc G (p i)=max i (d-i):=ese hG hp hdiam hi';have zt:=dsg hp hd hi';obtain ⟨extra,haT⟩:=Nat.exists_eq_add_of_le zt
    rw [hecc,haT];simp only [Nat.add_sub_cancel_left];by_cases zx:max i (d-i)≤ d-1
    · have hmul:extra*max i (d-i)≤ extra*(d-1):=Nat.mul_le_mul_left extra zx
      nlinarith
    · have hbo:i=0∨ i=d :=by omega
      have haz:G.degree (p i)=bd d i:=deb hG hd hdiam hp hbo;rw [haT] at haz;have haP:extra=0 :=by omega
      subst haP
      simp
  have haf:∀ w ∈ S,G.degree w*ecc G w≤ d+(G.degree w-1)*(d-1):=by
    intro w hw;have haH:ecc G w≤ d :=by
      have h:ecc G w≤ diamG G:=le_sup (mem_univ w)
      rwa [hdiam] at h
    have zt:1≤ G.degree w:=dpt hG (by omega) w;obtain ⟨extra,haT⟩:=Nat.exists_eq_add_of_le zt;rw [haT];simp only [Nat.add_sub_cancel_left];rcases Nat.eq_zero_or_pos extra with rfl | zG
    · simp
      exact haH
    · have haQ:ecc G w≤ d-1 :=by
        by_contra hcon;push_neg at hcon;have haM:ecc G w=d :=by omega
        have hdeg1:G.degree w=1:=deo hG hd hdiam (by omega) haM;omega
      have hmul:(1+extra)*ecc G w≤(1+extra)*(d-1):=Nat.mul_le_mul_left _ haQ;nlinarith
  have hLsum:(∑ i ∈ range (d+1),(bd d i*max i (d-i)+(G.degree (p i)-bd d i)*(d-1)))+(∑ w ∈ S,(d+(G.degree w-1)*(d-1)))=pathIndex d+(n-d-1)*(2*d-1):=by
    rw [sum_add_distrib,sum_add_distrib,sbm,← sum_mul,← sum_mul]
    have hbm:∑ _w ∈ S,d=S.card*d :=by rw [sum_const,smul_eq_mul]
    rw [hbm,hbb]
    have hmul:(d-1)*(∑ i ∈ range (d+1),(G.degree (p i)-bd d i))+(d-1)*(∑ w ∈ S,(G.degree w-1))=(d-1)*(n-d-1):=by rw [← mul_add,hbu]
    have haA:n-(d+1)=n-d-1 :=by omega
    rw [haA]
    have hprod:(n-d-1)*(2*d-1)=(n-d-1)*d+(d-1)*(n-d-1):=by
      rw [mul_comm (d-1) (n-d-1),← mul_add]
      congr 1
      omega
    rw [hprod]
    have hbx:(∑ i ∈ range (d+1),(G.degree (p i)-bd d i))*(d-1)=(d-1)*(∑ i ∈ range (d+1),(G.degree (p i)-bd d i)):=mul_comm _ _;have hbD:(∑ w ∈ S,(G.degree w-1))*(d-1)=(d-1)*(∑ w ∈ S,(G.degree w-1)):=mul_comm _ _
    omega
  have haa:∑ i ∈ range (d+1),G.degree (p i)*ecc G (p i)≤∑ i ∈ range (d+1),(bd d i*max i (d-i)+(G.degree (p i)-bd d i)*(d-1)):=sum_le_sum had;have hab:∑ w ∈ S,G.degree w*ecc G w≤∑ w ∈ S,(d+(G.degree w-1)*(d-1)):=sum_le_sum haf
  omega
def uf (n d:ℕ):ℕ:=pathIndex d+(n-d-1)*(2*d-1)
lemma ufg {d m:ℕ} (hd:2≤ d):uf (d+m+2) d+3≤ uf (d+m+2) (d+1):=by
  unfold uf pathIndex
  rcases Nat.even_or_odd d with ⟨k,hk⟩ | ⟨k,hk⟩
  · have hd_eq:d=2*k :=by omega
    rw [hd_eq]
    have h1:(3*(2*k) ^ 2+1) / 2=6*k ^ 2 :=by
      have h:3*(2*k) ^ 2+1=2*(6*k ^ 2)+1 :=by ring
      rw [h]; omega
    have h2:(3*(2*k+1) ^ 2+1) / 2=6*k ^ 2+6*k+2 :=by
      have h:3*(2*k+1) ^ 2+1=2*(6*k ^ 2+6*k+2):=by ring
      rw [h]; omega
    rw [h1,h2]
    have e1:2*k+m+2-2*k-1=m+1 :=by omega
    have e2:2*k+m+2-(2*k+1)-1=m :=by omega
    have e3:2*(2*k)-1=4*k-1 :=by omega
    have e4:2*(2*k+1)-1=4*k+1 :=by omega
    rw [e1,e2,e3,e4];have hk1:1≤4*k :=by omega
    zify [hk1];nlinarith [sq_nonneg (k:ℤ)]
  · have hd_eq:d=2*k+1 :=by omega
    rw [hd_eq]
    have h1:(3*(2*k+1) ^ 2+1) / 2=6*k ^ 2+6*k+2 :=by
      have h:3*(2*k+1) ^ 2+1=2*(6*k ^ 2+6*k+2):=by ring
      rw [h]; omega
    have h2:(3*(2*k+1+1) ^ 2+1) / 2=6*(k+1) ^ 2 :=by
      have h:3*(2*k+1+1) ^ 2+1=2*(6*(k+1) ^ 2)+1 :=by ring
      rw [h]; omega
    rw [h1,h2]
    have e1:2*k+1+m+2-(2*k+1)-1=m+1 :=by omega
    have e2:2*k+1+m+2-(2*k+1+1)-1=m :=by omega
    have e3:2*(2*k+1)-1=4*k+1 :=by omega
    have e4:2*(2*k+1+1)-1=4*k+3 :=by omega
    rw [e1,e2,e3,e4]
    have hk1:1≤ k :=by omega
    zify [hk1];nlinarith [sq_nonneg (k:ℤ)]
lemma ufm {n:ℕ}:∀ k d:ℕ,2≤ d→ d+k≤ n-1→ uf n d≤ uf n (d+k):=by
  intro k
  induction k with
  | zero =>
    intro d hd hn;simp
  | succ k ih =>
    intro d hd hn;have ze:=ih d hd (by omega);have zo:uf n (d+k)< uf n (d+k+1):=by
      have h:=ufg (d:=d+k) (m:=n-(d+k)-2) (by omega);have e:d+k+(n-(d+k)-2)+2=n :=by omega
      rw [e] at h;omega
    have e:d+(k+1)=d+k+1 :=by omega
    rw [e];omega
lemma pld {n:ℕ} {G:Graph n} (hG:G.IsTree)
  (f:Fin n→ℤ) (hf:∀ a b,G.Adj a b→|f a-f b|≤1) (a b:Fin n):|f a-f b|≤(G.dist a b:ℤ):=by
 have key:∀ {x y:Fin n} (p:G.Walk x y),|f x-f y|≤(p.length:ℤ):=by
  intro x y p
  induction p with
  | nil=>simp
  | cons h p ih=>
   have h1:=hf _ _ h;simp only [Walk.length_cons,Nat.cast_add,Nat.cast_one]
   calc |f _-f _|≤|f _-f _|+|f _-f _|:=abs_sub_le _ _ _
    _≤1+(p.length:ℤ):=add_le_add h1 ih
    _=(p.length:ℤ)+1 :=by ring
 obtain ⟨p,hp⟩:=hG.connected.exists_walk_length_eq_dist a b
 rw [← hp]
 exact key p
def pg {n:ℕ} (r:Fin n) (p:Fin n→ Fin n)
  (hp:∀ x:Fin n,x≠r→ p x≠x):Graph n where
 Adj x y:=(x≠r∧ p x=y)∨(y≠r∧ p y=x)
 symm:=⟨fun x y h=>h.symm⟩
 loopless:=⟨fun x h=>by
  rcases h with ⟨hx,hpx⟩ | ⟨hx,hpx⟩<;>exact hp x hx hpx⟩
lemma pga {n:ℕ} {r:Fin n} {p:Fin n→ Fin n}
  {hp:∀ x:Fin n,x≠r→ p x≠x} {x y:Fin n}:(pg r p hp).Adj x y↔(x≠r∧ p x=y)∨(y≠r∧ p y=x):=Iff.rfl
lemma pgt {n:ℕ} (hn:0< n) {r:Fin n} {p:Fin n→ Fin n}
  {hp:∀ x:Fin n,x≠r→ p x≠x} (rankk:Fin n→ℕ)
  (hbd:∀ x:Fin n,x≠r→ rankk (p x)< rankk x):(pg r p hp).IsTree :=by
 have zC:(pg r p hp).Connected :=by
  have hbF:∀ k:ℕ,∀ x:Fin n,rankk x=k→(pg r p hp).Reachable x r :=by
   intro k
   induction k using Nat.strong_induction_on with
   | _ k ih=>
    intro x hx;by_cases hxr:x=r
    ·rw [hxr]
    ·have zj:(pg r p hp).Adj x (p x):=Or.inl ⟨hxr,rfl⟩
     exact zj.reachable.trans
      (ih (rankk (p x)) (by rw [← hx]; exact hbd x hxr) (p x) rfl)
  haveI:Nonempty (Fin n):=⟨r⟩
  exact ⟨fun x y=>(hbF (rankk x) x rfl).trans
   (hbF (rankk y) y rfl).symm⟩
 rw [isTree_iff_connected_and_card]
 refine ⟨zC,?_⟩
 have zB:(pg r p hp).edgeFinset= (univ.erase r).image (fun v=>s(v,p v)):=by
  ext e
  obtain ⟨⟨x,y⟩,rfl⟩:=Quot.exists_rep e;simp only [mem_edgeFinset,mem_edgeSet,pga,mem_image,mem_erase,mem_univ,and_true]
  constructor
  ·rintro (⟨hx,rfl⟩ | ⟨hy,rfl⟩)
   ·exact ⟨x,hx,rfl⟩
   ·exact ⟨y,hy,Sym2.eq_swap⟩
  ·rintro ⟨v,hv,heq⟩
   rw [Sym2.eq_iff] at heq
   rcases heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   ·exact Or.inl ⟨hv,rfl⟩
   ·exact Or.inr ⟨hv,rfl⟩
 have zg:Set.InjOn (fun v:Fin n=>s(v,p v)) ↑(univ.erase r):=by
  intro a ha b hb hab;simp only [mem_coe,mem_erase,mem_univ,and_true] at ha hb;rw [Sym2.eq_iff] at hab;rcases hab with ⟨h1,-⟩ | ⟨h1,h2⟩
  ·exact h1
  ·exfalso
   have h1rankk:rankk (p a)< rankk a:=hbd a ha;have h2rankk:rankk (p b)< rankk b:=hbd b hb;rw [← h1] at h2rankk;rw [h2] at h1rankk;omega
 have zb:(pg r p hp).edgeFinset.card=n-1 :=by
  rw [zB,card_image_of_injOn zg,card_erase_of_mem (mem_univ r),card_univ,Fintype.card_fin]
 have hao:Nat.card ↑(pg r p hp).edgeSet=n-1 :=by
  rw [Nat.card_coe_set_eq,← coe_edgeFinset,Set.ncard_coe_finset];exact zb
 rw [hao]
 simp [Nat.card_eq_fintype_card]
 omega
lemma dg2 {n:ℕ} {G:Graph n} (hG:G.IsTree) (hn:3≤ n):2≤ diamG G :=by
  by_contra hcon;push_neg at hcon;set a:Fin n:=⟨0,by omega⟩ with ha;set b:Fin n:=⟨1,by omega⟩ with hb;set c:Fin n:=⟨2,by omega⟩ with hc;have zj:∀ x y:Fin n,x ≠ y→ G.Adj x y :=by
    intro x y hxy;have ze:G.dist x y≤1 :=by
      have h:=dld (G:=G) x y;omega
    rcases Nat.eq_zero_or_pos (G.dist x y) with h0 | zG
    · exfalso
      exact hxy (hG.connected.dist_eq_zero_iff.mp h0)
    · exact dist_eq_one_iff_adj.mp (by omega)
  have hab:G.Adj a b:=zj a b (by simp [ha,hb]);have hbc:G.Adj b c:=zj b c (by simp [hb,hc]);have hca:G.Adj c a:=zj c a (by simp [hc,ha]);set walk:G.Walk a a:=Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil)) with zD
  have hbl:walk.IsCycle :=by
    constructor
    · constructor
      · simp [zD,Walk.edges_cons,ha,hb,hc,Sym2.eq_iff]
      · simp [zD]
    · simp [zD,Walk.support_cons,ha,hb,hc]
  exact hG.isAcyclic walk hbl
lemma doa {n d:ℕ} {G:Graph n} (hG:G.IsTree) {p:ℕ→ Fin n}
    (hp:∀ i≤ d,∀ j≤ d,G.dist (p i) (p j)=Nat.dist i j)
    {w:Fin n} (hw:∀ i≤ d,w ≠ p i) {j:ℕ} (hj:j≤ d)
    (zj:G.Adj w (p j)):∀ k≤ d,G.dist w (p k)=1+Nat.dist k j :=by
  obtain ⟨a,ha,h0,hd',zl,hbC⟩:=prj hG hp w;have zG:1≤ G.dist w (p a):=by
    rcases Nat.eq_zero_or_pos (G.dist w (p a)) with h | h
    · exfalso
      exact hw a ha (hG.connected.dist_eq_zero_iff.mp h)
    · exact h
  have haC:∀ k≤ d,G.dist w (p k)=G.dist w (p a)+Nat.dist k a :=by
    intro k hk;rcases lt_trichotomy k a with h | h | h
    · have zo:=zl (a-1) (by omega) (by omega)
      have e:a-1+1=a :=by omega
      have zn:=sal hG hp (j:=a-1) (k:=k)
        (by omega) hk (by omega) zo
      rw [e] at zn;unfold Nat.dist;omega
    · subst h
      simp
    · have zo:=hbC a (by omega) le_rfl
      have zn:=sar hG hp (j:=a) (k:=k)
        (by omega) hk (le_of_lt h) zo
      unfold Nat.dist;omega
  have haJ:G.dist w (p j)=1:=d1 zj;have haj:=haC j hj;rw [haJ] at haj;have ha_eq:a=j :=by
    unfold Nat.dist at haj;omega
  subst ha_eq
  intro k hk;have h:=haC k hk;rw [haJ] at h;omega
lemma xes {n d:ℕ} {G:Graph n} (hG:G.IsTree)
    (hd:2≤ d) (hdiam:diamG G=d) (hn:n=d+2)
    {p:ℕ→ Fin n}
    (hp:∀ i≤ d,∀ j≤ d,G.dist (p i) (p j)=Nat.dist i j)
    {w:Fin n} (hw:∀ i≤ d,w ≠ p i) {j:ℕ}
    (hj1:1≤ j) (hj2:j≤ d-1) (zj:G.Adj w (p j)):xi G=pathIndex d+1+2*max j (d-j):=by
  have hj:j≤ d :=by omega
  set q:Fin (d+1)→ Fin n:=fun i => p i.val with hq;have zf:geo G q :=by
    intro i k;exact hp i.val (by omega) k.val (by omega)
  have zg:Function.Injective q:=spi zf;set S:Finset (Fin n):=(image q univ)ᶜ with hS;have hbb:S.card=1 :=by
    have h:S.card=n-(d+1):=cci zg;omega
  have hwS:w ∈ S :=by
    rw [hS,mem_compl,mem_image];push_neg;intro i _;exact Ne.symm (hw i.val (by omega))
  have hS_eq:S={w}:=by
    rw [Finset.card_eq_one] at hbb;obtain ⟨x,hx⟩:=hbb;rw [hx] at hwS;simp at hwS;rw [hx,hwS]
  have zH:G.degree w=1 :=by
    apply d1s zj;intro u hu;by_cases haD:∃ k≤ d,u=p k
    · obtain ⟨k,hk,rfl⟩:=haD
      have zi:=doa hG hp hw hj zj k hk;have hbt:G.dist w (p k)=1:=d1 hu;rw [hbt] at zi;unfold Nat.dist at zi;have hkj:k=j :=by omega
      subst hkj
      rfl
    · exfalso
      push_neg at haD;have huS:u ∈ S :=by
        rw [hS,mem_compl,mem_image];push_neg;intro i _;exact Ne.symm (haD i.val (by omega))
      rw [hS_eq] at huS;simp at huS
      subst huS
      exact G.ne_of_adj hu rfl
  have hag:∀ i≤ d,G.degree (p i)=bd d i+(if i=j then 1 else 0):=by
    intro i hi;by_cases hij:i=j
    · rw [hij,if_pos rfl]
      have zu:bd d j=2 :=by
        unfold bd;rw [if_neg];push_neg;omega
      rw [zu];unfold degree;have hsub1:({p (j-1),p (j+1),w}:Finset (Fin n)) ⊆
          G.neighborFinset (p j):=by
        intro x hx;simp only [mem_insert,mem_singleton] at hx;rw [mem_neighborFinset];rcases hx with rfl | rfl | rfl
        · have hh:=asp hp (j:=j-1) (by omega)
          have e:j-1+1=j :=by omega
          rw [e] at hh;exact hh.symm
        · exact asp hp (by omega)
        · exact zj.symm
      have hsub2:G.neighborFinset (p j) ⊆
          {p (j-1),p (j+1),w}:=by
        intro x hx;rw [mem_neighborFinset] at hx;by_cases hxw:x=w
        · simp [hxw]
        · by_cases hat:∃ k≤ d,x=p k
          · obtain ⟨k,hk,rfl⟩:=hat
            have zi:G.dist (p j) (p k)=1:=d1 hx;rw [hp j hj k hk] at zi;unfold Nat.dist at zi;simp only [mem_insert,mem_singleton];have hkj:k=j-1∨ k=j+1 :=by omega
            rcases hkj with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · exfalso
            push_neg at hat;have hxS:x ∈ S :=by
              rw [hS,mem_compl,mem_image];push_neg;intro i _;exact Ne.symm (hat i.val (by omega))
            rw [hS_eq] at hxS;simp at hxS;exact hxw hxS
      have heq:G.neighborFinset (p j)={p (j-1),p (j+1),w}:=le_antisymm hsub2 hsub1;rw [heq];have hne1:p (j-1) ≠ p (j+1):=by
        intro heq';have zi:=hp (j-1) (by omega) (j+1) (by omega);rw [heq'] at zi;simp at zi;unfold Nat.dist at zi;omega
      have hne2:p (j-1) ≠ w:=Ne.symm (hw (j-1) (by omega));have hne3:p (j+1) ≠ w:=Ne.symm (hw (j+1) (by omega));rw [card_insert_of_notMem,card_pair hne3]
      · simp only [mem_insert,mem_singleton]
        push_neg;exact ⟨hne1,hne2⟩
    · rw [if_neg hij]
      simp only [Nat.add_zero];apply dgb hp hd hi;intro u hu;by_cases haD:∃ k≤ d,u=p k
      · exact haD
      · exfalso
        push_neg at haD;have huS:u ∈ S :=by
          rw [hS,mem_compl,mem_image];push_neg;intro i _;exact Ne.symm (haD i.val (by omega))
        rw [hS_eq] at huS;simp at huS
        subst huS
        have hEq:p j=p i:=ne1 zH zj hu.symm;have zi:=hp i hi j hj;rw [← hEq] at zi;simp at zi;unfold Nat.dist at zi;exact hij (by omega)
  have heccw:ecc G w=1+max j (d-j):=by
    apply le_antisymm
    · apply elf
      intro v;by_cases hv:v=w
      · subst hv
        simp
      · by_cases haw:∃ k≤ d,v=p k
        · obtain ⟨k,hk,rfl⟩:=haw
          rw [doa hG hp hw hj zj k hk];unfold Nat.dist;omega
        · exfalso
          push_neg at haw;have hvS:v ∈ S :=by
            rw [hS,mem_compl,mem_image];push_neg;intro i _;exact Ne.symm (haw i.val (by omega))
          rw [hS_eq] at hvS;simp at hvS;exact hv hvS
    · have hbv:=doa hG hp hw hj zj 0 (by omega)
      have hle0:G.dist w (p 0)≤ ecc G w:=dle w (p 0);have hbf:=doa hG hp hw hj zj d le_rfl;have hled:G.dist w (p d)≤ ecc G w:=dle w (p d);unfold Nat.dist at hbv hbf;omega
  have haF:xi G=(∑ i ∈ range (d+1),G.degree (p i)*ecc G (p i))+∑ x ∈ S,G.degree x*ecc G x :=by
    unfold xi;rw [ssc zg]
    congr 1
    exact Fin.sum_univ_eq_sum_range
      (fun i => G.degree (p i)*ecc G (p i)) (d+1)
  rw [haF,hS_eq];simp only [sum_singleton,zH,heccw,Nat.one_mul]
  have hak:∑ i ∈ range (d+1),G.degree (p i)*ecc G (p i)=pathIndex d+max j (d-j):=by
    have zq:∀ i ∈ range (d+1),G.degree (p i)*ecc G (p i)=bd d i*max i (d-i)+(if i=j then max j (d-j) else 0):=by
      intro i hi;rw [mem_range] at hi;have hi':i≤ d :=by omega
      rw [hag i hi',ese hG hp hdiam hi'];by_cases hij:i=j
      · subst hij
        simp;ring
      · simp [hij]
    rw [sum_congr rfl zq,sum_add_distrib,sbm];have hau:∑ i ∈ range (d+1),(if i=j then max j (d-j) else 0)=max j (d-j):=by
      rw [sum_ite_eq' (range (d+1)) j (fun _ => max j (d-j))];simp [mem_range];omega
    rw [hau]
  rw [hak];omega
lemma des {n d t:ℕ} {G:Graph n} (hG:G.IsTree)
    (hd:4≤ d) (ht:t=1∨ t=2)
    (hbi:spine G d (fun i => i=t)):diamG G=d :=by
  obtain ⟨q,zf,hbq⟩:=hbi
  apply le_antisymm
  · unfold diamG
    apply Finset.sup_le;intro w _;apply elf;intro v;by_cases hw:w ∈ Set.range q <;> by_cases hv:v ∈ Set.range q
    · obtain ⟨a,rfl⟩:=hw
      obtain ⟨b,rfl⟩:=hv;rw [zf a b];unfold Nat.dist;omega
    · obtain ⟨a,rfl⟩:=hw
      obtain ⟨hdegv,k,hk,haV⟩:=hbq v hv;have hne:q a ≠ v :=by
        intro h;apply hv;exact ⟨a,h⟩
      have zi:G.dist v (q a)=G.dist (q k) (q a)+1:=dl hG hdegv haV hne;have zp:G.dist (q a) v=G.dist v (q a):=SimpleGraph.dist_comm;rw [zp,zi,zf k a];unfold Nat.dist;omega
    · obtain ⟨zH,j,hj,hba⟩:=hbq w hw
      obtain ⟨b,rfl⟩:=hv;have hne:q b ≠ w :=by
        intro h;apply hw;exact ⟨b,h⟩
      have zi:G.dist w (q b)=G.dist (q j) (q b)+1:=dl hG zH hba hne;rw [zi,zf j b];unfold Nat.dist;omega
    · obtain ⟨zH,j,hj,hba⟩:=hbq w hw
      obtain ⟨hdegv,k,hk,haV⟩:=hbq v hv;by_cases hvw:v=w
      · subst hvw
        simp
      · have hbt:G.dist w v=G.dist (q j) v+1:=dl hG zH hba hvw
        have hne:q j ≠ v :=by
          intro h;apply hv;exact ⟨j,h⟩
        have haW:G.dist v (q j)=G.dist (q k) (q j)+1:=dl hG hdegv haV hne;have zp:G.dist (q j) v=G.dist v (q j):=SimpleGraph.dist_comm;rw [hbt,zp,haW,zf k j];unfold Nat.dist;omega
  · have zi:G.dist (q ⟨0,by omega⟩) (q ⟨d,by omega⟩)=d :=by
      rw [zf];show Nat.dist 0 d=d;unfold Nat.dist;omega
    calc d=G.dist (q ⟨0,by omega⟩) (q ⟨d,by omega⟩):=zi.symm
      _≤ diamG G:=dld _ _
lemma xss {n t:ℕ} {G:Graph n} (hG:G.IsTree)
    (hn:6≤ n) (ht:t=1∨ t=2)
    (hbi:spine G (n-2) (fun i => i=t)):xi G=pathIndex (n-2)+1+2*max t (n-2-t):=by
  set d:ℕ:=n-2 with hbG;have hd:4≤ d :=by omega
  have hdiam:diamG G=d:=des hG hd ht hbi;obtain ⟨q,zf,hbq⟩:=hbi;set p':ℕ→ Fin n:=fun i =>
    if h:i≤ d then q ⟨i,by omega⟩ else q ⟨d,by omega⟩ with hp'def
  have hp'_eq:∀ i (hi:i≤ d),p' i=q ⟨i,by omega⟩:=by
    intro i hi;simp [hp'def,hi]
  have hp':∀ i≤ d,∀ j≤ d,G.dist (p' i) (p' j)=Nat.dist i j :=by
    intro i hi j hj;rw [hp'_eq i hi,hp'_eq j hj];exact zf ⟨i,by omega⟩ ⟨j,by omega⟩
  have zg:Function.Injective q:=spi zf;obtain ⟨w,hax⟩:∃ w,w ∉ Set.range q :=by
    by_contra hcon;push_neg at hcon
    have zb:(image q univ).card=d+1 :=by rw [card_image_of_injective _ zg,card_univ,Fintype.card_fin]
    have han:image q univ=univ :=by
      apply eq_univ_of_forall
      intro x;rw [mem_image];obtain ⟨i,hi⟩:=hcon x;exact ⟨i,mem_univ i,hi⟩
    rw [han,card_univ,Fintype.card_fin] at zb;omega
  obtain ⟨zH,j,hj,hba⟩:=hbq w hax;have hw:∀ i≤ d,w ≠ p' i :=by
    intro i hi hwi;apply hax;exact ⟨⟨i,by omega⟩,by rw [← hp'_eq i hi]; exact hwi.symm⟩
  have zj:G.Adj w (p' t):=by
    rw [hp'_eq t (by omega)];have hjeq:j=⟨t,by omega⟩:=Fin.ext hj
    rwa [hjeq] at hba
  exact xes hG (by omega) hdiam (by omega) hp' hw
    (by omega) (by omega) zj
lemma xsf {n:ℕ} {G:Graph n} (hG:G.IsTree)
    (hn:6≤ n) (hbi:spine G (n-1) (fun _ => False)):xi G=pathIndex (n-1):=by
  set d:ℕ:=n-1 with hbG;obtain ⟨q,zf,hbq⟩:=hbi;have hdiam:diamG G=d :=by
    apply le_antisymm
    · unfold diamG
      apply Finset.sup_le;intro w _;apply elf;intro v;by_cases hw:w ∈ Set.range q
      · obtain ⟨a,rfl⟩:=hw
        by_cases hv:v ∈ Set.range q
        · obtain ⟨b,rfl⟩:=hv
          rw [zf a b];unfold Nat.dist;omega
        · obtain ⟨-,k,hk,-⟩:=hbq v hv
          exact absurd hk (by simp)
      · obtain ⟨-,k,hk,-⟩:=hbq w hw
        exact absurd hk (by simp)
    · have zi:G.dist (q ⟨0,by omega⟩) (q ⟨d,by omega⟩)=d :=by
        rw [zf];show Nat.dist 0 d=d;unfold Nat.dist;omega
      calc d=G.dist (q ⟨0,by omega⟩) (q ⟨d,by omega⟩):=zi.symm
        _≤ diamG G:=dld _ _
  set p':ℕ→ Fin n:=fun i =>
    if h:i≤ d then q ⟨i,by omega⟩ else q ⟨d,by omega⟩ with hp'def
  have hp'_eq:∀ i (hi:i≤ d),p' i=q ⟨i,by omega⟩:=by
    intro i hi;simp [hp'def,hi]
  have hp':∀ i≤ d,∀ j≤ d,G.dist (p' i) (p' j)=Nat.dist i j :=by
    intro i hi j hj;rw [hp'_eq i hi,hp'_eq j hj];exact zf ⟨i,by omega⟩ ⟨j,by omega⟩
  have ze:xi G≤ uf n d:=sud hG (by omega) hdiam (by omega) hp';have hge:pathIndex d≤ xi G :=by
    have zg:Function.Injective q:=spi zf;have haF:xi G=∑ i ∈ range (d+1),G.degree (p' i)*ecc G (p' i):=by
      unfold xi;rw [ssc zg];have hS:(image q univ)ᶜ=∅:=by
        apply eq_empty_of_forall_notMem;intro x hx;rw [mem_compl,mem_image] at hx;push_neg at hx;have haB:x ∉ Set.range q :=by
          rintro ⟨k,hk⟩;exact hx k (mem_univ k) hk
        obtain ⟨-,k,hk,-⟩:=hbq x haB;exact absurd hk (by simp)
      rw [hS];simp only [sum_empty,add_zero];rw [← Fin.sum_univ_eq_sum_range
        (fun i => G.degree (p' i)*ecc G (p' i)) (d+1)]
      apply sum_congr rfl;intro i _;rw [hp'_eq i.val (by omega)]
    rw [haF,← sbm];apply sum_le_sum;intro i hi;rw [mem_range] at hi;have hi':i≤ d :=by omega
    have zt:G.degree (p' i)=bd d i :=by
      apply dgb hp' (by omega) hi';intro u hu;by_cases has:u ∈ Set.range q
      · obtain ⟨k,hk⟩:=has
        exact ⟨k.val,by omega,by rw [hp'_eq k.val (by omega),← hk]⟩
      · obtain ⟨-,k,hk,-⟩:=hbq u has
        exact absurd hk (by simp)
    rw [zt,ese hG hp' hdiam hi']
  unfold uf at ze
  have e:n-d-1=0 :=by omega
  rw [e] at ze;simp at ze;omega
lemma gid {n D:ℕ} {G:Graph n} (zK:G.IsTree) (hn:0< n) (hD:D≤ n-1)
    (hal:∀ k:ℕ,∀ hk:k< D,G.Adj ⟨k,by omega⟩ ⟨k+1,by omega⟩)
    (f:Fin n→ℤ) (hbB:∀ x y,G.Adj x y→|f x-f y|≤1)
    (hf_id:∀ i:ℕ,∀ hi:i≤ D,f ⟨i,by omega⟩=i):geo G (fun i:Fin (D+1) => ⟨i.val,by omega⟩):=by
  intro i j;have hbH:∀ k:ℕ,∀ i:ℕ,∀ hi:i+k≤ D,G.dist ⟨i,by omega⟩ ⟨i+k,by omega⟩≤ k :=by
    intro k
    induction k with
    | zero => intro i hi; simp
    | succ k ih =>
      intro i hi
      have htri:=dtl zK ⟨i,by omega⟩ ⟨i+k,by omega⟩ ⟨i+(k+1),by omega⟩
      have h1:=ih i (by omega)
      have hAdj:G.Adj ⟨i+k,by omega⟩ ⟨i+(k+1),by omega⟩:=by convert hal (i+k) (by omega) using 2
      have h2:G.dist ⟨i+k,by omega⟩ ⟨i+(k+1),by omega⟩=1:=d1 hAdj
      omega
  have ze:G.dist ⟨i.val,by omega⟩ ⟨j.val,by omega⟩≤ Nat.dist i.val j.val :=by
    rcases le_total i.val j.val with h | h
    · have h1:=hbH (j.val-i.val) i.val (by omega)
      have h1':G.dist ⟨i.val,by omega⟩ ⟨j.val,by omega⟩≤ j.val-i.val :=by
        convert h1 using 2;ext;simp;omega
      unfold Nat.dist;omega
    · have h1:=hbH (i.val-j.val) j.val (by omega)
      have h1':G.dist ⟨j.val,by omega⟩ ⟨i.val,by omega⟩≤ i.val-j.val :=by
        convert h1 using 2;ext;simp;omega
      have zp:G.dist ⟨i.val,by omega⟩ ⟨j.val,by omega⟩=G.dist ⟨j.val,by omega⟩ ⟨i.val,by omega⟩:=SimpleGraph.dist_comm;unfold Nat.dist;omega
  have hge:Nat.dist i.val j.val≤ G.dist ⟨i.val,by omega⟩ ⟨j.val,by omega⟩:=by
    have h:=pld zK f hbB ⟨i.val,by omega⟩ ⟨j.val,by omega⟩;rw [hf_id i.val (by omega),hf_id j.val (by omega)] at h;have h2:((Nat.dist i.val j.val:ℕ):ℤ)=|(i.val:ℤ)-j.val|:=by
      rcases le_total i.val j.val with ze | ze
      · have e:Nat.dist i.val j.val=j.val-i.val:=by
          unfold Nat.dist;omega
        rw [e,Nat.cast_sub ze,abs_of_nonpos (by omega:(i.val:ℤ)-j.val≤0)];ring
      · have e:Nat.dist i.val j.val=i.val-j.val:=by
          unfold Nat.dist;omega
        rw [e,Nat.cast_sub ze,abs_of_nonneg (by omega:(0:ℤ)≤(i.val:ℤ)-j.val)]
    omega
  exact le_antisymm ze hge
lemma esp {n t:ℕ} (hn:6≤ n) (ht:t=1∨ t=2):∃ G:Graph n,G.IsTree∧ spine G (n-2) (fun i => i=t):=by
  set r:Fin n:=⟨0,by omega⟩ with hr;set par:Fin n→ Fin n:=fun x =>
    if x.val=n-1 then ⟨t,by omega⟩ else ⟨x.val-1,by omega⟩ with zL
  have haU:∀ x:Fin n,x ≠ r→ par x ≠ x :=by
    intro x hx hpx;have hx0:x.val ≠ 0 :=by
      intro h;apply hx;ext;simp [hr,h]
    by_cases hxs:x.val=n-1
    · have h1:(par x).val=t :=by
        rw [zL];simp [hxs]
      rw [hpx] at h1;omega
    · have h1:(par x).val=x.val-1 :=by
        rw [zL];simp [hxs]
      rw [hpx] at h1;omega
  set G:Graph n:=pg r par haU with hGdef;have zK:G.IsTree :=by
    apply pgt (by omega) (fun x => if x.val=n-1 then n else x.val);intro x hx;by_cases hxs:x.val=n-1
    · have h1:par x=⟨t,by omega⟩:=by
        rw [zL];simp [hxs]
      rw [h1];have ht':t ≠ n-1 :=by omega
      simp [hxs,ht'];omega
    · have hx0:x.val ≠ 0 :=by
        intro h;apply hx;ext;simp [hr,h]
      have h1:(par x).val=x.val-1 :=by rw [zL];simp [hxs]
      have h2:(par x).val ≠ n-1 :=by omega
      simp only [hxs,if_false,h2];omega
  refine ⟨G,zK,fun i => ⟨i.val,by omega⟩,?_,?_⟩
  · apply gid zK (by omega) (by omega) (f:=fun x:Fin n => if x.val=n-1 then (t:ℤ)+1 else x.val)
    · intro k hk
      rw [hGdef,pga];right;constructor
      · intro h
        have h1:k+1=0:=congrArg Fin.val h;omega
      · ext
        simp only [zL];have h1:k+1 ≠ n-1 :=by omega
        simp [h1]
    · intro x y hxy
      rw [hGdef,pga] at hxy;rcases hxy with ⟨hx,hpx⟩ | ⟨hy,hpy⟩
      · by_cases hxs:x.val=n-1
        · have hy_eq:y=⟨t,by omega⟩:=by
            rw [← hpx];simp [zL,hxs]
          have ht':t ≠ n-1 :=by omega
          simp [hxs,hy_eq,ht']
        · have hbh:y.val=x.val-1 :=by
            rw [← hpx];simp [zL,hxs]
          have hy_ne:y.val ≠ n-1 :=by omega
          have zM:x.val-1 ≠ n-1 :=by omega
          simp [hxs,zM,hbh];rw [abs_le];omega
      · by_cases hys:y.val=n-1
        · have hx_eq:x=⟨t,by omega⟩:=by
            rw [← hpy];simp [zL,hys]
          have ht':t ≠ n-1 :=by omega
          simp [hys,hx_eq,ht']
        · have haX:x.val=y.val-1 :=by
            rw [← hpy];simp [zL,hys]
          have hx_ne:x.val ≠ n-1 :=by omega
          have zM:y.val-1 ≠ n-1 :=by omega
          simp [hys,zM,haX];rw [abs_le];omega
    · intro i hi
      have hi_ne:i ≠ n-1 :=by omega
      simp [hi_ne]
  · intro w hw
    have haY:w.val=n-1 :=by
      by_contra h;apply hw;exact ⟨⟨w.val,by omega⟩,by ext; simp⟩
    have hbE:G.Adj w ⟨t,by omega⟩:=by
      rw [hGdef,pga];left;constructor
      · intro h
        have h1:w.val=0:=congrArg Fin.val h;omega
      · simp [zL,haY]
    refine ⟨?_,⟨t,by omega⟩,rfl,hbE⟩;apply d1s hbE;intro u hu;rw [hGdef,pga] at hu;rcases hu with ⟨-,hbk⟩ | ⟨hu_ne,hbn⟩
    · rw [← hbk]
      simp [zL,haY]
    · exfalso
      have hay:(par u).val ≠ n-1 :=by
        by_cases hus:u.val=n-1
        · simp [zL,hus]
          omega
        · simp [zL,hus]
          omega
      rw [hbn] at hay;exact hay haY
lemma esf {n:ℕ} (hn:6≤ n):∃ G:Graph n,G.IsTree∧ spine G (n-1) (fun _ => False):=by
  refine ⟨pathGraph n,isTree_pathGraph.mpr (by omega),fun i => ⟨i.val,by omega⟩,?_,?_⟩
  · apply gid (isTree_pathGraph.mpr (by omega)) (by omega) (by omega) (f:=fun x:Fin n => (x.val:ℤ))
    · intro k hk
      simp [pathGraph]
    · intro x y hxy
      have hxy':x.val+1=y.val ∨ y.val+1=x.val :=by simpa [pathGraph] using hxy
      rcases hxy' with h | h <;> rw [abs_le] <;> omega
    · intro i hi
      simp
  · intro w hw
    exfalso
    apply hw
    exact ⟨⟨w.val,by omega⟩,by ext; simp⟩
theorem prove_claim_14:claim_14 :=by
 intro n hn
 have hid:uf n (n-2)=(3*(n-1)^2)/2-n ∧ (3*(n-1)^2)/2-n<pathIndex (n-1) ∧
 (3*(n-1)^2)/2-n=pathIndex (n-2)+1+2*(n-3) :=by
  obtain ⟨k,hk|hk⟩:∃ k,n=2*k ∨ n=2*k+1:=⟨n/2,by omega⟩
  · subst hk
    obtain ⟨m,rfl⟩:∃ m,k=m+3:=⟨k-3,by omega⟩;unfold uf pathIndex;have e1:(2*(m+3)-2)^2=4*m^2+16*m+16:=by rw [show 2*(m+3)-2=2*m+4 from by omega]; ring
    have e2:(2*(m+3)-1)^2=4*m^2+20*m+25:=by rw [show 2*(m+3)-1=2*m+5 from by omega]; ring
    have hf:(2*(m+3)-(2*(m+3)-2)-1)*(2*(2*(m+3)-2)-1)=4*m+7:=by rw [show 2*(m+3)-(2*(m+3)-2)-1=1 from by omega,show 2*(m+3)-2=2*m+4 from by omega]; omega
    omega
  · subst hk
    obtain ⟨m,rfl⟩:∃ m,k=m+3:=⟨k-3,by omega⟩;unfold uf pathIndex;have e1:(2*(m+3)+1-2)^2=4*m^2+20*m+25:=by rw [show 2*(m+3)+1-2=2*m+5 from by omega]; ring
    have e2:(2*(m+3)+1-1)^2=4*m^2+24*m+36:=by rw [show 2*(m+3)+1-1=2*m+6 from by omega]; ring
    have hf:(2*(m+3)+1-(2*(m+3)+1-2)-1)*(2*(2*(m+3)+1-2)-1)=4*m+9:=by rw [show 2*(m+3)+1-(2*(m+3)+1-2)-1=1 from by omega,show 2*(m+3)+1-2=2*m+5 from by omega]; omega
    omega
 obtain ⟨hu2,hab,hbf⟩:=hid
 refine ⟨by omega,hab,?_,?_,?_,?_⟩
 · obtain ⟨G,ht,hs⟩:=esf hn
   exact ⟨G,ht,xsf ht hn hs⟩
 · obtain ⟨G,ht,hs⟩:=esp hn (Or.inl rfl)
   refine ⟨G,ht,?_⟩;have h:=xss ht hn (Or.inl rfl) hs;rw [show max 1 (n-2-1)=n-3 from by omega] at h;omega
 · obtain ⟨G,ht,hs⟩:=esp hn (Or.inr rfl)
   refine ⟨G,ht,?_⟩;have h:=xss ht hn (Or.inr rfl) hs;rw [show max 2 (n-2-2)=n-4 from by omega] at h;omega
 · intro G hG
   set d:=diamG G with hddef;have hd2:2≤ d:=dg2 hG (by omega);obtain ⟨p,hp⟩:=dsp (by omega) hG rfl;set q:Fin (d+1)→ Fin n:=fun i => p i.val with hq;have zf:geo G q:=fun i j => hp i.val (by omega) j.val (by omega)
   have zg:Function.Injective q:=spi zf;have hdle:d+1≤ n:=by
    have h:=Fintype.card_le_of_injective q zg
    simpa using h
   have hxl:xi G≤ uf n d:=sud hG hd2 rfl hdle hp;have hrF:spine G (n-1) (fun _ => False)→ xi G=pathIndex (n-1):=fun hs => xsf hG hn hs;have hr1:spine G (n-2) (fun i => i=1)→ xi G=(3*(n-1)^2)/2-n:=by
    intro hs;have h:=xss hG hn (Or.inl rfl) hs;rw [show max 1 (n-2-1)=n-3 from by omega] at h;omega
   have hr2:spine G (n-2) (fun i => i=2)→ xi G=(3*(n-1)^2)/2-n-2:=by
    intro hs;have h:=xss hG hn (Or.inr rfl) hs;rw [show max 2 (n-2-2)=n-4 from by omega] at h;omega
   by_cases hd1:d=n-1
   · have hbi:spine G (n-1) (fun _ => False):=by
      refine ⟨fun i => p i.val,fun i j => hp i.val (by omega) j.val (by omega),?_⟩;intro w hw;exfalso;apply hw;have qa:=cci zg;have hwS:w∈(image q univ)ᶜ:=by
       rw [mem_compl,mem_image];push_neg;intro i _;exact fun h => hw ⟨⟨i.val,by omega⟩,by rw [hq] at h; exact h⟩
      have :((image q univ)ᶜ).card=0:=by omega
      rw [card_eq_zero] at this;rw [this] at hwS;simp at hwS
     have hxi:xi G=pathIndex (n-1):=hrF hbi;refine ⟨⟨fun _ => hbi,fun _ => hxi⟩,⟨fun h => by omega,fun hs => by have:=hr1 hs; omega⟩,
      ⟨fun h => by omega,fun hs => by have:=hr2 hs; omega⟩,Or.inl hxi⟩
   by_cases hd2c:d=n-2
   · have hcs:((image q univ)ᶜ).card=1:=by have h:=cci zg; omega
     obtain ⟨w,hwS⟩:=card_eq_one.mp hcs;have hw:∀ i≤ d,w ≠ p i:=by
      intro i hi hwi;have hwmem:w∈(image q univ)ᶜ:=by rw [hwS]; exact mem_singleton_self w
      rw [mem_compl,mem_image] at hwmem;exact hwmem ⟨⟨i,by omega⟩,mem_univ _,hwi.symm⟩
     have hoff:∀ v:Fin n,(∀ i≤ d,v ≠ p i)→ v=w:=by
      intro v hv;have hvmem:v∈(image q univ)ᶜ:=by
       rw [mem_compl,mem_image];push_neg;intro i _;exact Ne.symm (hv i.val (by omega))
      rw [hwS] at hvmem;exact mem_singleton.mp hvmem
     obtain ⟨u,hu⟩:∃ u,G.Adj w u:=by
      have qm:=dpt hG (by omega) w;unfold degree at qm;obtain ⟨u,hu⟩:=card_pos.mp (by omega : 0<(G.neighborFinset w).card);exact ⟨u,(mem_neighborFinset G w u).mp hu⟩
     obtain ⟨j,hjle,huj⟩:∃ j≤ d,u=p j:=by
      by_contra hcon;push_neg at hcon;have hu_eq:u=w:=hoff u hcon;rw [hu_eq] at hu;exact G.ne_of_adj hu rfl
     rw [huj] at hu;have hj1:1≤ j:=by
      have qb:=doa hG hp hw hjle hu d le_rfl;have hle:=dld (G:=G) w (p d);unfold Nat.dist at qb;omega
     have hj2:j≤ d-1:=by
      have qb:=doa hG hp hw hjle hu 0 (by omega);have hle:=dld (G:=G) w (p 0);unfold Nat.dist at qb;omega
     have hxf:xi G=pathIndex d+1+2*max j (d-j):=xes hG hd2 rfl (by omega) hp hw hj1 hj2 hu;have zH:G.degree w=1:=by
      apply d1s hu;intro v hv;obtain ⟨k,hkle,hvk⟩:∃ k≤ d,v=p k:=by
       by_contra hcon;push_neg at hcon;have hv_eq:v=w:=hoff v hcon;rw [hv_eq] at hv;exact G.ne_of_adj hv rfl
      rw [hvk] at hv ⊢;have qb:=doa hG hp hw hjle hu k hkle;rw [d1 hv] at qb;have hkj:k=j:=by unfold Nat.dist at qb; omega
      rw [hkj]
     have hso:∀ t:ℕ,t≤ d→ (j=t ∨ j=d-t)→ spine G d (fun i => i=t):=by
      intro t ht hjor;rcases hjor with rfl | hj_eq
      · refine ⟨q,zf,?_⟩
        intro v hv;have hv_eq:v=w:=hoff v (by
         intro i hi hvi;apply hv;exact ⟨⟨i,by omega⟩,hvi.symm⟩)
        refine ⟨by rw [hv_eq]; exact zH,⟨j,by omega⟩,rfl,?_⟩;rw [hv_eq];exact hu
      · refine ⟨fun i => p (d-i.val),?_,?_⟩
        · intro i1 i2
          rw [hp (d-i1.val) (by omega) (d-i2.val) (by omega)];unfold Nat.dist;omega
        · intro v hv
          have hv_eq:v=w:=hoff v (by
           intro i hi hvi;apply hv;exact ⟨⟨d-i,by omega⟩,by show p (d-(d-i))=v; rw [show d-(d-i)=i from by omega]; exact hvi.symm⟩)
          refine ⟨by rw [hv_eq]; exact zH,⟨t,by omega⟩,rfl,?_⟩;rw [hv_eq];show G.Adj w (p (d-t));rw [← hj_eq];exact hu
     rw [hd2c] at hxf
     have haN:max j (d-j)≤ d-1:=by omega
     have hxi_b:xi G=(3*(n-1)^2)/2-n ↔ max j (d-j)=d-1:=by omega
     have hxi_c:xi G=(3*(n-1)^2)/2-n-2 ↔ max j (d-j)=d-2:=by omega
     refine ⟨⟨fun h => by omega,fun hs => by have:=hrF hs; omega⟩,
      ⟨fun h => ?_,fun hs => hr1 hs⟩,
      ⟨fun h => ?_,fun hs => hr2 hs⟩,?_⟩
     · have qq:max j (d-j)=d-1:=hxi_b.mp h
       have hjor:j=1 ∨ j=d-1:=by omega
       have hs:=hso 1 (by omega) hjor
       rwa [hd2c] at hs
     · have qq:max j (d-j)=d-2:=hxi_c.mp h
       have hjor:j=2 ∨ j=d-2:=by omega
       have hs:=hso 2 (by omega) hjor
       rwa [hd2c] at hs
     · by_cases qq:max j (d-j)=d-1
       · exact Or.inr (Or.inl (hxi_b.mpr qq))
       · exact Or.inr (Or.inr (by omega))
   · have hd3:d≤ n-3:=by omega
     have zI:uf n d≤ uf n (n-3):=by
      have h:=ufm (n:=n) (n-3-d) d hd2 (by omega)
      rwa [show d+(n-3-d)=n-3 from by omega] at h
     have zJ:uf n (n-3)+3≤ uf n (n-2):=by
      have h:=ufg (d:=n-3) (m:=1) (by omega)
      rwa [show n-3+1+2=n from by omega,show n-3+1=n-2 from by omega] at h
     have hxi:xi G≤ (3*(n-1)^2)/2-n-2:=by omega
     refine ⟨⟨fun h => by omega,fun hs => by have:=hrF hs; omega⟩,
      ⟨fun h => by omega,fun hs => by have:=hr1 hs; omega⟩,
      ⟨fun h => by omega,fun hs => by have:=hr2 hs; omega⟩,Or.inr (Or.inr hxi)⟩

end Sub.S9499
