import Mathlib
import Audit.A7603

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9491

open Finset SimpleGraph Audit.A7603
open scoped Classical
lemma dle {n:ℕ} {G:Graph n} (u v:Fin n):G.dist u v≤ecc G u:=by
 unfold ecc
 exact le_sup (mem_univ v)
lemma elf {n:ℕ} {G:Graph n} {u:Fin n} {k:ℕ}
  (h:∀ v,G.dist u v≤k):ecc G u≤k:=by
 unfold ecc
 apply Finset.sup_le
 intro v _
 exact h v
lemma eeo {n:ℕ} {G:Graph n} {u v:Fin n} {k:ℕ}
  (h:∀ w,G.dist u w≤k) (hv:G.dist u v=k):ecc G u=k:=
 le_antisymm (elf h) (hv.ge.trans (dle u v))
lemma sdt {n:ℕ} {G:Graph n} (hG:G.IsTree) :
  ∑ x:Fin n,G.degree x=2*n - 2:=by
 have h1:G.edgeFinset.card+1=n:=by
  have h:=hG.card_edgeFinset
  rwa [Fintype.card_fin] at h
 have h2:=sum_degrees_eq_twice_card_edges G
 omega
lemma adn {n:ℕ} {G:Graph n} (hG:G.IsTree) (u:Fin n)
  {v w:Fin n} (h:G.Adj v w):G.dist u v≠G.dist u w:=by
 rcases hG.dist_eq_dist_add_one_of_adj u h with h1 | h1<;>omega
lemma dal {n:ℕ} {G:Graph n} {x y:Fin n} (h:G.Adj x y) :
  G.dist x y≤1:=by
 have:=dist_le (Walk.cons h Walk.nil)
 simpa using this
lemma d1 {n:ℕ} {G:Graph n} {x y:Fin n} (h:G.Adj x y) :
  G.dist x y=1:=
 dist_eq_one_iff_adj.mpr h
lemma dtl {n:ℕ} {G:Graph n} (hG:G.IsTree) (x y z:Fin n) :
  G.dist x z≤G.dist x y+G.dist y z:=
 hG.connected.dist_triangle
lemma ne1 {n:ℕ} {G:Graph n} {w a b:Fin n}
  (hdeg:G.degree w=1) (ha:G.Adj w a) (hb:G.Adj w b):a=b:=by
 have hcard:G.neighborFinset w={a}:=by
  apply eq_singleton_iff_unique_mem.mpr
  constructor
  ·exact (mem_neighborFinset G w _).mpr ha
  ·intro x hx
   have h1:G.neighborFinset w={a}∨True:=Or.inr trivial
   by_contra hne
   have hsub:({a,x}:Finset (Fin n)) ⊆ G.neighborFinset w:=by
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl | rfl
    ·exact (mem_neighborFinset G w _).mpr ha
    ·exact hx
   have hc:=card_le_card hsub
   rw [card_pair (Ne.symm hne)] at hc
   unfold degree at hdeg
   omega
 have hbmem:b∈G.neighborFinset w:=(mem_neighborFinset G w b).mpr hb
 rw [hcard] at hbmem
 exact (mem_singleton.mp hbmem).symm
lemma d1s {n:ℕ} {G:Graph n} {w a:Fin n}
  (ha:G.Adj w a) (hsub:∀ v,G.Adj w v → v=a):G.degree w=1:=by
 unfold degree
 have hset:G.neighborFinset w={a}:=by
  ext v
  simp only [mem_neighborFinset,mem_singleton]
  exact ⟨hsub v,fun h=>h.symm ▸ ha⟩
 rw [hset,card_singleton]
lemma dl {n:ℕ} {G:Graph n} (hG:G.IsTree) {w u v:Fin n}
  (hdeg:G.degree w=1) (hu:G.Adj w u) (hv:v≠w) :
  G.dist w v=G.dist u v+1:=by
 obtain ⟨p,hp⟩:=hG.connected.exists_walk_length_eq_dist w v
 cases p with
 | nil=>exact absurd rfl hv
 | cons h p=>
  have hxu:_=u:=ne1 hdeg h hu
  have hle:G.dist u v≤p.length:=by
   rw [← hxu]
   exact dist_le p
  have hupper:G.dist w v≤G.dist u v+1:=by
   calc G.dist w v≤G.dist w u+G.dist u v:=dtl hG w u v
    _=G.dist u v+1:=by rw [d1 hu]; omega
  simp only [Walk.length_cons] at hp
  omega
lemma se1 {n:ℕ} {s:Finset (Fin n)} {f:Fin n → ℕ}
  (h1:∀ v∈s,1≤f v) (hsum:∑ v∈s,f v=s.card) :
  ∀ v∈s,f v=1:=by
 intro v hv
 have hconst:∑ _v∈s,1=s.card:=by simp
 have h:=(sum_eq_sum_iff_of_le h1).mp (by rw [hconst,hsum])
 exact (h v hv).symm
lemma spi {n d:ℕ} {G:Graph n} {p:Fin (d+1) → Fin n}
  (hgeo:geo G p):Function.Injective p:=by
 intro i j hij
 have h:=hgeo i j
 rw [hij] at h
 simp at h
 exact Fin.ext (by unfold Nat.dist at h; omega)
lemma ssc {n d:ℕ} {p:Fin (d+1) → Fin n}
  (hinj:Function.Injective p) (f:Fin n → ℕ) :
  ∑ x:Fin n,f x=(∑ i,f (p i))+∑ w∈(image p univ)ᶜ,f w:=by
 rw [← sum_add_sum_compl (image p univ) f]
 congr 1
 rw [sum_image]
 intro i _ j _ hij
 exact hinj hij
lemma cci {n d:ℕ} {p:Fin (d+1) → Fin n}
  (hinj:Function.Injective p):((image p univ)ᶜ).card=n - (d+1):=by
 rw [card_compl,card_image_of_injective _ hinj,card_univ,Fintype.card_fin,
  Fintype.card_fin]
lemma xs {n:ℕ} (hn:3≤n) {G:Graph n} (hG:G.IsTree)
  (h:starShape G):xi G=3*(n - 1):=by
 obtain ⟨u,huniv,hleaf⟩:=h
 have hdeg_u:G.degree u=n - 1:=by
  unfold degree
  have hset:G.neighborFinset u=univ.erase u:=by
   ext v
   simp only [mem_neighborFinset,mem_erase,mem_univ,and_true]
   constructor
   ·intro hadj hvu
    rw [hvu] at hadj
    exact G.irrefl hadj
   ·intro hv
    exact huniv v hv
  rw [hset,card_erase_of_mem (mem_univ u),card_univ,Fintype.card_fin]
 haveI:Nontrivial (Fin n):=⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩
 obtain ⟨v0,hv0⟩:=exists_ne u
 have hecc_u:ecc G u=1:=by
  apply eeo (v:=v0)
  ·intro v
   by_cases hv:v=u
   ·rw [hv]; simp
   ·rw [d1 (huniv v hv)]
  ·exact d1 (huniv v0 hv0)
 have hecc_leaf:∀ v:Fin n,v≠u → ecc G v=2:=by
  intro v hv
  obtain ⟨w,hw⟩:∃ w:Fin n,w∉({u,v}:Finset (Fin n)):=by
   by_contra hcon
   push_neg at hcon
   have hsub:(univ:Finset (Fin n)) ⊆ {u,v}:=fun x _=>hcon x
   have hc:=card_le_card hsub
   rw [card_univ,Fintype.card_fin] at hc
   have h2:({u,v}:Finset (Fin n)).card≤2:=by
    calc ({u,v}:Finset (Fin n)).card
≤({v}:Finset (Fin n)).card+1:=card_insert_le _ _
     _=2:=by simp
   omega
  simp only [mem_insert,mem_singleton,not_or] at hw
  apply eeo (v:=w)
  ·intro x
   by_cases hx:x=u
   ·rw [hx,d1 (huniv v hv).symm]
    omega
   ·calc G.dist v x≤G.dist v u+G.dist u x:=dtl hG v u x
     _=2:=by
       rw [d1 (huniv v hv).symm,
        d1 (huniv x hx)]
  ·have hle:G.dist v w≤2:=by
    calc G.dist v w≤G.dist v u+G.dist u w:=dtl hG v u w
     _=2:=by
       rw [d1 (huniv v hv).symm,
        d1 (huniv w hw.1)]
   have hge:2≤G.dist v w:=by
    rcases Nat.lt_or_ge (G.dist v w) 2 with hlt | hge
    ·interval_cases hd:G.dist v w
     ·exact absurd (hG.connected.dist_eq_zero_iff.mp hd) (fun h=>hw.2 h.symm)
     ·have hadj:G.Adj v w:=dist_eq_one_iff_adj.mp hd
      have heq:u=w:=
       ne1 (hleaf v hv) (huniv v hv).symm hadj
      exact absurd heq.symm hw.1
    ·exact hge
   omega
 unfold xi
 rw [← sum_erase_add _ _ (mem_univ u),hdeg_u,hecc_u,mul_one]
 have herase:∑ v∈univ.erase u,G.degree v*ecc G v=2*(n - 1):=by
  rw [sum_congr rfl (g:=fun _v:Fin n=>2) (fun v hv=>by
   have hvne:v≠u:=(mem_erase.mp hv).1
   rw [hleaf v hvne,hecc_leaf v hvne])]
  rw [sum_const,card_erase_of_mem (mem_univ u),card_univ,Fintype.card_fin,
   smul_eq_mul]
  ring
 rw [herase]
 omega
lemma xm3 {n:ℕ} (hn:6≤n) {G:Graph n} (hG:G.IsTree)
  (h:midTree G 3):xi G=5*n - 6:=by
 obtain ⟨p,hgeo,hextra⟩:=h
 have hinj:Function.Injective p:=spi hgeo
 have hne:∀ i j:Fin 4,i≠j → p i≠p j:=
  fun i j hij hp=>hij (hinj hp)
 have hextra':∀ w:Fin n,w∉Set.range p →
   G.degree w=1∧(G.Adj w (p 1)∨G.Adj w (p 2)):=by
  intro w hw
  obtain ⟨hdeg,i,hi,hadj⟩:=hextra w hw
  refine ⟨hdeg,?_⟩
  have hi':i.val=1∨i.val=2:=by
   have:=hi
   norm_num at this
   exact this
  rcases hi' with hi1 | hi2
  ·left
   have:i=1:=Fin.ext hi1
   rwa [this] at hadj
  ·right
   have:i=2:=Fin.ext hi2
   rwa [this] at hadj
 have hadj01:G.Adj (p 0) (p 1):=by
  apply dist_eq_one_iff_adj.mp
  rw [hgeo]
  decide
 have hadj12:G.Adj (p 1) (p 2):=by
  apply dist_eq_one_iff_adj.mp
  rw [hgeo]
  decide
 have hadj23:G.Adj (p 2) (p 3):=by
  apply dist_eq_one_iff_adj.mp
  rw [hgeo]
  decide
 have hcenter:∀ v:Fin n,G.dist (p 1) v≤2∧G.dist (p 2) v≤2:=by
  intro v
  by_cases hv:v∈Set.range p
  ·obtain ⟨j,rfl⟩:=hv
   constructor<;>rw [hgeo]<;>fin_cases j<;>decide
  ·obtain ⟨-,hadj⟩:=hextra' v hv
   rcases hadj with hadj | hadj
   ·constructor
    ·rw [d1 hadj.symm]
     omega
    ·calc G.dist (p 2) v≤G.dist (p 2) (p 1)+G.dist (p 1) v:=
        dtl hG _ _ _
      _=2:=by
        rw [d1 hadj12.symm,
         d1 hadj.symm]
   ·constructor
    ·calc G.dist (p 1) v≤G.dist (p 1) (p 2)+G.dist (p 2) v:=
        dtl hG _ _ _
      _=2:=by
        rw [d1 hadj12,d1 hadj.symm]
    ·rw [d1 hadj.symm]
     omega
 have hend:∀ v:Fin n,G.dist (p 0) v≤3∧G.dist (p 3) v≤3:=by
  intro v
  by_cases hv:v∈Set.range p
  ·obtain ⟨j,rfl⟩:=hv
   constructor<;>rw [hgeo]<;>fin_cases j<;>decide
  ·obtain ⟨-,hadj⟩:=hextra' v hv
   rcases hadj with hadj | hadj
   ·constructor
    ·calc G.dist (p 0) v≤G.dist (p 0) (p 1)+G.dist (p 1) v:=
        dtl hG _ _ _
      _=2:=by
        rw [d1 hadj01,d1 hadj.symm]
      _≤3:=by omega
    ·calc G.dist (p 3) v≤G.dist (p 3) (p 1)+G.dist (p 1) v:=
        dtl hG _ _ _
      _=3:=by
        have hd:G.dist (p 3) (p 1)=2:=by rw [hgeo]; decide
        rw [hd,d1 hadj.symm]
   ·constructor
    ·calc G.dist (p 0) v≤G.dist (p 0) (p 2)+G.dist (p 2) v:=
        dtl hG _ _ _
      _=3:=by
        have hd:G.dist (p 0) (p 2)=2:=by rw [hgeo]; decide
        rw [hd,d1 hadj.symm]
    ·calc G.dist (p 3) v≤G.dist (p 3) (p 2)+G.dist (p 2) v:=
        dtl hG _ _ _
      _=2:=by
        rw [d1 hadj23.symm,
         d1 hadj.symm]
      _≤3:=by omega
 have hecc1:ecc G (p 1)=2:=by
  apply eeo (v:=p 3)
  ·intro v; exact (hcenter v).1
  ·rw [hgeo]; decide
 have hecc2:ecc G (p 2)=2:=by
  apply eeo (v:=p 0)
  ·intro v; exact (hcenter v).2
  ·rw [hgeo]; decide
 have hecc0:ecc G (p 0)=3:=by
  apply eeo (v:=p 3)
  ·intro v; exact (hend v).1
  ·rw [hgeo]; decide
 have hecc3:ecc G (p 3)=3:=by
  apply eeo (v:=p 0)
  ·intro v; exact (hend v).2
  ·rw [hgeo]; decide
 have hecc_extra:∀ w:Fin n,w∉Set.range p → ecc G w=3:=by
  intro w hw
  obtain ⟨hdeg,hadj⟩:=hextra' w hw
  rcases hadj with hadj | hadj
  ·apply eeo (v:=p 3)
   ·intro v
    calc G.dist w v≤G.dist w (p 1)+G.dist (p 1) v:=
       dtl hG _ _ _
     _≤1+2:=by
       rw [d1 hadj]
       exact Nat.add_le_add_left (hcenter v).1 1
   ·have hw3:p 3≠w:=fun h=>hw ⟨3,h⟩
    rw [dl hG hdeg hadj hw3,hgeo]
    decide
  ·apply eeo (v:=p 0)
   ·intro v
    calc G.dist w v≤G.dist w (p 2)+G.dist (p 2) v:=
       dtl hG _ _ _
     _≤1+2:=by
       rw [d1 hadj]
       exact Nat.add_le_add_left (hcenter v).2 1
   ·have hw0:p 0≠w:=fun h=>hw ⟨0,h⟩
    rw [dl hG hdeg hadj hw0,hgeo]
    decide
 have hdeg0:G.degree (p 0)=1:=by
  apply d1s hadj01
  intro v hadj
  by_cases hv:v∈Set.range p
  ·obtain ⟨j,rfl⟩:=hv
   have hd:G.dist (p 0) (p j)=1:=d1 hadj
   rw [hgeo] at hd
   fin_cases j<;>simp_all [Nat.dist]
  ·obtain ⟨hdegv,hadjv⟩:=hextra' v hv
   rcases hadjv with hadjv | hadjv
   ·have heq:p 0=p 1:=
     ne1 hdegv hadj.symm hadjv
    exact absurd heq (hne 0 1 (by decide))
   ·have heq:p 0=p 2:=
     ne1 hdegv hadj.symm hadjv
    exact absurd heq (hne 0 2 (by decide))
 have hdeg3:G.degree (p 3)=1:=by
  apply d1s hadj23.symm
  intro v hadj
  by_cases hv:v∈Set.range p
  ·obtain ⟨j,rfl⟩:=hv
   have hd:G.dist (p 3) (p j)=1:=d1 hadj
   rw [hgeo] at hd
   fin_cases j<;>simp_all [Nat.dist]
  ·obtain ⟨hdegv,hadjv⟩:=hextra' v hv
   rcases hadjv with hadjv | hadjv
   ·have heq:p 3=p 1:=
     ne1 hdegv hadj.symm hadjv
    exact absurd heq (hne 3 1 (by decide))
   ·have heq:p 3=p 2:=
     ne1 hdegv hadj.symm hadjv
    exact absurd heq (hne 3 2 (by decide))
 have hcompl_card:((image p univ)ᶜ).card=n - 4:=by
  have h:=cci (p:=p) hinj
  omega
 have hdeg_sum:G.degree (p 1)+G.degree (p 2)=n:=by
  have hsplit:(∑ x:Fin n,G.degree x)=
    (∑ i:Fin 4,G.degree (p i))+∑ w∈(image p univ)ᶜ,G.degree w:=
   ssc hinj (fun x=>G.degree x)
  have htotal:=sdt hG
  have hspine:∑ i:Fin 4,G.degree (p i)=
    G.degree (p 0)+G.degree (p 1)+G.degree (p 2)+G.degree (p 3):=by
   simp [Fin.sum_univ_succ]
   ring
  have hextra_sum:∑ w∈(image p univ)ᶜ,G.degree w=n - 4:=by
   rw [sum_congr rfl (g:=fun _w:Fin n=>1) (fun w hw=>by
    have hw':w∉Set.range p:=by
     intro hwr
     obtain ⟨j,hj⟩:=hwr
     exact (mem_compl.mp hw) (mem_image.mpr ⟨j,mem_univ j,hj⟩)
    exact (hextra' w hw').1)]
   rw [sum_const,hcompl_card,smul_eq_mul,mul_one]
  omega
 have hxi_split:xi G=
   (G.degree (p 0)*ecc G (p 0)+G.degree (p 1)*ecc G (p 1)+
    G.degree (p 2)*ecc G (p 2)+G.degree (p 3)*ecc G (p 3))+
    3*(n - 4):=by
  unfold xi
  rw [ssc hinj]
  congr 1
  ·simp [Fin.sum_univ_succ]
   ring
  ·rw [sum_congr rfl (g:=fun _w:Fin n=>3) (fun w hw=>by
    have hw':w∉Set.range p:=by
     intro hwr
     obtain ⟨j,hj⟩:=hwr
     exact (mem_compl.mp hw) (mem_image.mpr ⟨j,mem_univ j,hj⟩)
    rw [(hextra' w hw').1,hecc_extra w hw'])]
   rw [sum_const,hcompl_card,smul_eq_mul,mul_comm]
 rw [hxi_split,hdeg0,hdeg3,hecc0,hecc1,hecc2,hecc3]
 omega
lemma xm4 {n:ℕ} (hn:6≤n) {G:Graph n} (hG:G.IsTree)
  (h:midTree G 4):xi G=5*n - 1:=by
 obtain ⟨p,hgeo,hextra⟩:=h
 have hinj:Function.Injective p:=spi hgeo
 have hne:∀ i j:Fin 5,i≠j → p i≠p j:=
  fun i j hij hp=>hij (hinj hp)
 have hextra':∀ w:Fin n,w∉Set.range p →
   G.degree w=1∧G.Adj w (p 2):=by
  intro w hw
  obtain ⟨hdeg,i,hi,hadj⟩:=hextra w hw
  refine ⟨hdeg,?_⟩
  have hi':i.val=2:=by
   have:=hi
   norm_num at this
   simpa using this
  have:i=2:=Fin.ext hi'
  rwa [this] at hadj
 have hadj01:G.Adj (p 0) (p 1):=by
  apply dist_eq_one_iff_adj.mp
  rw [hgeo]; decide
 have hadj12:G.Adj (p 1) (p 2):=by
  apply dist_eq_one_iff_adj.mp
  rw [hgeo]; decide
 have hadj23:G.Adj (p 2) (p 3):=by
  apply dist_eq_one_iff_adj.mp
  rw [hgeo]; decide
 have hadj34:G.Adj (p 3) (p 4):=by
  apply dist_eq_one_iff_adj.mp
  rw [hgeo]; decide
 have hdist2:∀ v:Fin n,G.dist (p 2) v≤2:=by
  intro v
  by_cases hv:v∈Set.range p
  ·obtain ⟨j,rfl⟩:=hv
   rw [hgeo]
   fin_cases j<;>decide
  ·obtain ⟨-,hadj⟩:=hextra' v hv
   rw [d1 hadj.symm]
   omega
 have hdist13:∀ v:Fin n,G.dist (p 1) v≤3∧G.dist (p 3) v≤3:=by
  intro v
  by_cases hv:v∈Set.range p
  ·obtain ⟨j,rfl⟩:=hv
   constructor<;>rw [hgeo]<;>fin_cases j<;>decide
  ·obtain ⟨-,hadj⟩:=hextra' v hv
   constructor
   ·calc G.dist (p 1) v≤G.dist (p 1) (p 2)+G.dist (p 2) v:=
       dtl hG _ _ _
     _=2:=by
       rw [d1 hadj12,d1 hadj.symm]
     _≤3:=by omega
   ·calc G.dist (p 3) v≤G.dist (p 3) (p 2)+G.dist (p 2) v:=
       dtl hG _ _ _
     _=2:=by
       rw [d1 hadj23.symm,
        d1 hadj.symm]
     _≤3:=by omega
 have hdist04:∀ v:Fin n,G.dist (p 0) v≤4∧G.dist (p 4) v≤4:=by
  intro v
  by_cases hv:v∈Set.range p
  ·obtain ⟨j,rfl⟩:=hv
   constructor<;>rw [hgeo]<;>fin_cases j<;>decide
  ·obtain ⟨-,hadj⟩:=hextra' v hv
   constructor
   ·calc G.dist (p 0) v≤G.dist (p 0) (p 2)+G.dist (p 2) v:=
       dtl hG _ _ _
     _=3:=by
       have hd:G.dist (p 0) (p 2)=2:=by rw [hgeo]; decide
       rw [hd,d1 hadj.symm]
     _≤4:=by omega
   ·calc G.dist (p 4) v≤G.dist (p 4) (p 2)+G.dist (p 2) v:=
       dtl hG _ _ _
     _=3:=by
       have hd:G.dist (p 4) (p 2)=2:=by rw [hgeo]; decide
       rw [hd,d1 hadj.symm]
     _≤4:=by omega
 have hecc2:ecc G (p 2)=2:=by
  apply eeo (v:=p 0)
  ·exact hdist2
  ·rw [hgeo]; decide
 have hecc1:ecc G (p 1)=3:=by
  apply eeo (v:=p 4)
  ·intro v; exact (hdist13 v).1
  ·rw [hgeo]; decide
 have hecc3:ecc G (p 3)=3:=by
  apply eeo (v:=p 0)
  ·intro v; exact (hdist13 v).2
  ·rw [hgeo]; decide
 have hecc0:ecc G (p 0)=4:=by
  apply eeo (v:=p 4)
  ·intro v; exact (hdist04 v).1
  ·rw [hgeo]; decide
 have hecc4:ecc G (p 4)=4:=by
  apply eeo (v:=p 0)
  ·intro v; exact (hdist04 v).2
  ·rw [hgeo]; decide
 have hecc_extra:∀ w:Fin n,w∉Set.range p → ecc G w=3:=by
  intro w hw
  obtain ⟨hdeg,hadj⟩:=hextra' w hw
  apply eeo (v:=p 0)
  ·intro v
   calc G.dist w v≤G.dist w (p 2)+G.dist (p 2) v:=
      dtl hG _ _ _
    _≤1+2:=by
      rw [d1 hadj]
      exact Nat.add_le_add_left (hdist2 v) 1
  ·have hw0:p 0≠w:=fun h=>hw ⟨0,h⟩
   rw [dl hG hdeg hadj hw0,hgeo]
   decide
 have hdeg0:G.degree (p 0)=1:=by
  apply d1s hadj01
  intro v hadj
  by_cases hv:v∈Set.range p
  ·obtain ⟨j,rfl⟩:=hv
   have hd:G.dist (p 0) (p j)=1:=d1 hadj
   rw [hgeo] at hd
   fin_cases j<;>simp_all [Nat.dist]
  ·obtain ⟨hdegv,hadjv⟩:=hextra' v hv
   have heq:p 0=p 2:=
    ne1 hdegv hadj.symm hadjv
   exact absurd heq (hne 0 2 (by decide))
 have hdeg4:G.degree (p 4)=1:=by
  apply d1s hadj34.symm
  intro v hadj
  by_cases hv:v∈Set.range p
  ·obtain ⟨j,rfl⟩:=hv
   have hd:G.dist (p 4) (p j)=1:=d1 hadj
   rw [hgeo] at hd
   fin_cases j<;>simp_all [Nat.dist]
  ·obtain ⟨hdegv,hadjv⟩:=hextra' v hv
   have heq:p 4=p 2:=
    ne1 hdegv hadj.symm hadjv
   exact absurd heq (hne 4 2 (by decide))
 have hdeg1:G.degree (p 1)=2:=by
  have hset:G.neighborFinset (p 1)={p 0,p 2}:=by
   ext v
   simp only [mem_neighborFinset,mem_insert,mem_singleton]
   constructor
   ·intro hadj
    by_cases hv:v∈Set.range p
    ·obtain ⟨j,rfl⟩:=hv
     have hd:G.dist (p 1) (p j)=1:=d1 hadj
     rw [hgeo] at hd
     fin_cases j<;>simp_all [Nat.dist]
    ·obtain ⟨hdegv,hadjv⟩:=hextra' v hv
     have heq:p 1=p 2:=
      ne1 hdegv hadj.symm hadjv
     exact absurd heq (hne 1 2 (by decide))
   ·rintro (rfl | rfl)
    ·exact hadj01.symm
    ·exact hadj12
  unfold degree
  rw [hset,card_pair (hne 0 2 (by decide))]
 have hdeg3:G.degree (p 3)=2:=by
  have hset:G.neighborFinset (p 3)={p 2,p 4}:=by
   ext v
   simp only [mem_neighborFinset,mem_insert,mem_singleton]
   constructor
   ·intro hadj
    by_cases hv:v∈Set.range p
    ·obtain ⟨j,rfl⟩:=hv
     have hd:G.dist (p 3) (p j)=1:=d1 hadj
     rw [hgeo] at hd
     fin_cases j<;>simp_all [Nat.dist]
    ·obtain ⟨hdegv,hadjv⟩:=hextra' v hv
     have heq:p 3=p 2:=
      ne1 hdegv hadj.symm hadjv
     exact absurd heq (hne 3 2 (by decide))
   ·rintro (rfl | rfl)
    ·exact hadj23.symm
    ·exact hadj34
  unfold degree
  rw [hset,card_pair (hne 2 4 (by decide))]
 have hcompl_card:((image p univ)ᶜ).card=n - 5:=by
  have h:=cci (p:=p) hinj
  omega
 have hdeg2:G.degree (p 2)=n - 3:=by
  have hsplit:(∑ x:Fin n,G.degree x)=
    (∑ i:Fin 5,G.degree (p i))+∑ w∈(image p univ)ᶜ,G.degree w:=
   ssc hinj (fun x=>G.degree x)
  have htotal:=sdt hG
  have hspine:∑ i:Fin 5,G.degree (p i)=
    G.degree (p 0)+G.degree (p 1)+G.degree (p 2)+
     G.degree (p 3)+G.degree (p 4):=by
   simp [Fin.sum_univ_succ]
   ring
  have hextra_sum:∑ w∈(image p univ)ᶜ,G.degree w=n - 5:=by
   rw [sum_congr rfl (g:=fun _w:Fin n=>1) (fun w hw=>by
    have hw':w∉Set.range p:=by
     intro hwr
     obtain ⟨j,hj⟩:=hwr
     exact (mem_compl.mp hw) (mem_image.mpr ⟨j,mem_univ j,hj⟩)
    exact (hextra' w hw').1)]
   rw [sum_const,hcompl_card,smul_eq_mul,mul_one]
  omega
 have hxi_split:xi G=
   (G.degree (p 0)*ecc G (p 0)+G.degree (p 1)*ecc G (p 1)+
    G.degree (p 2)*ecc G (p 2)+G.degree (p 3)*ecc G (p 3)+
    G.degree (p 4)*ecc G (p 4))+3*(n - 5):=by
  unfold xi
  rw [ssc hinj]
  congr 1
  ·simp [Fin.sum_univ_succ]
   ring
  ·rw [sum_congr rfl (g:=fun _w:Fin n=>3) (fun w hw=>by
    have hw':w∉Set.range p:=by
     intro hwr
     obtain ⟨j,hj⟩:=hwr
     exact (mem_compl.mp hw) (mem_image.mpr ⟨j,mem_univ j,hj⟩)
    rw [(hextra' w hw').1,hecc_extra w hw'])]
   rw [sum_const,hcompl_card,smul_eq_mul,mul_comm]
 rw [hxi_split,hdeg0,hdeg1,hdeg2,hdeg3,hdeg4,
  hecc0,hecc1,hecc2,hecc3,hecc4]
 omega
lemma ea2 {n:ℕ} {G:Graph n} (hG:G.IsTree)
  {x y:Fin n} (h:G.dist x y=2) :
  ∃ a,G.Adj x a∧G.Adj a y:=by
 obtain ⟨p,hp⟩:=hG.connected.exists_walk_length_eq_dist x y
 rw [h] at hp
 cases p with
 | nil=>simp at hp
 | cons h1 p=>
  cases p with
  | nil=>simp at hp
  | cons h2 p=>
   cases p with
   | nil=>exact ⟨_,h1,h2⟩
   | cons h3 p=>simp at hp
lemma ea3 {n:ℕ} {G:Graph n} (hG:G.IsTree)
  {x y:Fin n} (h:G.dist x y=3) :
  ∃ a b,G.Adj x a∧G.Adj a b∧G.Adj b y:=by
 obtain ⟨p,hp⟩:=hG.connected.exists_walk_length_eq_dist x y
 rw [h] at hp
 cases p with
 | nil=>simp at hp
 | cons h1 p=>
  cases p with
  | nil=>simp at hp
  | cons h2 p=>
   cases p with
   | nil=>simp at hp
   | cons h3 p=>
    cases p with
    | nil=>exact ⟨_,_,h1,h2,h3⟩
    | cons h4 p=>simp at hp
lemma tri {n:ℕ} (hn:6≤n) {G:Graph n} (hG:G.IsTree) :
  (starShape G∧xi G=3*(n - 1))∨
  (midTree G 3∧xi G=5*n - 6)∨
  (midTree G 4∧xi G=5*n - 1)∨
  5*n - 1<xi G:=by
 haveI:Nontrivial (Fin n):=⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩
 obtain ⟨c,-,hcmin⟩:=exists_min_image univ (ecc G)
  ⟨⟨0,by omega⟩,mem_univ _⟩
 have hdeg_pos:∀ x:Fin n,0<G.degree x:=
  fun x=>hG.connected.preconnected.degree_pos_of_nontrivial x
 by_cases hecc3:3≤ecc G c
 ·right; right; right
  have hxi_ge:3*∑ x:Fin n,G.degree x≤xi G:=by
   unfold xi
   rw [mul_sum]
   apply sum_le_sum
   intro x _
   have h1:3≤ecc G x:=le_trans hecc3 (hcmin x (mem_univ x))
   have h2:=Nat.mul_le_mul_left (G.degree x) h1
   omega
  have htotal:=sdt hG
  omega
 ·have hecc_le:ecc G c≤2:=by omega
  have hecc_pos:1≤ecc G c:=by
   obtain ⟨v,hv⟩:=exists_ne c
   have hd:G.dist c v≠0:=by
    intro h0
    exact hv (hG.connected.dist_eq_zero_iff.mp h0).symm
   have:=dle (G:=G) c v
   omega
  rcases (by omega:ecc G c=1∨ecc G c=2) with hecc1 | hecc2
  ·left
   have huniv:universal G c:=by
    intro v hv
    have hdle:G.dist c v≤1:=by
     have:=dle (G:=G) c v
     omega
    have hdne:G.dist c v≠0:=by
     intro h0
     exact hv (hG.connected.dist_eq_zero_iff.mp h0).symm
    have hd:G.dist c v=1:=by omega
    exact dist_eq_one_iff_adj.mp hd
   have hdeg_c:G.degree c=n - 1:=by
    unfold degree
    have hset:G.neighborFinset c=univ.erase c:=by
     ext v
     simp only [mem_neighborFinset,mem_erase,mem_univ,
      and_true]
     constructor
     ·intro hadj hvc
      rw [hvc] at hadj
      exact G.irrefl hadj
     ·intro hv
      exact huniv v hv
    rw [hset,card_erase_of_mem (mem_univ c),card_univ,Fintype.card_fin]
   have hleaf:∀ v:Fin n,v≠c → G.degree v=1:=by
    have hsum_erase:∑ v∈univ.erase c,G.degree v=n - 1:=by
     have hsplit:(∑ x:Fin n,G.degree x)=
       G.degree c+∑ v∈univ.erase c,G.degree v:=by
      rw [← sum_erase_add _ _ (mem_univ c)]
      omega
     have htotal:=sdt hG
     omega
    have hcard:(univ.erase c).card=n - 1:=by
     rw [card_erase_of_mem (mem_univ c),card_univ,Fintype.card_fin]
    intro v hv
    exact se1
     (fun x _=>hdeg_pos x) (by rw [hsum_erase,hcard])
     v (mem_erase.mpr ⟨hv,mem_univ v⟩)
   exact ⟨⟨c,huniv,hleaf⟩,xs (by omega) hG ⟨c,huniv,hleaf⟩⟩
  ·-- layers around center c with ecc=2
   set N:Finset (Fin n):=univ.filter (fun v=>G.dist c v=1) with hNdef
   set X:Finset (Fin n):=univ.filter (fun v=>G.dist c v=2) with hXdef
   have hmemN:∀ v,v∈N↔G.dist c v=1:=by
    intro v; simp [hNdef]
   have hmemX:∀ v,v∈X↔G.dist c v=2:=by
    intro v; simp [hXdef]
   have hdist_le2:∀ v,G.dist c v≤2:=by
    intro v
    have:=dle (G:=G) c v
    omega
   have hclass:∀ v:Fin n,v=c∨v∈N∨v∈X:=by
    intro v
    by_cases hv:v=c
    ·exact Or.inl hv
    ·have hdne:G.dist c v≠0:=by
      intro h0
      exact hv (hG.connected.dist_eq_zero_iff.mp h0).symm
     have hd:=hdist_le2 v
     rcases (by omega:G.dist c v=1∨G.dist c v=2) with h1 | h2
     ·exact Or.inr (Or.inl ((hmemN v).mpr h1))
     ·exact Or.inr (Or.inr ((hmemX v).mpr h2))
   have hdisjNX:Disjoint N X:=by
    rw [Finset.disjoint_left]
    intro v hvN hvX
    have h1:=(hmemN v).mp hvN
    have h2:=(hmemX v).mp hvX
    omega
   have hunion:N ∪ X=univ.erase c:=by
    ext v
    simp only [mem_union,mem_erase,mem_univ,and_true]
    constructor
    ·rintro (hv | hv)
     ·intro hvc
      rw [hvc] at hv
      have:=(hmemN c).mp hv
      simp at this
     ·intro hvc
      rw [hvc] at hv
      have:=(hmemX c).mp hv
      simp at this
    ·intro hv
     rcases hclass v with rfl | hvN | hvX
     ·exact absurd rfl hv
     ·exact Or.inl hvN
     ·exact Or.inr hvX
   have hcardNX:N.card+X.card=n - 1:=by
    have h1:(N ∪ X).card=N.card+X.card:=card_union_of_disjoint hdisjNX
    rw [hunion,card_erase_of_mem (mem_univ c),card_univ,
     Fintype.card_fin] at h1
    omega
   have hdeg_c:G.degree c=N.card:=by
    unfold degree
    congr 1
    ext v
    simp only [mem_neighborFinset]
    rw [hmemN]
    constructor
    ·intro hadj
     exact d1 hadj
    ·intro hd
     exact dist_eq_one_iff_adj.mp hd
   have hadj_layer_ne:∀ {v w:Fin n},G.Adj v w →
     G.dist c v≠G.dist c w:=
    fun h=>adn hG c h
   have hX_neighbor_N:∀ v∈X,∃ u∈N,G.Adj v u:=by
    intro v hv
    have hd:G.dist c v=2:=(hmemX v).mp hv
    obtain ⟨a,hca,hav⟩:=ea2 hG hd
    exact ⟨a,(hmemN a).mpr (d1 hca),hav.symm⟩
   have hneighbor_X_subset:∀ v∈X,G.neighborFinset v ⊆ N:=by
    intro v hv w hw
    have hadj:G.Adj v w:=(mem_neighborFinset G v w).mp hw
    have hd2:G.dist c v=2:=(hmemX v).mp hv
    have hdle:=hdist_le2 w
    have hdne2:G.dist c w≠2:=by
     intro h2
     exact hadj_layer_ne hadj (by omega)
    have hdne0:G.dist c w≠0:=by
     intro h0
     have hwc:w=c:=(hG.connected.dist_eq_zero_iff.mp h0).symm
     rw [hwc] at hadj
     have:G.dist c v=1:=d1 hadj.symm
     omega
    exact (hmemN w).mpr (by omega)
   have hneighbor_N:∀ u∈N,
     G.neighborFinset u=insert c (G.neighborFinset u ∩ X):=by
    intro u hu
    ext w
    simp only [mem_neighborFinset,mem_insert,mem_inter]
    constructor
    ·intro hadj
     by_cases hw:w=c
     ·exact Or.inl hw
     ·right
      refine ⟨hadj,(hmemX w).mpr ?_⟩
      have hd1:G.dist c u=1:=(hmemN u).mp hu
      have hdle:=hdist_le2 w
      have hdne1:G.dist c w≠1:=by
       intro h1
       exact hadj_layer_ne hadj (by omega)
      have hdne0:G.dist c w≠0:=by
       intro h0
       exact hw (hG.connected.dist_eq_zero_iff.mp h0).symm
      omega
    ·rintro (rfl | ⟨hadj,-⟩)
     ·have hd1:G.dist _ u=1:=(hmemN u).mp hu
      exact (dist_eq_one_iff_adj.mp hd1).symm
     ·exact hadj
   have hdouble:(∑ u∈N,(G.neighborFinset u ∩ X).card)=
     ∑ v∈X,(G.neighborFinset v ∩ N).card:=by
    have hcard_ind:∀ (s:Finset (Fin n)) (a:Fin n),
      (G.neighborFinset a ∩ s).card=
       ∑ v∈s,if G.Adj a v then 1 else 0:=by
     intro s a
     have hset:G.neighborFinset a ∩ s=s.filter (G.Adj a):=by
      ext v
      simp [mem_neighborFinset,and_comm]
     rw [hset,card_filter]
    rw [sum_congr rfl (fun u _=>hcard_ind X u),
     sum_congr rfl (fun v _=>hcard_ind N v),sum_comm]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro u _
    by_cases h:G.Adj u v
    ·rw [if_pos h,if_pos h.symm]
    ·rw [if_neg h,if_neg (fun h'=>h h'.symm)]
   have hcount:(∑ v∈X,G.degree v=X.card)∧
     (∑ u∈N,G.degree u=N.card+X.card):=by
    have hsplit:(∑ x:Fin n,G.degree x)=
      G.degree c+(∑ u∈N,G.degree u)+∑ v∈X,G.degree v:=by
     have h1:(∑ x:Fin n,G.degree x)=
       G.degree c+∑ v∈univ.erase c,G.degree v:=by
      rw [← sum_erase_add _ _ (mem_univ c)]
      omega
     rw [h1,← hunion,sum_union hdisjNX]
     omega
    have htotal:=sdt hG
    have hNsum:∑ u∈N,G.degree u=
      N.card+∑ u∈N,(G.neighborFinset u ∩ X).card:=by
     rw [sum_congr rfl (g:=fun u=>1+(G.neighborFinset u ∩ X).card)
      (fun u hu=>by
       unfold degree
       have hnotmem:c∉G.neighborFinset u ∩ X:=by
        intro hc
        have hcX:c∈X:=(mem_inter.mp hc).2
        have hcc:=(hmemX c).mp hcX
        simp at hcc
       nth_rewrite 1 [hneighbor_N u hu]
       rw [card_insert_of_notMem hnotmem]
       omega)]
     rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]
    have hXsum:∑ v∈X,G.degree v=
      ∑ v∈X,(G.neighborFinset v ∩ N).card:=by
     apply sum_congr rfl
     intro v hv
     unfold degree
     rw [inter_eq_left.mpr (hneighbor_X_subset v hv)]
    omega
   have hX_deg_one:∀ v∈X,G.degree v=1:=
    se1 (fun v _=>hdeg_pos v) hcount.1
   have hN_deg_sum:∑ u∈N,G.degree u=N.card+X.card:=hcount.2
   have hX_nonempty:X.Nonempty:=by
    obtain ⟨v,-,hvmax⟩:=exists_max_image univ (G.dist c)
     ⟨⟨0,by omega⟩,mem_univ _⟩
    have hd:G.dist c v=2:=by
     have h1:=dle (G:=G) c v
     have h2:ecc G c≤G.dist c v:=
      elf (fun w=>hvmax w (mem_univ w))
     omega
    exact ⟨v,(hmemX v).mpr hd⟩
   obtain ⟨v0,hv0X⟩:=hX_nonempty
   obtain ⟨u0,hu0N,hv0u0⟩:=hX_neighbor_N v0 hv0X
   have hN_nonempty:N.Nonempty:=⟨u0,hu0N⟩
   have hadj_NN:∀ {u u':Fin n},u∈N → u'∈N → ¬ G.Adj u u':=by
    intro u u' hu hu' hadj
    have h1:=(hmemN u).mp hu
    have h2:=(hmemN u').mp hu'
    exact hadj_layer_ne hadj (by omega)
   have hadj_XX:∀ {v v':Fin n},v∈X → v'∈X → ¬ G.Adj v v':=by
    intro v v' hv hv' hadj
    have h1:=(hmemX v).mp hv
    have h2:=(hmemX v').mp hv'
    exact hadj_layer_ne hadj (by omega)
   have hdist_NN:∀ {u u':Fin n},u∈N → u'∈N → u≠u' →
     G.dist u u'=2:=by
    intro u u' hu hu' hne
    have hle:G.dist u u'≤2:=by
     calc G.dist u u'≤G.dist u c+G.dist c u':=
        dtl hG _ _ _
      _=2:=by
        have h1:G.dist c u=1:=(hmemN u).mp hu
        have h2:G.dist c u'=1:=(hmemN u').mp hu'
        rw [(SimpleGraph.dist_comm (u:=u) (v:=c)),h1,h2]
    have hge:2≤G.dist u u':=by
     rcases Nat.lt_or_ge (G.dist u u') 2 with hlt | hge
     ·interval_cases hd:G.dist u u'
      ·exact absurd (hG.connected.dist_eq_zero_iff.mp hd) hne
      ·exact absurd (dist_eq_one_iff_adj.mp hd)
        (hadj_NN hu hu')
     ·exact hge
    omega
   have hdeg_N_leaf:∀ {w:Fin n},w∈N →
     (∀ v∈X,¬ G.Adj v w) → G.degree w=1∧G.Adj w c:=by
    intro w hwN hwX
    have hadj_wc:G.Adj w c:=by
     have h1:G.dist c w=1:=(hmemN w).mp hwN
     exact (dist_eq_one_iff_adj.mp h1).symm
    refine ⟨?_,hadj_wc⟩
    apply d1s hadj_wc
    intro v hadj
    rcases hclass v with rfl | hvN | hvX
    ·rfl
    ·exact absurd hadj (hadj_NN hwN hvN)
    ·exact absurd hadj.symm (hwX v hvX)
   by_cases hm1:N.card=1
   ·left
    obtain ⟨u,huN⟩:=card_eq_one.mp hm1
    have hu_mem:u∈N:=by rw [huN]; exact mem_singleton_self u
    have huniv:universal G u:=by
     intro v hv
     rcases hclass v with hvc | hvN | hvX
     ·rw [hvc]
      have h1:G.dist c u=1:=(hmemN u).mp hu_mem
      exact (dist_eq_one_iff_adj.mp h1).symm
     ·exfalso
      apply hv
      rw [huN] at hvN
      exact mem_singleton.mp hvN
     ·obtain ⟨u',hu'N,hadj⟩:=hX_neighbor_N v hvX
      have hu':u'=u:=by
       rw [huN] at hu'N
       exact mem_singleton.mp hu'N
      rw [hu'] at hadj
      exact hadj.symm
    have hleaf:∀ v:Fin n,v≠u → G.degree v=1:=by
     intro v hv
     rcases hclass v with hvc | hvN | hvX
     ·rw [hvc,hdeg_c,hm1]
     ·exfalso
      apply hv
      rw [huN] at hvN
      exact mem_singleton.mp hvN
     ·exact hX_deg_one v hvX
    exact ⟨⟨u,huniv,hleaf⟩,xs (by omega) hG ⟨u,huniv,hleaf⟩⟩
   ·have hm2:2≤N.card:=by
     have hpos:0<N.card:=card_pos.mpr hN_nonempty
     omega
    by_cases hconc:∃ u0∈N,∀ v∈X,G.Adj u0 v
    ·right; left
     obtain ⟨u0,hu0N,hu0conc⟩:=hconc
     obtain ⟨u1,hu1N,hu1ne⟩:∃ u1∈N,u1≠u0:=by
      by_contra hcon
      push_neg at hcon
      have hsub:N ⊆ {u0}:=by
       intro x hx
       simp [hcon x hx]
      have hc:=card_le_card hsub
      simp at hc
      omega
     have hadj_v0u0:G.Adj v0 u0:=(hu0conc v0 hv0X).symm
     have hd_v0u1:G.dist v0 u1=3:=by
      have hu1v0:u1≠v0:=by
       intro h
       rw [h] at hu1N
       exact (Finset.disjoint_left.mp hdisjNX hu1N) hv0X
      rw [dl hG (hX_deg_one v0 hv0X) hadj_v0u0 hu1v0,
       hdist_NN hu0N hu1N (Ne.symm hu1ne)]
     have hd01:G.dist v0 u0=1:=d1 hadj_v0u0
     have hd10:G.dist u0 v0=1:=d1 hadj_v0u0.symm
     have hd12:G.dist u0 c=1:=by
      rw [SimpleGraph.dist_comm]; exact (hmemN u0).mp hu0N
     have hd21:G.dist c u0=1:=(hmemN u0).mp hu0N
     have hd23:G.dist c u1=1:=(hmemN u1).mp hu1N
     have hd32:G.dist u1 c=1:=by
      rw [SimpleGraph.dist_comm]; exact (hmemN u1).mp hu1N
     have hd02:G.dist v0 c=2:=by
      rw [SimpleGraph.dist_comm]; exact (hmemX v0).mp hv0X
     have hd20:G.dist c v0=2:=(hmemX v0).mp hv0X
     have hd13:G.dist u0 u1=2:=hdist_NN hu0N hu1N (Ne.symm hu1ne)
     have hd31:G.dist u1 u0=2:=hdist_NN hu1N hu0N hu1ne
     have hd30:G.dist u1 v0=3:=by
      rw [SimpleGraph.dist_comm]; exact hd_v0u1
     have hmid:midTree G 3:=by
      refine ⟨![v0,u0,c,u1],?_,?_⟩
      ·intro i j
       fin_cases i<;>fin_cases j<;>
        simp [hd01,hd10,hd12,hd21,hd23,hd32,hd02,hd20,
         hd13,hd31,hd_v0u1,hd30]<;>rfl
      ·intro w hw
       have hwv0:w≠v0:=by
        intro h; apply hw; exact ⟨0,by simp [h]⟩
       have hwu0:w≠u0:=by
        intro h; apply hw; exact ⟨1,by simp [h]⟩
       have hwc:w≠c:=by
        intro h; apply hw; exact ⟨2,by simp [h]⟩
       have hwu1:w≠u1:=by
        intro h; apply hw; exact ⟨3,by simp [h]⟩
       rcases hclass w with rfl | hwN | hwX
       ·exact absurd rfl hwc
       ·have hwX':∀ v∈X,¬ G.Adj v w:=by
         intro v hv hadj
         have heq:u0=w:=
          ne1 (hX_deg_one v hv)
           (hu0conc v hv).symm hadj
         exact hwu0 heq.symm
        obtain ⟨hdegw,hadjwc⟩:=hdeg_N_leaf hwN hwX'
        exact ⟨hdegw,2,Or.inr rfl,by simpa using hadjwc⟩
       ·exact ⟨hX_deg_one w hwX,1,Or.inl rfl,
         by simpa using (hu0conc w hwX).symm⟩
     exact ⟨hmid,xm3 hn hG hmid⟩
    ·-- not concentrated
     have hnotconc:∀ u∈N,∃ v∈X,¬ G.Adj u v:=by
      intro u hu
      by_contra hcon
      push_neg at hcon
      exact hconc ⟨u,hu,hcon⟩
     have hx2:2≤X.card:=by
      by_contra hlt
      have hxpos:0<X.card:=card_pos.mpr ⟨v0,hv0X⟩
      have hx1:X.card=1:=by omega
      obtain ⟨v,hvX⟩:=card_eq_one.mp hx1
      obtain ⟨u,huN,hadj⟩:=hX_neighbor_N v (by rw [hvX]; exact mem_singleton_self v)
      apply hconc
      refine ⟨u,huN,?_⟩
      intro w hw
      rw [hvX] at hw
      have:w=v:=mem_singleton.mp hw
      rw [this]
      exact hadj.symm
     have hdist_NX:∀ {u v:Fin n},u∈N → v∈X → ¬ G.Adj u v →
       G.dist u v=3:=by
      intro u v hu hv hnonadj
      have hle:G.dist u v≤3:=by
       calc G.dist u v≤G.dist u c+G.dist c v:=
          dtl hG _ _ _
        _=3:=by
          have h1:G.dist c u=1:=(hmemN u).mp hu
          have h2:G.dist c v=2:=(hmemX v).mp hv
          rw [(SimpleGraph.dist_comm (u:=u) (v:=c)),h1,h2]
      have hge:3≤G.dist u v:=by
       rcases Nat.lt_or_ge (G.dist u v) 3 with hlt | hge
       ·interval_cases hd:G.dist u v
        ·have huv:u=v:=hG.connected.dist_eq_zero_iff.mp hd
         rw [huv] at hu
         exact ((Finset.disjoint_left.mp hdisjNX hu) hv).elim
        ·exact (hnonadj (dist_eq_one_iff_adj.mp hd)).elim
        ·obtain ⟨a,hua,hav⟩:=ea2 hG hd
         obtain ⟨pv,hpvN,hpv⟩:=hX_neighbor_N v hv
         have ha:a=pv:=
          ne1 (hX_deg_one v hv) hav.symm hpv
         rw [ha] at hua
         exact (hadj_NN hu hpvN hua).elim
       ·exact hge
      omega
     have hecc_N:∀ u∈N,ecc G u=3:=by
      intro u hu
      obtain ⟨v,hvX,hnonadj⟩:=hnotconc u hu
      apply eeo (v:=v)
      ·intro w
       rcases hclass w with hwc | hwN | hwX
       ·rw [hwc]
        have h1:G.dist c u=1:=(hmemN u).mp hu
        rw [(SimpleGraph.dist_comm (u:=u) (v:=c)),h1]
        omega
       ·by_cases hwu:w=u
        ·rw [hwu]; simp
        ·rw [hdist_NN hu hwN (Ne.symm hwu)]
         omega
       ·by_cases hadj:G.Adj u w
        ·rw [d1 hadj]; omega
        ·rw [hdist_NX hu hwX hadj]
      ·exact hdist_NX hu hvX hnonadj
     have hecc_X:∀ v∈X,ecc G v=4:=by
      intro v hv
      obtain ⟨pv,hpvN,hpv⟩:=hX_neighbor_N v hv
      obtain ⟨v',hv'X,hnonadj⟩:=hnotconc pv hpvN
      have hd_vv':G.dist v v'=4:=by
       have hle:G.dist v v'≤4:=by
        calc G.dist v v'≤G.dist v c+G.dist c v':=
           dtl hG _ _ _
         _=4:=by
           have h1:G.dist c v=2:=(hmemX v).mp hv
           have h2:G.dist c v'=2:=(hmemX v').mp hv'X
           rw [(SimpleGraph.dist_comm (u:=v) (v:=c)),h1,h2]
       have hge:4≤G.dist v v':=by
        rcases Nat.lt_or_ge (G.dist v v') 4 with hlt | hge
        ·interval_cases hd:G.dist v v'
         ·have hvv:v=v':=hG.connected.dist_eq_zero_iff.mp hd
          rw [hvv] at hpv
          exact (hnonadj hpv.symm).elim
         ·exact (hadj_XX hv hv'X
           (dist_eq_one_iff_adj.mp hd)).elim
         ·obtain ⟨a,hva,hav'⟩:=ea2 hG hd
          have ha:a=pv:=
           ne1 (hX_deg_one v hv) hva hpv
          rw [ha] at hav'
          exact (hnonadj hav').elim
         ·obtain ⟨a,b,hva,hab,hbv'⟩:=
           ea3 hG hd
          have ha:a=pv:=
           ne1 (hX_deg_one v hv) hva hpv
          obtain ⟨pv',hpv'N,hpv'⟩:=hX_neighbor_N v' hv'X
          have hb:b=pv':=
           ne1 (hX_deg_one v' hv'X)
            hbv'.symm hpv'
          rw [ha,hb] at hab
          exact (hadj_NN hpvN hpv'N hab).elim
        ·exact hge
       omega
      apply eeo (v:=v')
      ·intro w
       rcases hclass w with hwc | hwN | hwX
       ·rw [hwc]
        have h1:G.dist c v=2:=(hmemX v).mp hv
        rw [(SimpleGraph.dist_comm (u:=v) (v:=c)),h1]
        omega
       ·by_cases hadj:G.Adj w v
        ·rw [(SimpleGraph.dist_comm (u:=v) (v:=w)),d1 hadj]
         omega
        ·rw [(SimpleGraph.dist_comm (u:=v) (v:=w)),hdist_NX hwN hv hadj]
         omega
       ·calc G.dist v w≤G.dist v c+G.dist c w:=
           dtl hG _ _ _
         _=4:=by
           have h1:G.dist c v=2:=(hmemX v).mp hv
           have h2:G.dist c w=2:=(hmemX w).mp hwX
           rw [(SimpleGraph.dist_comm (u:=v) (v:=c)),h1,h2]
      ·exact hd_vv'
     have hxi_formula:xi G=5*n - 5+2*X.card:=by
      have hsplit:xi G=G.degree c*ecc G c+
        (∑ u∈N,G.degree u*ecc G u)+
        ∑ v∈X,G.degree v*ecc G v:=by
       unfold xi
       have h1:(∑ x:Fin n,G.degree x*ecc G x)=
         G.degree c*ecc G c+
          ∑ v∈univ.erase c,G.degree v*ecc G v:=by
        rw [← sum_erase_add _ _ (mem_univ c)]
        omega
       rw [h1,← hunion,sum_union hdisjNX]
       omega
      have hNsum:∑ u∈N,G.degree u*ecc G u=
        3*(N.card+X.card):=by
       rw [sum_congr rfl (g:=fun u=>3*G.degree u)
        (fun u hu=>by rw [hecc_N u hu]; ring)]
       rw [← mul_sum,hN_deg_sum]
      have hXsum:∑ v∈X,G.degree v*ecc G v=4*X.card:=by
       rw [sum_congr rfl (g:=fun _v:Fin n=>4)
        (fun v hv=>by rw [hX_deg_one v hv,hecc_X v hv])]
       rw [sum_const,smul_eq_mul,mul_comm]
      rw [hsplit,hdeg_c,hecc2,hNsum,hXsum]
      omega
     by_cases hxeq:X.card=2
     ·right; right; left
      obtain ⟨v1,v2,hv12,hXeq⟩:=card_eq_two.mp hxeq
      have hv1X:v1∈X:=by rw [hXeq]; simp
      have hv2X:v2∈X:=by rw [hXeq]; simp
      obtain ⟨u1,hu1N,hu1adj⟩:=hX_neighbor_N v1 hv1X
      obtain ⟨u2,hu2N,hu2adj⟩:=hX_neighbor_N v2 hv2X
      have hu12:u1≠u2:=by
       intro h
       apply hconc
       refine ⟨u1,hu1N,?_⟩
       intro w hw
       rw [hXeq] at hw
       simp only [mem_insert,mem_singleton] at hw
       rcases hw with rfl | rfl
       ·exact hu1adj.symm
       ·rw [h]
        exact hu2adj.symm
      have hnonadj_u1v2:¬ G.Adj u1 v2:=by
       intro hadj
       have heq:u2=u1:=
        ne1 (hX_deg_one v2 hv2X) hu2adj hadj.symm
       exact hu12 heq.symm
      have hd_u1v2:G.dist u1 v2=3:=hdist_NX hu1N hv2X hnonadj_u1v2
      have hd_v1u2:G.dist v1 u2=3:=by
       have hu2v1:u2≠v1:=by
        intro h
        rw [h] at hu2N
        exact (Finset.disjoint_left.mp hdisjNX hu2N) hv1X
       rw [dl hG (hX_deg_one v1 hv1X) hu1adj hu2v1,
        hdist_NN hu1N hu2N hu12]
      have hd_v1v2:G.dist v1 v2=4:=by
       have hv2v1:v2≠v1:=Ne.symm hv12
       rw [dl hG (hX_deg_one v1 hv1X) hu1adj hv2v1,hd_u1v2]
      have hd01:G.dist v1 u1=1:=d1 hu1adj
      have hd10:G.dist u1 v1=1:=d1 hu1adj.symm
      have hd12:G.dist u1 c=1:=by
       rw [SimpleGraph.dist_comm]; exact (hmemN u1).mp hu1N
      have hd21:G.dist c u1=1:=(hmemN u1).mp hu1N
      have hd23:G.dist c u2=1:=(hmemN u2).mp hu2N
      have hd32:G.dist u2 c=1:=by
       rw [SimpleGraph.dist_comm]; exact (hmemN u2).mp hu2N
      have hd34:G.dist u2 v2=1:=d1 hu2adj.symm
      have hd43:G.dist v2 u2=1:=d1 hu2adj
      have hd02:G.dist v1 c=2:=by
       rw [SimpleGraph.dist_comm]; exact (hmemX v1).mp hv1X
      have hd20:G.dist c v1=2:=(hmemX v1).mp hv1X
      have hd13:G.dist u1 u2=2:=hdist_NN hu1N hu2N hu12
      have hd31:G.dist u2 u1=2:=hdist_NN hu2N hu1N (Ne.symm hu12)
      have hd24:G.dist c v2=2:=(hmemX v2).mp hv2X
      have hd42:G.dist v2 c=2:=by
       rw [SimpleGraph.dist_comm]; exact (hmemX v2).mp hv2X
      have hd30:G.dist u2 v1=3:=by
       rw [SimpleGraph.dist_comm]; exact hd_v1u2
      have hd41:G.dist v2 u1=3:=by
       rw [SimpleGraph.dist_comm]; exact hd_u1v2
      have hd40:G.dist v2 v1=4:=by
       rw [SimpleGraph.dist_comm]; exact hd_v1v2
      have hmid:midTree G 4:=by
       refine ⟨![v1,u1,c,u2,v2],?_,?_⟩
       ·intro i j
        fin_cases i<;>fin_cases j<;>
         simp [hd01,hd10,hd12,hd21,hd23,hd32,hd34,hd43,
          hd02,hd20,hd13,hd31,hd24,hd42,hd_v1u2,hd30,
          hd_u1v2,hd41,hd_v1v2,hd40]<;>rfl
       ·intro w hw
        have hwv1:w≠v1:=by
         intro h; apply hw; exact ⟨0,by simp [h]⟩
        have hwu1:w≠u1:=by
         intro h; apply hw; exact ⟨1,by simp [h]⟩
        have hwc:w≠c:=by
         intro h; apply hw; exact ⟨2,by simp [h]⟩
        have hwu2:w≠u2:=by
         intro h; apply hw; exact ⟨3,by simp [h]⟩
        have hwv2:w≠v2:=by
         intro h; apply hw; exact ⟨4,by simp [h]⟩
        rcases hclass w with rfl | hwN | hwX
        ·exact absurd rfl hwc
        ·have hwX':∀ v∈X,¬ G.Adj v w:=by
          intro v hv hadj
          rw [hXeq] at hv
          simp only [mem_insert,mem_singleton] at hv
          rcases hv with hv1 | hv2
          ·rw [hv1] at hadj
           have heq:u1=w:=
            ne1 (hX_deg_one v1 hv1X)
             hu1adj hadj
           exact hwu1 heq.symm
          ·rw [hv2] at hadj
           have heq:u2=w:=
            ne1 (hX_deg_one v2 hv2X)
             hu2adj hadj
           exact hwu2 heq.symm
         obtain ⟨hdegw,hadjwc⟩:=hdeg_N_leaf hwN hwX'
         exact ⟨hdegw,2,Or.inl rfl,by simpa using hadjwc⟩
        ·exfalso
         rw [hXeq] at hwX
         simp only [mem_insert,mem_singleton] at hwX
         rcases hwX with hw1 | hw2
         ·exact hwv1 hw1
         ·exact hwv2 hw2
      exact ⟨hmid,xm4 hn hG hmid⟩
     ·right; right; right
      omega
lemma pld {n:ℕ} {G:Graph n} (hG:G.IsTree)
  (f:Fin n → ℤ) (hf:∀ a b,G.Adj a b → |f a - f b|≤1) (a b:Fin n) :
  |f a - f b|≤(G.dist a b:ℤ):=by
 have key:∀ {x y:Fin n} (p:G.Walk x y),|f x - f y|≤(p.length:ℤ):=by
  intro x y p
  induction p with
  | nil=>simp
  | cons h p ih=>
   have h1:=hf _ _ h
   simp only [Walk.length_cons,Nat.cast_add,Nat.cast_one]
   calc |f _ - f _|≤|f _ - f _|+|f _ - f _|:=abs_sub_le _ _ _
    _≤1+(p.length:ℤ):=add_le_add h1 ih
    _=(p.length:ℤ)+1:=by ring
 obtain ⟨p,hp⟩:=hG.connected.exists_walk_length_eq_dist a b
 rw [← hp]
 exact key p
def pg {n:ℕ} (r:Fin n) (p:Fin n → Fin n)
  (hp:∀ x:Fin n,x≠r → p x≠x):Graph n where
 Adj x y:=(x≠r∧p x=y)∨(y≠r∧p y=x)
 symm:=⟨fun x y h=>h.symm⟩
 loopless:=⟨fun x h=>by
  rcases h with ⟨hx,hpx⟩ | ⟨hx,hpx⟩<;>exact hp x hx hpx⟩
lemma pga {n:ℕ} {r:Fin n} {p:Fin n → Fin n}
  {hp:∀ x:Fin n,x≠r → p x≠x} {x y:Fin n} :
  (pg r p hp).Adj x y↔(x≠r∧p x=y)∨(y≠r∧p y=x):=
 Iff.rfl
lemma pgt {n:ℕ} (hn:0<n) {r:Fin n} {p:Fin n → Fin n}
  {hp:∀ x:Fin n,x≠r → p x≠x} (rank:Fin n → ℕ)
  (hrank:∀ x:Fin n,x≠r → rank (p x)<rank x) :
  (pg r p hp).IsTree:=by
 have hconn:(pg r p hp).Connected:=by
  have hreach:∀ k:ℕ,∀ x:Fin n,rank x=k →
    (pg r p hp).Reachable x r:=by
   intro k
   induction k using Nat.strong_induction_on with
   | _ k ih=>
    intro x hx
    by_cases hxr:x=r
    ·rw [hxr]
    ·have hadj:(pg r p hp).Adj x (p x):=
      Or.inl ⟨hxr,rfl⟩
     exact hadj.reachable.trans
      (ih (rank (p x)) (by rw [← hx]; exact hrank x hxr) (p x) rfl)
  haveI:Nonempty (Fin n):=⟨r⟩
  exact ⟨fun x y=>(hreach (rank x) x rfl).trans
   (hreach (rank y) y rfl).symm⟩
 rw [isTree_iff_connected_and_card]
 refine ⟨hconn,?_⟩
 have hedge:(pg r p hp).edgeFinset=
   (univ.erase r).image (fun v=>s(v,p v)):=by
  ext e
  obtain ⟨⟨x,y⟩,rfl⟩:=Quot.exists_rep e
  simp only [mem_edgeFinset,mem_edgeSet,
   pga,mem_image,mem_erase,mem_univ,and_true]
  constructor
  ·rintro (⟨hx,rfl⟩ | ⟨hy,rfl⟩)
   ·exact ⟨x,hx,rfl⟩
   ·exact ⟨y,hy,Sym2.eq_swap⟩
  ·rintro ⟨v,hv,heq⟩
   rw [Sym2.eq_iff] at heq
   rcases heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   ·exact Or.inl ⟨hv,rfl⟩
   ·exact Or.inr ⟨hv,rfl⟩
 have hinj:Set.InjOn (fun v:Fin n=>s(v,p v)) ↑(univ.erase r):=by
  intro a ha b hb hab
  simp only [mem_coe,mem_erase,mem_univ,and_true] at ha hb
  rw [Sym2.eq_iff] at hab
  rcases hab with ⟨h1,-⟩ | ⟨h1,h2⟩
  ·exact h1
  ·exfalso
   have h1rank:rank (p a)<rank a:=hrank a ha
   have h2rank:rank (p b)<rank b:=hrank b hb
   rw [← h1] at h2rank
   rw [h2] at h1rank
   omega
 have hcard:(pg r p hp).edgeFinset.card=n - 1:=by
  rw [hedge,card_image_of_injOn hinj,card_erase_of_mem (mem_univ r),
   card_univ,Fintype.card_fin]
 have hcard_set:Nat.card ↑(pg r p hp).edgeSet=n - 1:=by
  rw [Nat.card_coe_set_eq,← coe_edgeFinset,
   Set.ncard_coe_finset]
  exact hcard
 rw [hcard_set]
 simp [Nat.card_eq_fintype_card]
 omega
lemma as {n:ℕ} (hn:6≤n):attained (n:=n) (3*(n - 1)):=by
 let r:Fin n:=⟨0,by omega⟩
 let p:Fin n → Fin n:=fun _=>r
 have hp:∀ x:Fin n,x≠r → p x≠x:=by
  intro x hx hpx
  exact hx hpx.symm
 refine ⟨pg r p hp,?_,?_⟩
 ·apply pgt (by omega) (fun x=>if x=r then 0 else 1)
  intro x hx
  simp [p,hx]
 ·apply xs (by omega)
  ·apply pgt (by omega) (fun x=>if x=r then 0 else 1)
   intro x hx
   simp [p,hx]
  ·refine ⟨r,?_,?_⟩
   ·intro v hv
    exact Or.inr ⟨hv,rfl⟩
   ·intro v hv
    apply d1s (a:=r)
    ·exact Or.inl ⟨hv,rfl⟩
    ·intro w hadj
     rcases hadj with ⟨-,h1⟩ | ⟨-,h1⟩
     ·exact h1.symm
     ·exfalso
      exact hv h1.symm
lemma am3 {n:ℕ} (hn:6≤n):attained (n:=n) (5*n - 6):=by
 let r:Fin n:=⟨0,by omega⟩
 let p:Fin n → Fin n:=fun x=>
  if x.val=2 then ⟨1,by omega⟩ else r
 have hp:∀ x:Fin n,x≠r → p x≠x:=by
  intro x hx hpx
  have hval:(p x).val=x.val:=congrArg Fin.val hpx
  by_cases h2:x.val=2
  ·simp [p,h2] at hval
  ·simp [p,h2,r] at hval
   exact hx (Fin.ext hval.symm)
 have htree:(pg r p hp).IsTree:=by
  apply pgt (by omega)
   (fun x=>if x.val=2 then 2 else if x.val=0 then 0 else 1)
  intro x hx
  have hx0:x.val≠0:=by
   intro h
   exact hx (Fin.ext h)
  by_cases h2:x.val=2
  ·have hpval:(p x).val=1:=by simp [p,h2]
   simp [h2,hpval]
  ·have hpval:(p x).val=0:=by simp [p,h2,r]
   simp [h2,hx0,hpval]
 refine ⟨pg r p hp,htree,?_⟩
 apply xm3 hn htree
 let v0:Fin n:=⟨2,by omega⟩
 let v1:Fin n:=⟨1,by omega⟩
 let v2:Fin n:=r
 let v3:Fin n:=⟨3,by omega⟩
 have hadj01:(pg r p hp).Adj v0 v1:=Or.inl ⟨by simp [v0,r],by simp [p,v0,v1]⟩
 have hadj12:(pg r p hp).Adj v1 v2:=Or.inl ⟨by simp [v1,r],by simp [p,v1,v2,r]⟩
 have hadj23:(pg r p hp).Adj v2 v3:=Or.inr ⟨by simp [v3,r],by simp [p,v3,v2,r]⟩
 have hf:∀ a b,(pg r p hp).Adj a b →
   |(if a.val=2 then (-2:ℤ) else if a.val=1 then -1
    else if a.val=0 then 0 else 1) -
   (if b.val=2 then (-2:ℤ) else if b.val=1 then -1
    else if b.val=0 then 0 else 1)|≤1:=by
  intro a b hadj
  have hparent:∀ x:Fin n,x≠r →
    |(if x.val=2 then (-2:ℤ) else if x.val=1 then -1
     else if x.val=0 then 0 else 1) -
    (if (p x).val=2 then (-2:ℤ) else if (p x).val=1 then -1
     else if (p x).val=0 then 0 else 1)|≤1:=by
   intro x hx
   by_cases h2:x.val=2
   ·have hpval:(p x).val=1:=by simp [p,h2]
    simp [h2,hpval]
   ·have hpval:(p x).val=0:=by simp [p,h2,r]
    by_cases h1:x.val=1
    ·simp [h2,h1,hpval]
    ·have hx0:x.val≠0:=by
      intro h
      exact hx (Fin.ext h)
     simp [h2,h1,hx0,hpval]
  rcases hadj with ⟨ha,rfl⟩ | ⟨hb,rfl⟩
  ·exact hparent a ha
  ·have h:=hparent b hb
   rwa [abs_sub_comm] at h
 have hd02:(pg r p hp).dist v0 v2=2:=by
  apply le_antisymm
  ·calc (pg r p hp).dist v0 v2≤
      (pg r p hp).dist v0 v1+
       (pg r p hp).dist v1 v2:=
      dtl htree _ _ _
    _=2:=by
      rw [d1 hadj01,d1 hadj12]
  ·have h:=pld htree _ hf v0 v2
   simp [v0,v2,r] at h
   omega
 have hd13:(pg r p hp).dist v1 v3=2:=by
  apply le_antisymm
  ·calc (pg r p hp).dist v1 v3≤
      (pg r p hp).dist v1 v2+
       (pg r p hp).dist v2 v3:=
      dtl htree _ _ _
    _=2:=by
      rw [d1 hadj12,d1 hadj23]
  ·have h:=pld htree _ hf v1 v3
   simp [v1,v3] at h
   omega
 have hd03:(pg r p hp).dist v0 v3=3:=by
  apply le_antisymm
  ·calc (pg r p hp).dist v0 v3≤
      (pg r p hp).dist v0 v2+
       (pg r p hp).dist v2 v3:=
      dtl htree _ _ _
    _=3:=by rw [hd02,d1 hadj23]
  ·have h:=pld htree _ hf v0 v3
   simp [v0,v3] at h
   omega
 have hd01:(pg r p hp).dist v0 v1=1:=d1 hadj01
 have hd10:(pg r p hp).dist v1 v0=1:=d1 hadj01.symm
 have hd12:(pg r p hp).dist v1 v2=1:=d1 hadj12
 have hd21:(pg r p hp).dist v2 v1=1:=d1 hadj12.symm
 have hd23:(pg r p hp).dist v2 v3=1:=d1 hadj23
 have hd32:(pg r p hp).dist v3 v2=1:=d1 hadj23.symm
 have hd20:(pg r p hp).dist v2 v0=2:=by
  rw [SimpleGraph.dist_comm]; exact hd02
 have hd31:(pg r p hp).dist v3 v1=2:=by
  rw [SimpleGraph.dist_comm]; exact hd13
 have hd30:(pg r p hp).dist v3 v0=3:=by
  rw [SimpleGraph.dist_comm]; exact hd03
 refine ⟨![v0,v1,v2,v3],?_,?_⟩
 ·intro i j
  fin_cases i<;>fin_cases j<;>
   simp [hd01,hd10,hd12,hd21,hd23,hd32,hd02,hd20,hd13,hd31,
    hd03,hd30]<;>rfl
 ·intro w hw
  have hwval:4≤w.val:=by
   by_contra hlt
   interval_cases hwv:w.val
   ·exact hw ⟨2,by
     have hww:w=v2:=Fin.ext (by simp [v2,r,hwv])
     simp [hww]⟩
   ·exact hw ⟨1,by
     have hww:w=v1:=Fin.ext (by simp [v1,hwv])
     simp [hww]⟩
   ·exact hw ⟨0,by
     have hww:w=v0:=Fin.ext (by simp [v0,hwv])
     simp [hww]⟩
   ·exact hw ⟨3,by
     have hww:w=v3:=Fin.ext (by simp [v3,hwv])
     simp [hww]⟩
  have hwr:w≠r:=by
   intro h
   rw [h] at hwval
   simp [r] at hwval
  have hadjwr:(pg r p hp).Adj w r:=by
   apply Or.inl
   refine ⟨hwr,?_⟩
   simp [p,r]
   omega
  refine ⟨?_,2,Or.inr rfl,by simpa [v2] using hadjwr⟩
  apply d1s hadjwr
  intro x hadj
  rcases hadj with ⟨-,h1⟩ | ⟨-,h1⟩
  ·have:p w=r:=by simp [p,r]; omega
   rw [this] at h1
   exact h1.symm
  ·exfalso
   have hval:(p x).val=w.val:=congrArg Fin.val h1
   by_cases h2:x.val=2
   ·simp [p,h2] at hval
    omega
   ·simp [p,h2,r] at hval
    omega
lemma am4 {n:ℕ} (hn:6≤n):attained (n:=n) (5*n - 1):=by
 let r:Fin n:=⟨2,by omega⟩
 let p:Fin n → Fin n:=fun x=>
  if x.val=0 then ⟨1,by omega⟩
  else if x.val=4 then ⟨3,by omega⟩ else r
 have hp:∀ x:Fin n,x≠r → p x≠x:=by
  intro x hx hpx
  have hval:(p x).val=x.val:=congrArg Fin.val hpx
  by_cases h0:x.val=0
  ·simp [p,h0] at hval
  ·by_cases h4:x.val=4
   ·simp [p,h0,h4] at hval
   ·simp [p,h0,h4,r] at hval
    exact hx (Fin.ext hval.symm)
 have htree:(pg r p hp).IsTree:=by
  apply pgt (by omega)
   (fun x=>if x.val=2 then 0 else if x.val=0∨x.val=4 then 2 else 1)
  intro x hx
  have hx2:x.val≠2:=by
   intro h
   exact hx (Fin.ext h)
  by_cases h0:x.val=0
  ·have hpval:(p x).val=1:=by simp [p,h0]
   simp [h0,hx2,hpval]
  ·by_cases h4:x.val=4
   ·have hpval:(p x).val=3:=by simp [p,h0,h4]
    simp [h0,h4,hx2,hpval]
   ·have hpval:(p x).val=2:=by simp [p,h0,h4,r]
    simp [h0,h4,hx2,hpval]
 refine ⟨pg r p hp,htree,?_⟩
 apply xm4 hn htree
 let v0:Fin n:=⟨0,by omega⟩
 let v1:Fin n:=⟨1,by omega⟩
 let v2:Fin n:=r
 let v3:Fin n:=⟨3,by omega⟩
 let v4:Fin n:=⟨4,by omega⟩
 have hadj01:(pg r p hp).Adj v0 v1:=
  Or.inl ⟨by simp [v0,r],by simp [p,v0,v1]⟩
 have hadj12:(pg r p hp).Adj v1 v2:=
  Or.inl ⟨by simp [v1,r],by simp [p,v1,v2,r]⟩
 have hadj23:(pg r p hp).Adj v2 v3:=
  Or.inr ⟨by simp [v3,r],by simp [p,v3,v2,r]⟩
 have hadj34:(pg r p hp).Adj v3 v4:=
  Or.inr ⟨by simp [v4,r],by simp [p,v4,v3]⟩
 have hf:∀ a b,(pg r p hp).Adj a b →
   |(if a.val=0 then (-2:ℤ) else if a.val=1 then -1
    else if a.val=2 then 0 else if a.val=3 then 1
    else if a.val=4 then 2 else 1) -
   (if b.val=0 then (-2:ℤ) else if b.val=1 then -1
    else if b.val=2 then 0 else if b.val=3 then 1
    else if b.val=4 then 2 else 1)|≤1:=by
  intro a b hadj
  have hparent:∀ x:Fin n,x≠r →
    |(if x.val=0 then (-2:ℤ) else if x.val=1 then -1
     else if x.val=2 then 0 else if x.val=3 then 1
     else if x.val=4 then 2 else 1) -
    (if (p x).val=0 then (-2:ℤ) else if (p x).val=1 then -1
     else if (p x).val=2 then 0 else if (p x).val=3 then 1
     else if (p x).val=4 then 2 else 1)|≤1:=by
   intro x hx
   have hx2:x.val≠2:=by
    intro h
    exact hx (Fin.ext h)
   by_cases h0:x.val=0
   ·have hpval:(p x).val=1:=by simp [p,h0]
    simp [h0,hpval]
   ·by_cases h4:x.val=4
    ·have hpval:(p x).val=3:=by simp [p,h0,h4]
     simp [h0,h4,hpval]
    ·have hpval:(p x).val=2:=by simp [p,h0,h4,r]
     by_cases h1:x.val=1
     ·simp [h0,h4,h1,hpval]
     ·by_cases h3:x.val=3
      ·simp [h0,h4,h1,h3,hpval]
      ·simp [h0,h4,h1,h3,hx2,hpval]
  rcases hadj with ⟨ha,rfl⟩ | ⟨hb,rfl⟩
  ·exact hparent a ha
  ·have h:=hparent b hb
   rwa [abs_sub_comm] at h
 have hd02:(pg r p hp).dist v0 v2=2:=by
  apply le_antisymm
  ·calc (pg r p hp).dist v0 v2≤
      (pg r p hp).dist v0 v1+
       (pg r p hp).dist v1 v2:=
      dtl htree _ _ _
    _=2:=by
      rw [d1 hadj01,d1 hadj12]
  ·have h:=pld htree _ hf v0 v2
   simp [v0,v2,r] at h
   omega
 have hd13:(pg r p hp).dist v1 v3=2:=by
  apply le_antisymm
  ·calc (pg r p hp).dist v1 v3≤
      (pg r p hp).dist v1 v2+
       (pg r p hp).dist v2 v3:=
      dtl htree _ _ _
    _=2:=by
      rw [d1 hadj12,d1 hadj23]
  ·have h:=pld htree _ hf v1 v3
   simp [v1,v3] at h
   omega
 have hd24:(pg r p hp).dist v2 v4=2:=by
  apply le_antisymm
  ·calc (pg r p hp).dist v2 v4≤
      (pg r p hp).dist v2 v3+
       (pg r p hp).dist v3 v4:=
      dtl htree _ _ _
    _=2:=by
      rw [d1 hadj23,d1 hadj34]
  ·have h:=pld htree _ hf v2 v4
   simp [v2,r,v4] at h
   omega
 have hd03:(pg r p hp).dist v0 v3=3:=by
  apply le_antisymm
  ·calc (pg r p hp).dist v0 v3≤
      (pg r p hp).dist v0 v2+
       (pg r p hp).dist v2 v3:=
      dtl htree _ _ _
    _=3:=by rw [hd02,d1 hadj23]
  ·have h:=pld htree _ hf v0 v3
   simp [v0,v3] at h
   omega
 have hd14:(pg r p hp).dist v1 v4=3:=by
  apply le_antisymm
  ·calc (pg r p hp).dist v1 v4≤
      (pg r p hp).dist v1 v2+
       (pg r p hp).dist v2 v4:=
      dtl htree _ _ _
    _=3:=by rw [d1 hadj12,hd24]
  ·have h:=pld htree _ hf v1 v4
   simp [v1,v4] at h
   omega
 have hd04:(pg r p hp).dist v0 v4=4:=by
  apply le_antisymm
  ·calc (pg r p hp).dist v0 v4≤
      (pg r p hp).dist v0 v2+
       (pg r p hp).dist v2 v4:=
      dtl htree _ _ _
    _=4:=by rw [hd02,hd24]
  ·have h:=pld htree _ hf v0 v4
   simp [v0,v4] at h
   omega
 have hd01:(pg r p hp).dist v0 v1=1:=d1 hadj01
 have hd10:(pg r p hp).dist v1 v0=1:=d1 hadj01.symm
 have hd12:(pg r p hp).dist v1 v2=1:=d1 hadj12
 have hd21:(pg r p hp).dist v2 v1=1:=d1 hadj12.symm
 have hd23:(pg r p hp).dist v2 v3=1:=d1 hadj23
 have hd32:(pg r p hp).dist v3 v2=1:=d1 hadj23.symm
 have hd34:(pg r p hp).dist v3 v4=1:=d1 hadj34
 have hd43:(pg r p hp).dist v4 v3=1:=d1 hadj34.symm
 have hd20:(pg r p hp).dist v2 v0=2:=by
  rw [SimpleGraph.dist_comm]; exact hd02
 have hd31:(pg r p hp).dist v3 v1=2:=by
  rw [SimpleGraph.dist_comm]; exact hd13
 have hd42:(pg r p hp).dist v4 v2=2:=by
  rw [SimpleGraph.dist_comm]; exact hd24
 have hd30:(pg r p hp).dist v3 v0=3:=by
  rw [SimpleGraph.dist_comm]; exact hd03
 have hd41:(pg r p hp).dist v4 v1=3:=by
  rw [SimpleGraph.dist_comm]; exact hd14
 have hd40:(pg r p hp).dist v4 v0=4:=by
  rw [SimpleGraph.dist_comm]; exact hd04
 refine ⟨![v0,v1,v2,v3,v4],?_,?_⟩
 ·intro i j
  fin_cases i<;>fin_cases j<;>
   simp [hd01,hd10,hd12,hd21,hd23,hd32,hd34,hd43,hd02,hd20,
    hd13,hd31,hd24,hd42,hd03,hd30,hd14,hd41,hd04,hd40]<;>rfl
 ·intro w hw
  have hwval:5≤w.val:=by
   by_contra hlt
   interval_cases hwv:w.val
   ·exact hw ⟨0,by
     have hww:w=v0:=Fin.ext (by simp [v0,hwv])
     simp [hww]⟩
   ·exact hw ⟨1,by
     have hww:w=v1:=Fin.ext (by simp [v1,hwv])
     simp [hww]⟩
   ·exact hw ⟨2,by
     have hww:w=v2:=Fin.ext (by simp [v2,r,hwv])
     simp [hww]⟩
   ·exact hw ⟨3,by
     have hww:w=v3:=Fin.ext (by simp [v3,hwv])
     simp [hww]⟩
   ·exact hw ⟨4,by
     have hww:w=v4:=Fin.ext (by simp [v4,hwv])
     simp [hww]⟩
  have hwr:w≠r:=by
   intro h
   rw [h] at hwval
   simp [r] at hwval
  have hadjwr:(pg r p hp).Adj w r:=by
   apply Or.inl
   refine ⟨hwr,?_⟩
   show p w=r
   simp only [p]
   rw [if_neg (by omega),if_neg (by omega)]
  refine ⟨?_,2,Or.inl rfl,by simpa [v2] using hadjwr⟩
  apply d1s hadjwr
  intro x hadj
  rcases hadj with ⟨-,h1⟩ | ⟨-,h1⟩
  ·have:p w=r:=by
    simp only [p]
    rw [if_neg (by omega),if_neg (by omega)]
   rw [this] at h1
   exact h1.symm
  ·exfalso
   have hval:(p x).val=w.val:=congrArg Fin.val h1
   by_cases h0:x.val=0
   ·simp [p,h0] at hval
    omega
   ·by_cases h4:x.val=4
    ·simp [p,h0,h4] at hval
     omega
    ·simp [p,h0,h4,r] at hval
     omega
theorem prove_claim_11:Audit.A7603.claim_11:=by
 intro n hn
 show 3*(n - 1)<5*n - 6∧5*n - 6<5*n - 1∧
  attained (n:=n) (3*(n - 1))∧attained (n:=n) (5*n - 6)∧
  attained (n:=n) (5*n - 1)∧
  ∀ G:Graph n,G.IsTree →
   (xi G=3*(n - 1)↔starShape G)∧
   (xi G=5*n - 6↔midTree G 3)∧
   (xi G=5*n - 1↔midTree G 4)∧
   (xi G=3*(n - 1)∨xi G=5*n - 6∨5*n - 1≤xi G)
 refine ⟨by omega,by omega,as hn,am3 hn,
  am4 hn,?_⟩
 intro G hG
 rcases tri hn hG with ⟨hshape,hxi⟩ | ⟨hshape,hxi⟩ |
  ⟨hshape,hxi⟩ | hxi
 ·refine ⟨⟨fun _=>hshape,fun _=>hxi⟩,⟨fun h=>by omega,
   fun h=>by have:=xm3 hn hG h; omega⟩,
   ⟨fun h=>by omega,fun h=>by have:=xm4 hn hG h; omega⟩,
   Or.inl hxi⟩
 ·refine ⟨⟨fun h=>by omega,
   fun h=>by have:=xs (by omega) hG h; omega⟩,
   ⟨fun _=>hshape,fun _=>hxi⟩,
   ⟨fun h=>by omega,fun h=>by have:=xm4 hn hG h; omega⟩,
   Or.inr (Or.inl hxi)⟩
 ·refine ⟨⟨fun h=>by omega,
   fun h=>by have:=xs (by omega) hG h; omega⟩,
   ⟨fun h=>by omega,fun h=>by have:=xm3 hn hG h; omega⟩,
   ⟨fun _=>hshape,fun _=>hxi⟩,
   Or.inr (Or.inr (le_of_eq hxi.symm))⟩
 ·refine ⟨⟨fun h=>by omega,
   fun h=>by have:=xs (by omega) hG h; omega⟩,
   ⟨fun h=>by omega,fun h=>by have:=xm3 hn hG h; omega⟩,
   ⟨fun h=>by omega,fun h=>by have:=xm4 hn hG h; omega⟩,
   Or.inr (Or.inr (le_of_lt hxi))⟩

end Sub.S9491
