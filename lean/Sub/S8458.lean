import Mathlib
import Audit.A1640

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8458

open Audit.A1640 Finset
open scoped Classical

-- arXiv 2503.19621v3,Corollary 4.10.
open Polynomial
abbrev FM:=FinMatroid
abbrev Sel(n:ℕ):=Finset (Fin n)
abbrev um:=uniformMatroid
abbrev cm:=catalanMatroid
abbrev QP:=Polynomial ℚ
variable {N:ℕ} {M:FM N} {A B G:Sel N}
noncomputable def rk (M:FM N):=matroidRankFun M
noncomputable def lowF (M:FM N) (G:Sel N):=
 (flatsFinset M).filter (·⊆G)
noncomputable def upF (M:FM N) (G A:Sel N):=
 (lowF M G).filter fun B=>A⊆B
noncomputable def co (M:FM N) (G A:Sel N):=rk M G-rk M A
noncomputable def pKl (M:FM N) (G A:Sel N):=klPolyAux M A G N
noncomputable def zKl (M:FM N) (G A:Sel N):=
 ∑B∈upF M G A,X^(rk M B-rk M A)*pKl M G B
lemma rkMono (M:FM N) (h:A⊆B):rk M A≤ rk M B:=by
 unfold rk matroidRankFun
 exact Finset.sup_mono_fun (fun i _=>card_le_card (inter_subset_inter h Subset.rfl))
lemma rkStrict (ha:A∈flatsFinset M) (h:A⊂B):rk M A< rk M B:=by
 obtain ⟨i,hi,hj⟩:=exists_of_ssubset h
 exact ((mem_filter.mp ha).2 i hj).trans_le (rkMono M (insert_subset hi h.subset))
lemma rkTop (M:FM N) (A:Sel N):rk M A≤ matroidRank M:=
 rkMono M (subset_univ _)
lemma upSelf (ha:A∈lowF M G):A∈upF M G A:=mem_filter.mpr ⟨ha,Subset.rfl⟩
lemma coPos (ha:A∈lowF M G) (ne:A≠G):0< co M G A:=
 Nat.sub_pos_of_lt (rkStrict (mem_filter.mp ha).1 (Finset.ssubset_iff_subset_ne.mpr ⟨(mem_filter.mp ha).2,ne⟩))
lemma muStable (M:FM N) (A B:Sel N) (n:ℕ) (h:B.card≤ n) :
  mobiusAux M A B (n+1)=mobiusAux M A B n:=by
 induction n generalizing B with
 | zero =>
  have e:=card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  subst B
  by_cases a:A=∅ <;> simp [a,mobiusAux]
 | succ n ih =>
  rw [mobiusAux]
  conv_rhs=>rw [mobiusAux]
  split_ifs <;> try rfl
  congr 1
  exact sum_congr rfl fun H hH=>ih H
   (by have:=card_lt_card (mem_filter.mp hH).2.2;omega)
lemma klStable (M:FM N) (A:Sel N) (n:ℕ) (h:N≤A.card+n) :
  klPolyAux M A G (n+1)=klPolyAux M A G n:=by
 induction n generalizing A with
 | zero =>
  have e:A=univ:=eq_of_subset_of_card_le (subset_univ _) (by simpa using h)
  subst A
  by_cases eq:G=univ <;> simp [eq,klPolyAux]
 | succ n ih =>
  rw [klPolyAux]
  conv_rhs=>rw [klPolyAux]
  have eq:(∑H∈(flatsFinset M).filter (fun H=>A⊂H∧H⊆G),
    charPolyInterval M A H*klPolyAux M H G (n+1)) =
   ∑H∈(flatsFinset M).filter (fun H=>A⊂H∧H⊆G),
    charPolyInterval M A H*klPolyAux M H G n:=by
   apply sum_congr rfl
   intro H hH
   rw [ih H (by have:=card_lt_card (mem_filter.mp hH).2.1;omega)]
  simp only [eq]
lemma muCancel (_ha:A∈lowF M G) (hb:B∈upF M G A) :
  (∑C'∈(flatsFinset M).filter (fun W=>A⊆W∧W⊆B),
   (mobiusAux M A C' N:ℚ))=if A=B then 1 else 0:=by
 obtain ⟨b,h⟩:=mem_filter.mp hb
 have b:=(mem_filter.mp b).1
 let F:=(flatsFinset M).filter (fun W=>A⊆W∧W⊂B)
 have e:(flatsFinset M).filter (fun W=>A⊆W∧W⊆B)=insert B F:=by
  ext W
  by_cases eq:W=B
  ·simp [eq,b,h]
  ·simp [F,Finset.ssubset_iff_subset_ne,eq]
 rw [e,sum_insert (by simp [F]),← muStable M A B N (by simpa using card_le_univ B),mobiusAux]
 split
 ·rename_i eq
  have z:F=∅:=by
   ext H
   simp only [F,mem_filter,notMem_empty,iff_false]
   exact fun h=>h.2.2.not_ge (eq ▸ h.2.1)
  simp [z]
 ·push_cast
  exact neg_add_cancel _
lemma swapF (M:FM N) (G A:Sel N) (g:Sel N→Sel N→QP) :
  (∑B∈upF M G A,∑H∈upF M G B,g B H) =
  ∑H∈upF M G A,∑B∈(flatsFinset M).filter (fun B=>A⊆B∧B⊆H),g B H:=by
 rw [sum_sigma',sum_sigma']
 refine sum_bij' (fun p _=>⟨p.2,p.1⟩) (fun p _=>⟨p.2,p.1⟩) ?_ ?_
  (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
 ·intro p hp
  simp only [mem_sigma,upF,lowF,mem_filter] at hp ⊢
  exact ⟨⟨hp.2.1,hp.1.2.trans hp.2.2⟩,hp.1.1.1,hp.1.2,hp.2.2⟩
 ·intro p hp
  simp only [mem_sigma,upF,lowF,mem_filter] at hp ⊢
  exact ⟨⟨⟨hp.2.1,hp.2.2.2.trans hp.1.1.2⟩,hp.2.2.1⟩,hp.1.1,hp.2.2.2⟩
noncomputable def dualKl (M:FM N) (G A:Sel N):=
 ∑B∈upF M G A,reflect (co M G B) (pKl M G B)
noncomputable def muAct (M:FM N) (G A:Sel N) (f:Sel N→QP):=
 ∑B∈upF M G A,C (mobiusAux M A B N:ℚ)*f B
lemma muDual (ha:A∈lowF M G) :
  muAct M G A (dualKl M G)=reflect (co M G A) (pKl M G A):=by
 unfold muAct dualKl
 simp only [mul_sum]
 rw [swapF,sum_eq_single_of_mem A (upSelf ha)]
 ·rw [← sum_mul,← map_sum,muCancel ha (upSelf ha),ite_eq_left rfl,map_one,one_mul]
 ·intro B hb ne
  rw [← sum_mul,← map_sum,muCancel ha hb,ite_eq_right ne.symm,map_zero,zero_mul]
lemma muZ (M:FM N) (G A:Sel N) :
  muAct M G A (zKl M G)=∑B∈upF M G A,charPolyInterval M A B*pKl M G B:=by
 unfold muAct zKl
 simp only [mul_sum]
 rw [swapF]
 apply sum_congr rfl
 intro B _
 unfold charPolyInterval
 rw [sum_mul]
 exact sum_congr rfl fun _ _=>(mul_assoc _ _ _).symm
lemma muSelf (ha:A∈flatsFinset M) :
  mobiusAux M A A N=1∧charPolyInterval M A A=1:=by
 have e:mobiusAux M A A N=1:=by cases N <;> simp [mobiusAux]
 refine ⟨e,?_⟩
 rw [charPolyInterval,sum_eq_single_of_mem A (mem_filter.mpr ⟨ha,Subset.rfl,Subset.rfl⟩)]
 ·simp [e]
 ·intro B hb ne
  obtain ⟨_,h,h'⟩:=mem_filter.mp hb
  exact (ne (Subset.antisymm h' h)).elim
noncomputable def strictKl (M:FM N) (G A:Sel N):=
 ∑B∈(upF M G A).erase A,charPolyInterval M A B*pKl M G B
lemma coeffP (h:A⊆G) (ne:A≠G) (j:ℕ) :
  (pKl M G A).coeff j =
  if j<(co M G A+1)/2 then -(strictKl M G A).coeff j else 0:=by
 rw [pKl,← klStable M A N (by omega),klPolyAux,ite_eq_right ne,ite_eq_left h]
 have e:(flatsFinset M).filter (fun B=>A⊂B∧B⊆G)=(upF M G A).erase A:=by
  ext B
  simp only [upF,lowF,mem_filter,mem_erase,Finset.ssubset_iff_subset_ne]
  grind
 rw [e]
 change (∑i∈range ((co M G A+1)/2),C (-(strictKl M G A).coeff i)*X^i).coeff j=_
 rw [finsetSum_coeff]
 simp only [coeff_C_mul_X_pow,sum_ite_eq,mem_range]
def shortP (d:ℕ) (p:QP):=(d=0∧p=1) ∨ 2*p.natDegree< d
lemma smallP (ha:A∈lowF M G):shortP (co M G A) (pKl M G A):=by
 by_cases e:A=G
 ·left
  subst A
  exact ⟨Nat.sub_self _,by unfold pKl;cases N <;> simp [klPolyAux]⟩
 right
 have h:=coPos ha e
 have l:(pKl M G A).natDegree≤(co M G A-1)/2:=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi=>by rw [coeffP (mem_filter.mp ha).2 e,ite_eq_right (by omega)]
 omega
lemma coStep (h:B∈upF M G A):co M G A=rk M B-rk M A+co M G B:=by
 have:=rkMono M (mem_filter.mp (mem_filter.mp h).1).2
 have:=rkMono M (mem_filter.mp h).2
 unfold co
 omega
lemma degreeP (ha:A∈lowF M G):(pKl M G A).natDegree≤ co M G A:=by
 rcases smallP ha with ⟨e,h⟩ | h
 ·simp [h]
 ·omega
lemma degreeZ (M:FM N) (G A:Sel N):(zKl M G A).natDegree≤ co M G A:=by
 apply natDegree_sum_le_of_forall_le
 intro B h
 rw [coStep h]
 exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le _) (degreeP (mem_filter.mp h).1))
lemma reverseZ (M:FM N) (G A:Sel N) :
  reflect (co M G A) (zKl M G A)=dualKl M G A:=by
 let f:QP →+ QP:=⟨⟨reflect (co M G A),reflect_zero⟩,fun _ _=>reflect_add _ _ _⟩
 change f (zKl M G A)=_
 rw [zKl,map_sum]
 apply sum_congr rfl
 intro B h
 change reflect (co M G A) (X^(rk M B-rk M A)*pKl M G B)=_
 rw [coStep h,reflect_mul _ _ (natDegree_X_pow_le _) (degreeP (mem_filter.mp h).1),
  reflect_monomial,revAt_le le_rfl,Nat.sub_self,pow_zero,one_mul]
lemma palZ (ha:A∈lowF M G):reflect (co M G A) (zKl M G A)=zKl M G A:=by
 suffices aux:∀ n,∀F∈lowF M G,co M G F≤ n→ reflect (co M G F) (zKl M G F)=zKl M G F from
  aux _ A ha le_rfl
 intro n
 induction n using Nat.strong_induction_on with
 | ind n ih =>
  intro F hF h
  have self:=upSelf hF
  have eq:(∑B∈(upF M G F).erase F,C (mobiusAux M F B N:ℚ)*zKl M G B) =
    ∑B∈(upF M G F).erase F,C (mobiusAux M F B N:ℚ)*dualKl M G B:=by
   apply sum_congr rfl
   intro B hb
   obtain ⟨ne,m⟩:=mem_erase.mp hb
   have lt:=rkStrict (mem_filter.mp hF).1 (Finset.ssubset_iff_subset_ne.mpr ⟨(mem_filter.mp m).2,ne.symm⟩)
   have c:=coStep m
   rw [← reverseZ,ih (co M G B) (by omega) B (mem_filter.mp m).1 le_rfl]
  have z:=muZ M G F
  have u:=muDual hF
  rw [muAct,← add_sum_erase _ _ self,← add_sum_erase _ (fun B=>charPolyInterval M F B *
   pKl M G B) self,(muSelf (mem_filter.mp hF).1).1,(muSelf (mem_filter.mp hF).1).2,Int.cast_one,map_one,one_mul,one_mul,eq] at z
  rw [muAct,← add_sum_erase _ _ self,(muSelf (mem_filter.mp hF).1).1,Int.cast_one,map_one,one_mul] at u
  have low (j:ℕ) (hj:2*j< co M G F) :
    (zKl M G F).coeff (co M G F-j)=(zKl M G F).coeff j:=by
   have ne:F≠G:=by
    intro e
    subst F
    have:co M G G=0:=Nat.sub_self _
    omega
   have l:=congrArg (fun p:QP=>p.coeff j) z
   have r:=congrArg (fun p:QP=>p.coeff j) u
   simp only [coeff_add,← reverseZ M G F,coeff_reflect,revAt_le (show j≤ co M G F by omega)] at l r
   rw [coeffP (mem_filter.mp hF).2 ne,ite_eq_right (by omega)] at r
   rw [coeffP (mem_filter.mp hF).2 ne,ite_eq_left (by omega),strictKl] at l
   linarith only [l,r]
  ext j
  rw [coeff_reflect]
  by_cases h':j≤ co M G F
  ·rw [revAt_le h']
   rcases lt_trichotomy (2*j) (co M G F) with l | e | l
   ·exact low j l
   ·rw [show co M G F-j=j by omega]
   ·exact (by simpa [Nat.sub_sub_self h'] using (low (co M G F-j) (by omega)).symm)
  ·rw [revAt_eq_self_of_lt (lt_of_not_ge h')]
structure Net15 where
 I:Type
 S:Finset I
 rel:I→I→Prop
 r:I→ℕ
 p:I→QP
noncomputable def above (D:Net15) (a:D.I):=D.S.filter (D.rel a)
noncomputable def zP (D:Net15) (a:D.I):=
 ∑b∈above D a,X^(D.r b-D.r a)*D.p b
structure Sound (D:Net15) (k:ℕ):Prop where
 le:∀ a∈D.S,D.r a≤ k
 self:∀ a∈D.S,D.rel a a
 strict:∀ a∈D.S,∀b∈D.S,D.rel a b→ a≠b→D.r a<D.r b
 small:∀ a∈D.S,shortP (k-D.r a) (D.p a)
 bound:∀ a∈D.S,(zP D a).natDegree≤ k-D.r a
 pal:∀ a∈D.S,reflect (k-D.r a) (zP D a)=zP D a
noncomputable abbrev net (M:FM N):Net15:=
 ⟨Sel N,flatsFinset M,(·⊆·),rk M,fun A=>(-1)^rk M A*invKlPolyAux M A univ N⟩
noncomputable abbrev crossD (D E:Net15):Net15:=
 ⟨D.I × E.I,D.S×ˢE.S,fun a b=>D.rel a.1 b.1∧E.rel a.2 b.2,
  fun x=>D.r x.1+E.r x.2,fun x=>D.p x.1*E.p x.2⟩
lemma abovePair (D E:Net15) (a:D.I × E.I) :
  above (crossD D E) a=above D a.1×ˢabove E a.2:=by
 ext x
 simp [above,crossD,and_assoc,and_left_comm]
lemma shortProduct {d e:ℕ} {p q:QP} (h:shortP d p) (g:shortP e q) :
  shortP (d+e) (p*q):=by
 have l:=natDegree_mul_le (p:=p) (q:=q)
 rcases h with ⟨rfl,rfl⟩|h
 ·simpa
 rcases g with ⟨rfl,rfl⟩|g
 ·simp [shortP,h]
 right;omega
lemma zPair {D E:Net15} {k l:ℕ} (hd:Sound D k) (he:Sound E l)
  {a:D.I × E.I} (ha:a∈D.S×ˢE.S) :
  zP (crossD D E) a=zP D a.1*zP E a.2:=by
 obtain ⟨ha,hb⟩:=mem_product.mp ha
 rw [zP,abovePair,sum_product,zP,zP,sum_mul]
 apply sum_congr rfl
 intro b h
 rw [mul_sum]
 apply sum_congr rfl
 intro c g
 have d:D.r a.1≤D.r b:=by
  by_cases e:a.1=b
  ·rw [e]
  exact (hd.strict _ ha _ (mem_filter.mp h).1 (mem_filter.mp h).2 e).le
 have e:E.r a.2≤E.r c:=by
  by_cases e:a.2=c
  ·rw [e]
  exact (he.strict _ hb _ (mem_filter.mp g).1 (mem_filter.mp g).2 e).le
 dsimp only [crossD]
 rw [show D.r b+E.r c-(D.r a.1+E.r a.2)=D.r b-D.r a.1+(E.r c-E.r a.2) by omega,pow_add]
 ring
lemma soundPair {D E:Net15} {k l:ℕ} (hd:Sound D k) (he:Sound E l) :
  Sound (crossD D E) (k+l):=by
 have eq (a:D.I × E.I) (h:a∈D.S×ˢE.S) :
   k+l-(D.r a.1+E.r a.2)=k-D.r a.1+(l-E.r a.2):=by
  have:=hd.le _ (mem_product.mp h).1
  have:=he.le _ (mem_product.mp h).2
  omega
 constructor
 ·intro a h
  exact Nat.add_le_add (hd.le _ (mem_product.mp h).1) (he.le _ (mem_product.mp h).2)
 ·intro a h
  exact ⟨hd.self _ (mem_product.mp h).1,he.self _ (mem_product.mp h).2⟩
 ·rintro ⟨a,b⟩ h ⟨c,d⟩ g ⟨u,v⟩ ne
  obtain ⟨ha,hb⟩:=mem_product.mp h
  obtain ⟨hc,hd'⟩:=mem_product.mp g
  change D.r a+E.r b<D.r c+E.r d
  have l:a≠c→D.r a<D.r c:=hd.strict _ ha _ hc u
  have r:b≠d→E.r b<E.r d:=he.strict _ hb _ hd' v
  by_cases e:a=c
  ·subst c
   have hbd:b≠d:=fun h=>ne (by rw [h])
   exact Nat.add_lt_add_left (r hbd) _
  by_cases e':b=d
  ·subst d;exact Nat.add_lt_add_right (l e) _
  exact Nat.add_lt_add (l e) (r e')
 ·intro a h
  rw [eq a h]
  exact shortProduct (hd.small _ (mem_product.mp h).1) (he.small _ (mem_product.mp h).2)
 ·intro a h
  rw [eq a h,zPair hd he h]
  exact natDegree_mul_le.trans (Nat.add_le_add
   (hd.bound _ (mem_product.mp h).1) (he.bound _ (mem_product.mp h).2))
 ·intro a h
  rw [eq a h,zPair hd he h,reflect_mul _ _
   (hd.bound _ (mem_product.mp h).1) (he.bound _ (mem_product.mp h).2),
   hd.pal _ (mem_product.mp h).1,he.pal _ (mem_product.mp h).2]
-- Rank-weighted weak chains of flats.
noncomputable def under (D:Net15) (a:D.I):=D.S.filter fun b=>D.rel b a
noncomputable def tags (D:Net15):List ℚ→D.I→ℚ
 | [],_=>1
 | x::l,a=>∑b∈under D a,x^D.r b*tags D l b
lemma tagPair (D E:Net15) (l:List ℚ) (a:D.I × E.I) :
  tags (crossD D E) l a=tags D l a.1*tags E l a.2:=by
 induction l generalizing a with
 | nil=>simp [tags]
 | cons x l ih =>
  have e:under (crossD D E) a=under D a.1×ˢunder E a.2:=by
   ext p; simp [under,crossD,and_assoc,and_left_comm]
  rw [tags,e,sum_product,tags,tags,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [ih]
  dsimp only [crossD]
  rw [pow_add]
  ring
lemma ascend (D:Net15) (l:List ℚ) (x:ℚ) (f:D.I→ℚ) :
  (∑a∈D.S,x^D.r a*tags D l a*∑b∈above D a,f b) =
  ∑b∈D.S,tags D (x::l) b*f b:=by
 simp only [tags,under,above,sum_filter,mul_sum,sum_mul,mul_ite,ite_mul,zero_mul,mul_zero]
 rw [sum_comm]
variable {ι:Type} {s:Finset ι} {D:ι→Net15} {c:ι→ℚ} {k:ℕ}
noncomputable def test (s:Finset ι) (D:ι→Net15) (c:ι→ℚ) (l:List ℚ)
  (j:ℕ) (f:∀ i,(D i).I→ℚ):=
 ∑i∈s,c i*∑a∈(D i).S with (D i).r a=j,tags (D i) l a*f i a
lemma select15 (l:List ℚ) (f:∀ i,(D i).I→ℚ)
  (h:∀ x:ℚ,(∑i∈s,c i*∑a∈(D i).S,x^(D i).r a*tags (D i) l a*f i a)=0)
  (j:ℕ):test s D c l j f=0:=by
 let P:QP:=∑i∈s,C (c i)*∑a∈(D i).S,
  C (tags (D i) l a*f i a)*X^(D i).r a
 have e:P=0:=by
  apply Polynomial.funext
  intro x
  simp only [P,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_zero]
  rw [← h x]
  apply sum_congr rfl
  intro i _
  congr 1
  exact sum_congr rfl fun _ _=>by ring
 have eq:=congrArg (fun p:QP=>p.coeff j) e
 simp only [P,finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero,coeff_zero] at eq
 simpa only [test,sum_filter,eq_comm (a:=j)] using eq
lemma byRank15 (hs:∀ i∈s,Sound (D i) k)
  (l:List ℚ) (f:∀ i,(D i).I→ℚ)
  (h:∀ j,test s D c l j f=0) :
  (∑i∈s,c i*∑a∈(D i).S,tags (D i) l a*f i a)=0:=by
 calc
  _=∑i∈s,c i*∑j∈range (k+1),∑a∈(D i).S with
    (D i).r a=j,tags (D i) l a*f i a:=by
   apply sum_congr rfl
   intro i hi
   rw [sum_fiberwise_of_maps_to (fun a ha=>mem_range.mpr (Nat.lt_succ_of_le ((hs i hi).le a ha)))]
  _=_:=by
   simp only [mul_sum]
   rw [sum_comm]
   exact sum_eq_zero fun j _=>by simpa only [test,mul_sum] using h j
lemma sameTest {l:List ℚ} {j:ℕ} {f g:∀ i,(D i).I→ℚ}
  (h:∀ i∈s,∀a∈(D i).S,(D i).r a=j→ f i a=g i a) :
  test s D c l j f=test s D c l j g:=by
 unfold test
 apply sum_congr rfl
 intro i hi
 congr 1
 exact sum_congr rfl fun a ha=>by rw [h i hi a (mem_filter.mp ha).1 (mem_filter.mp ha).2]
lemma addTest (l:List ℚ) (j:ℕ) (f g:∀ i,(D i).I→ℚ) :
  test s D c l j (fun i a=>f i a+g i a)=test s D c l j f+test s D c l j g:=by
 simp [test,mul_add,sum_add_distrib]
def balanced15 (s:Finset ι) (D:ι→Net15) (c:ι→ℚ):=
 ∀(l:List ℚ) (x:ℚ),
  (∑i∈s,c i*∑a∈(D i).S,x^(D i).r a*tags (D i) l a)=0
noncomputable def pc (D:ι→Net15) (j:ℕ) (i:ι) (a:(D i).I):=
 ((D i).p a).coeff j
lemma testZero (l:List ℚ) (j:ℕ):test s D c l j (fun _ _=>0)=0:=by
 simp [test]
lemma fromAbove (hs:∀ i∈s,Sound (D i) k)
  (r:ℕ) (ih:∀ q,r< q→∀ l j,test s D c l q (pc D j)=0)
  (l:List ℚ) (j:ℕ) :
  test s D c l r (fun i a=>(zP (D i) a).coeff j) =
  test s D c l r (pc D j):=by
 let f (i:ι) (a:(D i).I):=
  if r<(D i).r a then (X^((D i).r a-r)*(D i).p a).coeff j else 0
 have total (w:List ℚ) :
   (∑i∈s,c i*∑a∈(D i).S,tags (D i) w a*f i a)=0:=by
  apply byRank15 hs
  intro q
  by_cases h:r< q∧q-r≤ j
  ·rw [← ih q h.1 w (j-(q-r))]
   exact sameTest fun i _ a _ e=>by
    simp only [f,pc,e,ite_eq_left h.1,coeff_X_pow_mul',ite_eq_left h.2]
  ·rw [← testZero (s:=s) (D:=D) (c:=c) w q]
   exact sameTest fun i _ a _ e=>by
    simp only [f,e,coeff_X_pow_mul'];split_ifs <;> tauto
 have z:test s D c l r (fun i a=>∑b∈above (D i) a,f i b)=0:=by
  apply select15
  intro x
  simp_rw [ascend]
  exact total (x::l)
 rw [← add_zero (test s D c l r (pc D j)),← z,← addTest]
 apply sameTest
 intro i hi a ha e
 have h:=hs i hi
 have mem:a∈above (D i) a:=mem_filter.mpr ⟨ha,h.self _ ha⟩
 rw [zP,finsetSum_coeff,← add_sum_erase _ _ mem,← add_sum_erase _ (f i) mem]
 have ez:f i a=0:=by simp [f,e]
 rw [ez,zero_add,Nat.sub_self,pow_zero,one_mul]
 congr 1
 apply sum_congr rfl
 intro b hb
 obtain ⟨ne,hb⟩:=mem_erase.mp hb
 have lt:=h.strict _ ha _ (mem_filter.mp hb).1 (mem_filter.mp hb).2 ne.symm
 rw [e] at lt ⊢
 exact (ite_eq_left lt).symm
lemma weightedP (hs:∀ i∈s,Sound (D i) k) (bal:balanced15 s D c)
  (r:ℕ) (l:List ℚ) (j:ℕ):test s D c l r (pc D j)=0:=by
 induction e:k-r using Nat.strong_induction_on generalizing r l j with
 | ind n ih =>
  by_cases h:k≤ r
  ·have eq:test s D c l r (pc D j) =
     test s D c l r (fun _ _=>(1:QP).coeff j):=by
    apply sameTest
    intro i hi a ha ea
    have m:=(hs i hi).small a ha
    rw [ea,Nat.sub_eq_zero_of_le h] at m
    have one:=(m.resolve_right (by omega)).2
    rw [pc,one]
   rw [eq]
   apply select15
   intro x
   simp only [← sum_mul,← mul_assoc]
   rw [bal l x,zero_mul]
  have lo:r< k:=lt_of_not_ge h
  have high (p:ℕ) (u:k-r≤2*p):test s D c l r (pc D p)=0:=by
   rw [← testZero (s:=s) (D:=D) (c:=c) l r]
   apply sameTest
   intro i hi a ha ea
   have m:=(hs i hi).small a ha
   rw [ea] at m
   have deg:=m.resolve_left (fun z=>by have:=z.1;omega)
   exact coeff_eq_zero_of_natDegree_lt (by omega)
  by_cases w:k-r≤2*j
  ·exact high j w
  have earlier (q:ℕ) (hq:r< q) (l:List ℚ) (p:ℕ) :
    test s D c l q (pc D p)=0:=ih _ (show k-q< n by omega) q l p rfl
  rw [← high (k-r-j) (by omega),← fromAbove hs r earlier,← fromAbove hs r earlier]
  apply sameTest
  intro i hi a ha ea
  have m:=(hs i hi).pal a ha
  rw [ea] at m
  have ep:=congrArg (fun p:QP=>p.coeff j) m
  rw [coeff_reflect,revAt_le (show j≤ k-r by omega)] at ep
  exact ep.symm
structure Starts (D:Net15) (a:D.I):Prop where
 mem:a∈D.S
 rank:D.r a=0
 first:∀ b∈D.S,D.rel a b
lemma invStable (M:FM N) (A:Sel N) (n:ℕ) (h:N≤A.card+n) :
  invKlPolyAux M A univ (n+1)=invKlPolyAux M A univ n:=by
 induction n generalizing A with
 | zero =>
  have e:A=univ:=eq_of_subset_of_card_le (subset_univ _) (by simpa using h)
  simp [e,invKlPolyAux]
 | succ n ih =>
  rw [invKlPolyAux]
  conv_rhs=>rw [invKlPolyAux]
  have eq:(∑H∈(flatsFinset M).filter (fun H=>A⊂H∧H⊆univ),
    (-1:QP)^(matroidRankFun M H-matroidRankFun M A)*klPolyAux M A H N*invKlPolyAux M H univ (n+1)) =
   ∑H∈(flatsFinset M).filter (fun H=>A⊂H∧H⊆univ),
    (-1:QP)^(matroidRankFun M H-matroidRankFun M A)*klPolyAux M A H N*invKlPolyAux M H univ n:=by
   apply sum_congr rfl
   intro H hH
   rw [ih H (by have:=card_lt_card (mem_filter.mp hH).2.1;omega)]
  simp only [eq]
abbrev Links (D:Net15):=D.I→D.I→QP
noncomputable abbrev cut (D:Net15) (f:Links D) (b:D.I):Net15:=
 ⟨D.I,under D b,D.rel,D.r,fun a=>f a b⟩
structure Link (D:Net15) (f:Links D) (k:ℕ):Prop where
 ok:∀ b∈D.S,Sound (cut D f b) (D.r b)
 le:∀ a∈D.S,D.r a≤ k
 self:∀ a∈D.S,D.rel a a
 trans:∀ {a b d},D.rel a b→D.rel b d→D.rel a d
 strict:∀ a∈D.S,∀b∈D.S,D.rel a b→ a≠b→D.r a<D.r b
 one:∀ a∈D.S,f a a=1
 inv:∀ a∈D.S,(∑b∈above D a,f a b*D.p b) =
  if D.r a=k then (-1)^k else 0
noncomputable def kM (M:FM N):Links (net M):=fun a b=>pKl M b a
lemma kMlink (M:FM N):Link (net M) (kM M) (matroidRank M):=by
 have self (F:Sel N):kM M F F=1:=by
  unfold kM pKl;cases N <;> simp [klPolyAux]
 refine ⟨?_,fun a _=>rkTop M a,fun _ _=>Subset.rfl,fun h e=>h.trans e,
  fun _ h _ _ e n=>rkStrict h (Finset.ssubset_iff_subset_ne.mpr ⟨e,n⟩),fun a _=>self a,?_⟩
 ·intro G _
  have e:under (net M) G=lowF M G:=by ext; simp [under,lowF,net]
  have inG (a:Sel N) (h:a∈under (net M) G):a∈lowF M G:=e ▸ h
  have q (F:Sel N):zP (cut (net M) (kM M) G) F=zKl M G F:=by
   have h:above (cut (net M) (kM M) G) F=upF M G F:=by
    ext B
    simp [above,cut,upF,net,under,lowF]
   rw [zP,h];rfl
  constructor
  ·exact fun _ h=>rkMono M (mem_filter.mp (inG _ h)).2
  ·exact fun _ _=>Subset.rfl
  ·exact fun _ h _ _ le ne=>rkStrict (mem_filter.mp (inG _ h)).1 (Finset.ssubset_iff_subset_ne.mpr ⟨le,ne⟩)
  ·exact fun a h=>smallP (M:=M) (G:=G) (A:=a) (e ▸ h)
  ·intro a h
   rw [q]
   exact degreeZ M G a
  ·intro a h
   rw [q]
   exact palZ (M:=M) (G:=G) (A:=a) (e ▸ h)
 ·intro F hf
  have m:F∈above (net M) F:=by simp [above,net];exact hf
  rw [← add_sum_erase _ _ m,self,one_mul]
  let T:=(above (net M) F).erase F
  by_cases e:F=univ
  ·subst F
   have h:(above (net M) univ).erase univ=∅:=by ext; simp [above,net];grind
   have v:invKlPolyAux M univ univ N=1:=by cases N <;> simp [invKlPolyAux]
   rw [h,sum_empty,add_zero]
   simp [v,matroidRank,rk]
  have lt:rk M F< matroidRank M:=rkStrict hf (ssubset_univ_iff.mpr e)
  rw [ite_eq_right lt.ne]
  have sets:(flatsFinset M).filter (fun B=>F⊂B∧B⊆univ)=T:=by
   ext B
   simp [T,above,net,Finset.ssubset_iff_subset_ne]
   grind
  change (-1:QP)^rk M F*invKlPolyAux M F univ N+_=0
  conv_lhs =>
   lhs
   rhs
   rw [← invStable M F N (by omega),invKlPolyAux,ite_eq_right e,ite_eq_left (subset_univ _),sets]
  rw [mul_neg,mul_sum,neg_add_eq_zero]
  apply sum_congr rfl
  intro H hH
  have sub:=(mem_erase.mp hH).2
  simp only [above,net,mem_filter] at sub
  have le:=rkMono M sub.2
  unfold rk at le ⊢
  rw [← mul_assoc,← mul_assoc,← pow_add,Nat.add_sub_of_le le]
  simp only [kM,pKl,rk]
  ring
noncomputable def pairK {D E:Net15} (f:Links D) (g:Links E) :
  Links (crossD D E):=fun a b=>f a.1 b.1*g a.2 b.2
lemma linkedPair {D E:Net15} {f:Links D} {g:Links E} {l:ℕ}
  (h:Link D f k) (e:Link E g l):Link (crossD D E) (pairK f g) (k+l):=by
 constructor
 ·rintro ⟨a,b⟩ ha
  obtain ⟨u,v⟩:=mem_product.mp ha
  have q:cut (crossD D E) (pairK f g) (a,b) =
    crossD (cut D f a) (cut E g b):=by
   have w:under (crossD D E) (a,b)=under D a×ˢunder E b:=by
    ext; simp [under,crossD,and_assoc,and_left_comm]
   unfold cut
   rw [w]
   rfl
  rw [q]
  exact soundPair (h.ok _ u) (e.ok _ v)
 ·exact fun _ m=>Nat.add_le_add (h.le _ (mem_product.mp m).1) (e.le _ (mem_product.mp m).2)
 ·exact fun _ m=>⟨h.self _ (mem_product.mp m).1,e.self _ (mem_product.mp m).2⟩
 ·exact fun p q=>⟨h.trans p.1 q.1,e.trans p.2 q.2⟩
 ·intro a ha b hb r ne
  have t:=h.strict _ (mem_product.mp ha).1 _ (mem_product.mp hb).1 r.1
  have u:=e.strict _ (mem_product.mp ha).2 _ (mem_product.mp hb).2 r.2
  by_cases l:a.1=b.1
  ·exact Nat.add_lt_add_of_le_of_lt (congrArg D.r l).le (u fun z=>ne (Prod.ext l z))
  by_cases m:a.2=b.2
  ·exact Nat.add_lt_add_of_lt_of_le (t l) (congrArg E.r m).le
  exact Nat.add_lt_add (t l) (u m)
 ·intro a ha
  rw [pairK,h.one _ (mem_product.mp ha).1,e.one _ (mem_product.mp ha).2,mul_one]
 ·intro a ha
  obtain ⟨u,v⟩:=mem_product.mp ha
  rw [abovePair,sum_product]
  have eq:=congrArg₂ (·*·) (h.inv _ u) (e.inv _ v)
  refine Eq.trans ?_ (eq.trans ?_)
  ·rw [sum_mul]
   apply sum_congr rfl
   intro i _
   rw [mul_sum]
   exact sum_congr rfl fun j _=>by dsimp [crossD,pairK];ring
  ·have:=h.le _ u
   have:=e.le _ v
   dsimp only [crossD]
   rw [pow_add]
   split_ifs <;> first | omega | simp
lemma evalTest (hs:∀ i∈s,Sound (D i) k) (bal:balanced15 s D c)
  (l:List ℚ) (r:ℕ) (z:ℚ) :
  test s D c l r (fun i a=>eval z ((D i).p a))=0:=by
 have u:(∑i∈s,C (c i)*∑a∈(D i).S with (D i).r a=r,
   C (tags (D i) l a)*(D i).p a)=(0:QP):=by
  ext j
  simp only [finsetSum_coeff,coeff_C_mul,coeff_zero]
  exact weightedP hs bal r l j
 have e:=congrArg (eval z) u
 simpa only [test,eval_finsetSum,eval_mul,eval_C,eval_zero] using e
lemma cutTag {E:Net15} {f:Links E} (h:Link E f k) (l:List ℚ)
  {a b:E.I} (hab:E.rel a b):tags (cut E f b) l a=tags E l a:=by
 induction l generalizing a with
 | nil=>rfl
 | cons x l ih =>
  have e:under (cut E f b) a=under E a:=by
   ext y
   simp only [cut,under,mem_filter]
   exact ⟨fun q=>⟨q.1.1,q.2⟩,fun q=>⟨⟨q.1,h.trans q.2 hab⟩,q.2⟩⟩
  rw [tags,tags,e]
  exact sum_congr rfl fun y hy=>by rw [ih (h.trans (mem_filter.mp hy).2 hab)]
variable {K:∀ i,Links (D i)}
noncomputable def ev (D:ι→Net15) (z:ℚ) (i:ι) (a:(D i).I):=
 eval z ((D i).p a)
noncomputable def liftP (K:∀ i,Links (D i)) (z:ℚ) (q:ℕ) (i:ι) (a:(D i).I):=
 ∑b∈(D i).S with (D i).r b=q,
  if (D i).rel a b then eval z (K i a b)*ev D z i b else 0
lemma nextInv (h:∀ i∈s,Link (D i) (K i) k) (z:ℚ) (q:ℕ)
  (ih:∀ l,test s D c l q (ev D z)=0) (l:List ℚ) (r:ℕ) :
  test s D c l r (liftP K z q)=0:=by
 let J:=fun i=>(D i).S.filter fun b=>(D i).r b=q
 let B (p:Σ i,(D i).I):=cut (D p.1) (K p.1) p.2
 let u (p:Σ i,(D i).I):=c p.1*ev D z p.1 p.2
 have ok:∀ p∈s.sigma J,Sound (B p) q:=by
  rintro ⟨i,b⟩ hp
  obtain ⟨hi,hb⟩:=mem_sigma.mp hp
  obtain ⟨hb,eq⟩:=mem_filter.mp hb
  exact eq ▸ (h i hi).ok _ hb
 have bal:balanced15 (s.sigma J) B u:=by
  intro m x
  rw [sum_sigma,← ih (x::m)]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  change c i*ev D z i b*(∑a∈under (D i) b,x^(D i).r a *
   tags (cut (D i) (K i) b) m a)=_
  rw [tags]
  have e:(∑a∈under (D i) b,x^(D i).r a*tags (cut (D i) (K i) b) m a) =
    ∑a∈under (D i) b,x^(D i).r a*tags (D i) m a:=
   sum_congr rfl fun a ha=>by rw [cutTag (h i hi) m (mem_filter.mp ha).2]
  rw [e];ring
 have e:=evalTest ok bal l r z
 unfold test at e ⊢
 rw [sum_sigma] at e
 refine Eq.trans ?_ e
 apply sum_congr rfl
 intro i hi
 unfold liftP
 simp only [mul_sum]
 rw [sum_comm]
 apply sum_congr rfl
 intro b _
 have sub:((cut (D i) (K i) b).S.filter fun a=>(D i).r a=r) =
   ((D i).S.filter fun a=>(D i).r a=r).filter fun a=>(D i).rel a b:=by
  ext; simp [under,and_assoc,and_comm,and_left_comm]
 dsimp only [B,u]
 rw [sub]
 conv_rhs=>rw [sum_filter]
 apply sum_congr rfl
 intro a _
 by_cases ha:(D i).rel a b
 ·rw [ite_eq_left ha,ite_eq_left ha,cutTag (h i hi) l ha];ring
 ·simp [ha]
lemma decomposeP {i:ι} (h:Link (D i) (K i) k) (z:ℚ) (a:(D i).I)
  (ha:a∈(D i).S) :
  ev D z i a+∑q∈Ioc ((D i).r a) k,liftP K z q i a =
  if (D i).r a=k then (-1:ℚ)^k else 0:=by
 have g:=congrArg (eval z) (h.inv a ha)
 simp only [eval_finsetSum,eval_mul,apply_ite (eval z),eval_pow,eval_neg,eval_one,eval_zero] at g
 rw [← add_sum_erase _ _ (show a∈above (D i) a from mem_filter.mpr ⟨ha,h.self _ ha⟩),
  h.one _ ha,eval_one,one_mul] at g
 rw [← g]
 congr 1
 unfold liftP
 rw [sum_fiberwise_eq_sum_filter,← sum_filter]
 have e:(((D i).S.filter fun b=>(D i).r b∈Ioc ((D i).r a) k).filter
   fun b=>(D i).rel a b)=(above (D i) a).erase a:=by
  ext b
  simp only [mem_filter,mem_Ioc,above,mem_erase]
  constructor
  ·rintro ⟨⟨hb,lt,_⟩,u⟩
   exact ⟨fun e=>by subst b;omega,hb,u⟩
  ·rintro ⟨ne,hb,u⟩
   exact ⟨⟨hb,h.strict _ ha _ hb u ne.symm,h.le _ hb⟩,u⟩
 rw [e]
 rfl
lemma invTest (h:∀ i∈s,Link (D i) (K i) k) (bal:balanced15 s D c)
  (r:ℕ) (z:ℚ) (l:List ℚ) :
  test s D c l r (ev D z)=0:=by
 induction e:k-r using Nat.strong_induction_on generalizing r l with
 | ind n ih =>
  let g (i:ι) (a:(D i).I):=∑q∈Ioc r k,liftP K z q i a
  have w:test s D c l r g=0:=by
   calc
    _=∑q∈Ioc r k,test s D c l r (liftP K z q):=by
     unfold test g
     rw [sum_comm (s:=Ioc r k)]
     apply sum_congr rfl
     intro i _
     rw [← mul_sum,sum_comm]
     simp only [mul_sum]
    _=_:=sum_eq_zero fun q hq=>nextInv h z q (fun m =>
     ih _ (show k-q< n by rw [mem_Ioc] at hq;omega) q m rfl) l r
  rw [← add_zero (test s D c l r (ev D z)),← w,← addTest]
  let d:=if r=k then (-1:ℚ)^k else 0
  have v:test s D c l r (fun _ _=>d)=0:=by
   apply select15
   intro x
   simp only [← sum_mul,← mul_assoc]
   rw [bal l x,zero_mul]
  rw [w,← v]
  apply sameTest
  intro i hi a ha eq
  unfold g d
  rw [← eq]
  exact decomposeP (h i hi) z a ha
lemma moveQ (h:∀ i∈s,Link (D i) (K i) k) (bal:balanced15 s D c)
  (base:∀ i,(D i).I) (hb:∀ i∈s,Starts (D i) (base i)) :
  (∑i∈s,C (c i)*(D i).p (base i))=0:=by
 apply Polynomial.funext
 intro z
 simp only [eval_finsetSum,eval_mul,eval_C,eval_zero]
 refine Eq.trans ?_ (invTest h bal 0 z [])
 unfold test
 apply sum_congr rfl
 intro i hi
 have g:=hb i hi
 rw [sum_eq_single_of_mem (base i) (mem_filter.mpr ⟨g.mem,g.rank⟩),tags,one_mul]
 ·rfl
 ·intro a ha e
  have t:=(h i hi).strict _ g.mem _ (mem_filter.mp ha).1
   (g.first _ (mem_filter.mp ha).1) e.symm
  rw [g.rank,(mem_filter.mp ha).2] at t
  omega
variable {N r a b:ℕ}
lemma extendPart (M:FM N) {I:Sel N} (ind:M.indep I) :
  ∃B∈basesFinset M,I⊆B:=by
 let F:=univ.filter (fun B=>M.indep B∧I⊆B)
 have mem:I∈F:=mem_filter.mpr ⟨mem_univ _,ind,Subset.rfl⟩
 obtain ⟨B,m,largest⟩:=exists_max_image F card ⟨I,mem⟩
 obtain ⟨_,ok,sub⟩:=mem_filter.mp m
 refine ⟨B,mem_filter.mpr ⟨mem_univ _,ok,?_⟩,sub⟩
 intro J good sup
 exact (eq_of_subset_of_card_le sup (largest J
  (mem_filter.mpr ⟨mem_univ _,good,sub.trans sup⟩))).symm
lemma rkLe (M:FM N) {I T:Sel N} (sub:I⊆T) (ind:M.indep I) :
  I.card≤ matroidRankFun M T:=by
 obtain ⟨B,mem,incl⟩:=extendPart M ind
 exact (card_le_card (subset_inter sub incl)).trans
  (Finset.le_sup (f:=fun B=>(T ∩ B).card) mem)
lemma realizeRank (M:FM N) (T:Sel N) :
  ∃I⊆T,M.indep I∧I.card=matroidRankFun M T:=by
 obtain ⟨B,hB,_⟩:=extendPart M M.empty_indep
 obtain ⟨C,hC,maxC⟩:=exists_max_image (basesFinset M) (fun B=>(T ∩ B).card) ⟨B,hB⟩
 have good:M.indep (T ∩ C):=M.subset_indep inter_subset_right (mem_filter.mp hC).2.1
 exact ⟨T ∩ C,inter_subset_left,good,le_antisymm (rkLe M inter_subset_left good)
  (Finset.sup_le maxC)⟩
lemma rkU (k N:ℕ) (T:Sel N) :
  matroidRankFun (um k N) T=min T.card k:=by
 apply le_antisymm
 ·obtain ⟨I,hI,h,e⟩:=realizeRank (um k N) T
  rw [← e]
  exact le_min (card_le_card hI) h
 ·obtain ⟨I,hI,e⟩:=Finset.exists_subset_card_eq (min_le_left T.card k)
  rw [← e]
  exact rkLe _ hI (show I.card≤ k from e.le.trans (min_le_right _ _))
def bits (N a b:ℕ):Sel N:=
 univ.filter (fun i=>a≤ i.val % (a+b))
def blocks (N a b:ℕ):=schubertMatroid N (bits N a b)
lemma rkAll (N a b:ℕ):matroidRank (blocks N a b)=(bits N a b).card:=by
 apply le_antisymm
 ·obtain ⟨I,_,hI,e⟩:=realizeRank (blocks N a b) univ
  rw [matroidRank,← e]
  cases N with
  | zero=>rw [Subsingleton.elim I (bits 0 a b)]
  | succ N =>
   have h:=hI (0:Fin (N+1))
   simpa using h
 ·exact rkLe _ (subset_univ _) (fun _=>le_rfl)
def joinF (U:Sel r) (V:Sel N):Sel (r+N):=
 (U.disjSum V).map finSumFinEquiv.toEmbedding
noncomputable def splitF (r N:ℕ) :
  Sel r × Sel N ≃ Sel (r+N):=
 Finset.sumEquiv.symm.toEquiv.trans finSumFinEquiv.finsetCongr
lemma leftMem (U:Sel r) (V:Sel N) (i:Fin r) :
  i.castAdd N∈joinF U V↔i∈U:=by
 rw [joinF,mem_map_equiv,← finSumFinEquiv_apply_left,Equiv.symm_apply_apply,inl_mem_disjSum]
lemma rightMem (U:Sel r) (V:Sel N) (i:Fin N) :
  i.natAdd r∈joinF U V↔i∈V:=by
 rw [joinF,mem_map_equiv,← finSumFinEquiv_apply_right,Equiv.symm_apply_apply,inr_mem_disjSum]
lemma joinCard (U:Sel r) (V:Sel N) :
  (joinF U V).card=U.card+V.card:=by rw [joinF,card_map,card_disjSum]
lemma joinSub {U U':Sel r} {V V':Sel N} :
  joinF U V⊆joinF U' V'↔U⊆U'∧V⊆V':=by
 constructor
 ·intro h
  exact ⟨fun i hi=>(leftMem _ _ _).mp (h ((leftMem _ _ _).mpr hi)),
   fun i hi=>(rightMem _ _ _).mp (h ((rightMem _ _ _).mpr hi))⟩
 ·rintro ⟨h₁,h₂⟩ i
  induction i using Fin.addCases with
  | left i=>rw [leftMem,leftMem];exact fun hi=>h₁ hi
  | right i=>rw [rightMem,rightMem];exact fun hi=>h₂ hi
lemma stripeStep (N a b:ℕ):bits (a+b+N) a b =
  joinF (bits (a+b) a b) (bits N a b):=by
 ext i
 induction i using Fin.addCases with
 | left i=>rw [leftMem]; simp [bits]
 | right i =>
  rw [rightMem]
  simp only [bits,mem_filter,mem_univ,true_and,Fin.val_natAdd]
  rw [Nat.add_mod_left]
lemma bitCard (a b:ℕ):(bits (a+b) a b).card=b:=by
 calc
  _=∑i:Fin (a+b),if a≤ i.val then (1:ℕ) else 0:=by
   rw [bits,Finset.sum_boole,Nat.cast_id]
   congr 1
   ext i
   rw [mem_filter,mem_filter,Nat.mod_eq_of_lt i.isLt]
  _=b:=by
   rw [Fin.sum_univ_eq_sum_range (fun i=>if a≤ i then (1:ℕ) else 0),sum_boole]
   have e:(range (a+b)).filter (fun i=>a≤ i)=Ico a (a+b):=by
    ext i; simp [and_comm]
   rw [e,Nat.card_Ico]
   simp
lemma len (n a b:ℕ):(bits (n*(a+b)) a b).card=n*b:=by
 induction n with
 | zero=>simp [bits]
 | succ n ih =>
  rw [Nat.succ_mul,add_comm (n*(a+b)),stripeStep,joinCard,bitCard,ih,Nat.succ_mul,add_comm]
lemma front (U:Sel r) (V:Sel N) (i:Fin r) :
  ((joinF U V).filter (fun x=>i.castAdd N≤ x)).card =
   (U.filter (fun x=>i≤ x)).card+V.card:=by
 rw [← joinCard]
 congr 1
 ext x
 induction x using Fin.addCases with
 | left x=>simp only [mem_filter,leftMem,Fin.le_def,Fin.val_castAdd]
 | right x =>
  rw [mem_filter,rightMem,rightMem,and_iff_left_iff_imp]
  intro _
  simp only [Fin.le_def,Fin.val_castAdd,Fin.val_natAdd]
  omega
lemma back (U:Sel r) (V:Sel N) (i:Fin N) :
  ((joinF U V).filter (fun x=>i.natAdd r≤ x)).card =
   (V.filter (fun x=>i≤ x)).card:=by
 have e:(joinF U V).filter (fun x=>i.natAdd r≤ x) =
   joinF (∅:Sel r) (V.filter (fun x=>i≤ x)):=by
  ext x
  induction x using Fin.addCases with
  | left x =>
   simp only [mem_filter,leftMem,notMem_empty,iff_false,Fin.le_def,
    Fin.val_castAdd,Fin.val_natAdd]
   omega
  | right x=>simp only [mem_filter,rightMem,Fin.natAdd_le_natAdd_iff]
 rw [e,joinCard,card_empty,zero_add]
lemma freeJoin (ha:0< a) (U:Sel (a+b)) (V:Sel N) :
  (blocks (a+b+N) a b).indep (joinF U V) ↔
  (blocks N a b).indep V∧U.card+V.card≤ b+(bits N a b).card:=by
 change (∀ i:Fin (a+b+N),((joinF U V).filter (fun x=>i≤ x)).card ≤
  ((bits (a+b+N) a b).filter (fun x=>i≤ x)).card)↔_
 rw [stripeStep]
 constructor
 ·intro h
  constructor
  ·intro i
   have e:=h (i.natAdd (a+b))
   rw [back,back] at e
   exact e
  ·have e:=h ⟨0,by omega⟩
   simpa only [Fin.le_def,Nat.zero_le,filter_true,joinCard,bitCard] using e
 ·rintro ⟨h,c⟩ i
  induction i using Fin.addCases with
  | right i =>
   rw [back,back]
   exact h i
  | left i =>
   rw [front,front]
   by_cases hi:i.val< a
   ·have keep:(bits (a+b) a b).filter (fun x=>i≤ x)=bits (a+b) a b:=by
     apply filter_true_of_mem
     intro x hx
     have hax:=(mem_filter.mp hx).2
     rw [Nat.mod_eq_of_lt x.isLt] at hax
     exact hi.le.trans hax
    rw [keep,bitCard]
    exact (Nat.add_le_add_right (card_filter_le _ _) _).trans c
   ·have sub:U.filter (fun x=>i≤ x) ⊆
      (bits (a+b) a b).filter (fun x=>i≤ x):=by
     intro x hx
     have hix:=(mem_filter.mp hx).2
     refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hix⟩
     rw [Nat.mod_eq_of_lt x.isLt]
     exact (Nat.le_of_not_gt hi).trans hix
    have hv:V.card≤(bits N a b).card:=
     (rkLe (blocks N a b) (subset_univ _) h).trans (rkAll N a b).le
    exact Nat.add_le_add (card_le_card sub) hv
lemma rankB (ha:0< a) (U:Sel (a+b)) (V:Sel N) :
  matroidRankFun (blocks (a+b+N) a b) (joinF U V) =
   min (U.card+matroidRankFun (blocks N a b) V) (b+(bits N a b).card):=by
 apply le_antisymm
 ·obtain ⟨I,sub,hI,e⟩:=realizeRank (blocks (a+b+N) a b) (joinF U V)
  obtain ⟨⟨u,v⟩,h⟩:=(splitF (a+b) N).surjective I
  change joinF u v=I at h
  subst I
  rw [← e,joinCard]
  rw [joinSub] at sub
  rw [freeJoin ha] at hI
  exact le_min (Nat.add_le_add (card_le_card sub.1) (rkLe _ sub.2 hI.1)) hI.2
 ·obtain ⟨v,sub,hv,e⟩:=realizeRank (blocks N a b) V
  have h:v.card≤(bits N a b).card:=
   (rkLe (blocks N a b) (subset_univ _) hv).trans (rkAll N a b).le
  let c:=min (U.card+v.card) (b+(bits N a b).card)
  obtain ⟨u,hu,l⟩:=exists_subset_card_eq (show c-v.card≤U.card by unfold c;omega)
  have hc:u.card+v.card=c:=by unfold c at *;omega
  rw [← e,show min (U.card+v.card) (b+(bits N a b).card)=(joinF u v).card from
   (joinCard u v).trans hc |>.symm]
  exact rkLe _ (joinSub.mpr ⟨hu,sub⟩) ((freeJoin ha _ _).mpr
   ⟨hv,hc.le.trans (min_le_right _ _)⟩)
lemma insertL (U:Sel r) (V:Sel N) (i:Fin r) :
  insert (i.castAdd N) (joinF U V)=joinF (insert i U) V:=by
 ext j
 induction j using Fin.addCases with
 | left j=>simp [leftMem]
 | right j =>
  have ne:j.natAdd r≠i.castAdd N:=by
   intro h
   have e:=congrArg Fin.val h
   simp only [Fin.val_natAdd,Fin.val_castAdd] at e
   omega
  simp [ne,rightMem]
lemma insertR (U:Sel r) (V:Sel N) (i:Fin N) :
  insert (i.natAdd r) (joinF U V)=joinF U (insert i V):=by
 ext j
 induction j using Fin.addCases with
 | left j =>
  have ne:j.castAdd N≠i.natAdd r:=by
   intro h
   have e:=congrArg Fin.val h
   simp only [Fin.val_natAdd,Fin.val_castAdd] at e
   omega
  simp [ne,leftMem]
 | right j=>simp [rightMem]
lemma joinFlat (ha:0< a) (U:Sel (a+b)) (V:Sel N) :
  (isFlat (blocks (a+b+N) a b) (joinF U V) ∧
   matroidRankFun (blocks (a+b+N) a b) (joinF U V)< matroidRank (blocks (a+b+N) a b)) ↔
  isFlat (blocks N a b) V∧U.card+matroidRankFun (blocks N a b) V< b+(bits N a b).card:=by
 rw [rankB ha,rkAll,stripeStep,joinCard,bitCard]
 constructor
 ·rintro ⟨f,d⟩
  refine ⟨?_,by omega⟩
  intro i hi
  have h:=f (i.natAdd (a+b)) (by rwa [rightMem])
  rw [insertR,rankB ha,rankB ha] at h
  omega
 ·rintro ⟨f,d⟩
  refine ⟨?_,by omega⟩
  intro i hi
  induction i using Fin.addCases with
  | left i =>
   rw [leftMem] at hi
   rw [insertL,rankB ha,rankB ha,card_insert_of_notMem hi]
   omega
  | right i =>
   rw [rightMem] at hi
   rw [insertR,rankB ha,rankB ha]
   have:=f i hi
   omega
def delta (a b n:ℕ) (T:Finset (Fin (n*(a+b)))):ℤ:=
 (↑(n*b):ℤ)-T.card
def d13 (b:ℕ) (U:Sel r):ℤ:=(b:ℤ)-U.card
abbrev RatS:=ℚ
abbrev Op:=Module.End RatS (ℕ→RatS)
noncomputable def stay (i:ℤ):Op where
 toFun g z:=if 0<(z:ℤ)+i then g ((z:ℤ)+i).toNat else 0
 map_add' g h:=by funext z; simp only [Pi.add_apply];split <;> simp
 map_smul' c g:=by funext z; simp only [Pi.smul_apply];split <;> simp
noncomputable def rise (i:ℤ):Op:=if 0< i then stay i else 0
lemma stayPair (i j:ℤ) (h:0< i ∨ j≤0):stay i*stay j=stay (i+j):=by
 apply LinearMap.ext
 intro g
 funext z
 rw [mul_apply_eq_comp]
 by_cases hi:0<(z:ℤ)+i
 ·have e:((((z:ℤ)+i).toNat:ℕ):ℤ)+j=z+(i+j):=by omega
  simp only [stay,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_left hi,e]
 ·have e:¬0<(z:ℤ)+(i+j):=by omega
  simp only [stay,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_right hi,ite_eq_right e]
lemma stayIdentity (i j:ℤ) :
  rise i*stay j+stay j*stay i=stay j*rise i+stay (i+j):=by
 by_cases h:0< i
 ·rw [rise,ite_eq_left h,stayPair i j (Or.inl h),add_comm]
 ·rw [rise,ite_eq_right h,zero_mul,mul_zero,zero_add,zero_add,
   stayPair j i (Or.inr (le_of_not_gt h)),add_comm]
variable (x:ℚ)
lemma weightedIdentity (i j:ℤ) (u v:ℕ) :
  (x ^ u • rise i)*(x ^ v • stay j) +
   (x ^ v • stay j)*(x ^ u • stay i) =
  (x ^ v • stay j)*(x ^ u • rise i) +
   x^(u+v) • stay (i+j):=by
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul,← pow_add,show v+u=u+v by omega]
 rw [← smul_add,← smul_add,stayIdentity]
noncomputable def ops (a b n:ℕ) (f:ℤ→Op):Op:=
 if n=0 then 1 else ∑T:Finset (Fin (n*(a+b))),
  x^T.card • f (delta a b n T)
noncomputable def P20 (a b:ℕ):Op:=
 ∑U:Sel (a+b),x^U.card • stay (d13 b U)
noncomputable def U20 (a b n:ℕ):=ops x a b n rise
noncomputable def W20 (a b n:ℕ):=ops x a b n stay
lemma pool (a b n:ℕ) :
  W20 x a b (n+1)=∑U:Sel (a+b),∑V:Finset (Fin (n*(a+b))),
   x^(V.card+U.card) • stay (delta a b n V+d13 b U):=by
 rw [W20,ops,ite_eq_right (Nat.succ_ne_zero _)]
 unfold delta d13
 rw [Nat.succ_mul n (a+b),add_comm (n*(a+b)),
  ← Equiv.sum_comp (splitF (a+b) (n*(a+b))),Fintype.sum_prod_type]
 apply sum_congr rfl
 intro U _
 apply sum_congr rfl
 intro V _
 change x^(joinF U V).card •
  stay ((↑((n+1)*b):ℤ)-(joinF U V).card)=_
 rw [joinCard,Nat.succ_mul,Nat.cast_add,Nat.cast_add,add_comm U.card V.card]
 congr 2
 omega
lemma mix (a b n:ℕ) :
  U20 x a b n*P20 x a b+P20 x a b*W20 x a b n =
  P20 x a b*U20 x a b n+W20 x a b (n+1):=by
 by_cases hn:n=0
 ·subst n
  have h:W20 x a b 1=P20 x a b:=by
   rw [W20,ops,ite_eq_right (one_ne_zero:(1:ℕ)≠0)]
   unfold delta
   rw [one_mul (a+b),one_mul b]
   rfl
  rw [show 0+1=1 by rfl,h]
  simp [U20,W20,ops]
 rw [U20,W20,ops,ops,ite_eq_right hn,ite_eq_right hn,
  pool,P20,mul_sum,sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib]
 apply sum_congr rfl
 intro U _
 rw [sum_mul,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
 exact sum_congr rfl (fun V _=>weightedIdentity x _ _ _ _)
lemma atOrigin (a b n:ℕ) (g:ℕ→RatS):W20 x a b n g 0=U20 x a b n g 0:=by
 unfold W20 U20 ops
 split
 ·rfl
 simp only [LinearMap.sum_apply,Finset.sum_apply,LinearMap.smul_apply,Pi.smul_apply]
 apply sum_congr rfl
 intro T _
 unfold rise
 split
 ·rfl
 ·rename_i h
  simp [stay,h]
def freq (l:List ℚ):ℚ:=l.foldr (fun u v=>1+u*v) 1
lemma subsetWeight (u:ℚ) (A:Sel N) :
  (∑B∈A.powerset,u^B.card)=(1+u)^A.card:=by
 simpa using (Finset.prod_one_add (f:=fun _=>u) A).symm
lemma underNet {M:FM N} {F A:Sel N} :
  F∈under (net M) A↔isFlat M F∧F⊆A:=by
 simp [under,net,flatsFinset]
lemma tagUniform (l:List ℚ) {A:Sel N} (h:A.card< k) :
  tags (net (um k N)) l A=(freq l)^A.card:=by
 induction l generalizing A with
 | nil=>simp [tags,freq]
 | cons u l ih =>
  have e:under (net (um k N)) A=A.powerset:=by
   ext B
   rw [underNet,mem_powerset]
   refine and_iff_right_of_imp fun sub i hi=>?_
   rw [rkU,rkU,card_insert_of_notMem hi]
   have:=card_le_card sub
   omega
  rw [tags,e,show freq (u::l)=1+u*freq l from rfl,← subsetWeight]
  apply sum_congr rfl
  intro B hb
  have g:=(card_le_card (mem_powerset.mp hb)).trans_lt h
  change u ^ matroidRankFun _ B*_=_
  rw [rkU,min_eq_left g.le,ih g,mul_pow]
lemma tagBlock (ha:0< a) (l:List ℚ) {U:Sel (a+b)} {V:Sel N}
  (h:U.card+matroidRankFun (blocks N a b) V< b+(bits N a b).card) :
  tags (net (blocks (a+b+N) a b)) l (joinF U V) =
   freq l ^ U.card*tags (net (blocks N a b)) l V:=by
 induction l generalizing U V with
 | nil=>simp [tags,freq]
 | cons u l ih =>
  let M:=blocks (a+b+N) a b
  let T:=blocks N a b
  have small {A:Sel (a+b)} {B:Sel N} (l:A⊆U) (r:B⊆V) :
    A.card+matroidRankFun T B< b+(bits N a b).card:=
   (Nat.add_le_add (card_le_card l) (rkMono T r)).trans_lt h
  have mem (A:Sel (a+b)) (B:Sel N) :
    joinF A B∈under (net M) (joinF U V) ↔
     (A,B)∈U.powerset×ˢunder (net T) V:=by
   rw [underNet,joinSub,mem_product,mem_powerset,underNet]
   refine ⟨fun ⟨f,l,r⟩=>⟨l,?_,r⟩,
    fun ⟨l,f,r⟩=>⟨((joinFlat ha A B).mpr ⟨f,small l r⟩).1,l,r⟩⟩
   have e:matroidRankFun M (joinF A B)< matroidRank M:=by
    unfold M
    rw [rankB ha,rkAll,stripeStep,joinCard,bitCard]
    exact (min_le_left _ _).trans_lt (small l r)
   exact ((joinFlat ha A B).mp ⟨f,e⟩).1
  rw [tags,tags,show freq (u::l)=1+u*freq l from rfl,← subsetWeight,
   sum_mul_sum,← sum_product' ]
  symm
  apply sum_bij (fun p _=>joinF p.1 p.2)
  ·rintro ⟨A,B⟩ h;exact (mem A B).mpr h
  ·intro p _ q _ e;exact (splitF _ _).injective e
  ·intro F hf
   obtain ⟨⟨A,B⟩,e⟩:=(splitF (a+b) N).surjective F
   change joinF A B=F at e
   subst F
   exact ⟨(A,B),(mem _ _).mp hf,rfl⟩
  ·rintro ⟨A,B⟩ hp
   obtain ⟨g,r⟩:=mem_product.mp hp
   have s:=small (mem_powerset.mp g) (underNet.mp r).2
   change (u*freq l)^A.card*(u^matroidRankFun T B*_) =
    u^matroidRankFun M (joinF A B)*_
   rw [ih s,rankB ha,min_eq_left s.le,pow_add,mul_pow]
   unfold T
   ring
noncomputable def value (M:FM N) (l:List ℚ) (u:ℚ):(ℕ→ℚ) →ₗ[ℚ] ℚ where
 toFun g:=∑F∈flatsFinset M,u^rk M F*tags (net M) l F*g (co M univ F)
 map_add' f g:=by simp [mul_add,sum_add_distrib]
 map_smul' x g:=by simp [mul_sum,mul_left_comm]
noncomputable def total (M:FM N) (l:List ℚ):=tags (net M) l univ
lemma valOne (M:FM N) (l:List ℚ) (u:ℚ) :
  value M l u 1=total M (u::l):=by
 have h:under (net M) univ=flatsFinset M:=by
  ext F
  change F∈under (net M) (univ:Sel N)↔F∈flatsFinset M
  rw [underNet]
  simp [flatsFinset]
 rw [total,tags,h]
 simp [value,net]
lemma valSplit (M:FM N) (l:List ℚ) (u:ℚ) (g:ℕ→ℚ) :
  value M l u g =
  u^matroidRank M*total M l*g 0 +
   ∑F,if isFlat M F∧matroidRankFun M F< matroidRank M then
    u^matroidRankFun M F*tags (net M) l F*g (co M univ F) else 0:=by
 change (∑F∈flatsFinset M,u^rk M F*tags (net M) l F*g (co M univ F))=_
 rw [flatsFinset,sum_filter]
 conv_rhs =>
  lhs
  rw [← sum_ite_eq_of_mem' univ (univ:Sel N)
   (fun _=>u^matroidRank M*total M l*g 0) (mem_univ _)]
 rw [← sum_add_distrib]
 apply sum_congr rfl
 intro F _
 by_cases e:F=univ
 ·subst F
  have h:isFlat M univ:=by intro i hi; exact (hi (mem_univ _)).elim
  simp [h,total,co,rk,matroidRank]
 by_cases h:isFlat M F
 ·have lt:matroidRankFun M F< matroidRank M:=by
   obtain ⟨i,_,hi⟩:=exists_of_ssubset (ssubset_univ_iff.mpr e)
   exact (h i hi).trans_le (rkTop M _)
  simp [h,e,lt,rk]
 ·simp [h,e]
lemma blockValue (ha:0< a) (l:List ℚ) (u:ℚ) (g:ℕ→ℚ)
  (U:Sel (a+b)) (V:Sel N) :
  let M:=blocks (a+b+N) a b
  let T:=blocks N a b
  (if isFlat M (joinF U V)∧matroidRankFun M (joinF U V)< matroidRank M then
   u^matroidRankFun M (joinF U V)*tags (net M) l (joinF U V)*g (co M univ (joinF U V))
   else 0) =
  if isFlat T V then u^rk T V*tags (net T) l V *
   (((u*freq l)^U.card • stay (d13 b U)) g (co T univ V)) else 0:=by
 dsimp only
 simp only [joinFlat ha,co,rk]
 let c:=(bits N a b).card
 let d:=matroidRankFun (blocks N a b) V
 have hd:d≤ c:=(rkTop (blocks N a b) V).trans (rkAll N a b).le
 rw [← matroidRank,← matroidRank,rkAll,rkAll,stripeStep,joinCard,bitCard,rankB ha]
 by_cases f:isFlat (blocks N a b) V
 ·simp only [f,true_and,ite_true,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,stay,
   LinearMap.coe_mk,AddHom.coe_mk]
  by_cases h:U.card+d< b+c
  ·have e:0<(↑(c-d):ℤ)+d13 b U:=by unfold d13;omega
   rw [ite_eq_left h,ite_eq_left e,min_eq_left h.le,tagBlock ha l h]
   rw [show ((↑(c-d):ℤ)+d13 b U).toNat=b+c-(U.card+d) by unfold d13;omega,pow_add,mul_pow]
   unfold c d
   ring
  ·have e:¬0<(↑(c-d):ℤ)+d13 b U:=by unfold d13;omega
   rw [ite_eq_right h,ite_eq_right e,mul_zero,mul_zero]
 ·simp [f]
noncomputable def cTag (a b:ℕ) (l:List ℚ) (n:ℕ):=total (cm n a b) l
noncomputable def uTag (a b:ℕ) (l:List ℚ) (n:ℕ):=
 total (um (n*b) (n*(a+b))) l
lemma cNext (ha:0< a) (b n:ℕ) (l:List ℚ) (u:ℚ) (g:ℕ→ℚ) :
  value (cm (n+1) a b) l u g =
  u^((n+1)*b)*cTag a b l (n+1)*g 0 +
  value (cm n a b) l u (P20 (u*freq l) a b g):=by
 have e (j:ℕ):matroidRank (cm j a b)=j*b:=
  (rkAll _ _ _).trans (len _ _ _)
 rw [valSplit]
 congr 1
 ·rw [e];rfl
 rw [show cm (n+1) a b=blocks ((n+1)*(a+b)) a b from rfl,
  show cm n a b=blocks (n*(a+b)) a b from rfl]
 rw [Nat.succ_mul n (a+b),add_comm (n*(a+b)),← Equiv.sum_comp (splitF (a+b) (n*(a+b))),
  Fintype.sum_prod_type,sum_comm]
 simp only [value,LinearMap.coe_mk,AddHom.coe_mk,flatsFinset,sum_filter]
 apply sum_congr rfl
 intro V _
 have h (U:Sel (a+b)):=blockValue ha l u g U V
 simp_rw [show∀U V,splitF (a+b) (n*(a+b)) (U,V)=joinF U V from fun _ _=>rfl]
 dsimp only at h
 simp_rw [h]
 by_cases hf:isFlat (blocks (n*(a+b)) a b) V
 ·simp only [hf,ite_true,P20,LinearMap.sum_apply,Finset.sum_apply,mul_sum]
 ·simp [hf]
def lawful (f g:ℕ→ℚ) :=∀n:ℕ,(n:ℚ)*f n=∑i∈Icc 1 n,g i*f (n-i)
lemma buildRec (x:ℚ) (a b:ℕ)
  (v:ℕ→(ℕ→ℚ) →ₗ[ℚ] ℚ) (K L:ℕ→ℚ)
  (base:∀ g,v 0 g=K 0*g 0) (law:lawful K L)
  (step:∀ n g,v (n+1) g=K (n+1)*g 0+v n (P20 x a b g)) (n:ℕ) (g:ℕ→ℚ) :
  (n:ℚ)*v n g=∑i∈Icc 1 n,(v (n-i) (U20 x a b i g)+L i*v (n-i) g):=by
 let P:=P20 x a b
 let U:=U20 x a b
 let W:=W20 x a b
 induction n generalizing g with
 | zero=>simp
 | succ n ih =>
  let T (i:ℕ):=v (n+1-i) (W i g)
  have h1:W 1=P:=by
   unfold W P W20 P20
   rw [ops,ite_eq_right (one_ne_zero:(1:ℕ)≠0)]
   unfold delta
   rw [one_mul (a+b),one_mul b]
   rfl
  have loc (i:ℕ) (hi:i∈Icc 1 n) :
    v (n-i) (U i (P g))+L i*v (n-i) (P g) =
     v (n+1-i) (U i g)+L i*v (n+1-i) g +
     (T (i+1)-T i)-L i*K (n+1-i)*g 0:=by
   have h:U i (P g)+P (W i g)=P (U i g)+W (i+1) g:=
    congrArg (fun q:Op=>q g) (mix x a b i)
   have e:=congrArg (fun z=>v (n-i) z) h
   simp only [map_add] at e
   have l:=(mem_Icc.mp hi).2
   unfold T
   rw [Nat.succ_sub_succ_eq_sub,show n+1-i=n-i+1 by omega,step,step,step]
   have same:W i g 0=U i g 0:=atOrigin x a b i g
   rw [same]
   unfold U W P at *
   linarith only [e]
  have tel:(∑i∈Icc 1 n,(T (i+1)-T i))=T (n+1)-T 1:=by
   rw [← Finset.Ico_add_one_right_eq_Icc,sum_Ico_sub _ (by omega)]
  have recur:=ih (P g)
  rw [sum_congr rfl loc,sum_sub_distrib,sum_add_distrib,
   tel,← sum_mul] at recur
  have kt:=law (n+1)
  rw [sum_Icc_succ_top (by omega:1≤ n+1),Nat.sub_self] at kt ⊢
  have last:T (n+1)=v 0 (U (n+1) g):=by
   unfold T W U
   rw [Nat.sub_self,base,base,atOrigin]
  rw [last,show T 1=v n (P g) by unfold T; rw [Nat.add_sub_cancel,h1]] at recur
  rw [step,base g]
  push_cast at kt ⊢
  unfold P U at recur
  linear_combination recur+g 0*kt
lemma uniformFlatTop {k N:ℕ} (hk:k≤N) (A:Sel N) :
  (isFlat (um k N) A∧matroidRankFun (um k N) A <
   matroidRank (um k N))↔A.card< k:=by
 rw [rkU,matroidRank,rkU,card_univ,Fintype.card_fin,min_eq_right hk]
 refine ⟨fun h=>by omega,fun h=>⟨?_,by omega⟩⟩
 intro i hi
 rw [rkU,rkU,card_insert_of_notMem hi]
 omega
lemma freeValue (a b:ℕ) (l:List ℚ) (u:ℚ) (i:ℕ) (hi:0< i) :
  U20 (u*freq l) a b i 1 =
   (uTag a b (u::l) i-u^(i*b)*uTag a b l i) • (1:ℕ→ℚ):=by
 have h:i*b≤ i*(a+b):=Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
 have hr:matroidRank (um (i*b) (i*(a+b)))=i*b:=by
  rw [matroidRank,rkU,card_univ,Fintype.card_fin,min_eq_right h]
 funext z
 rw [uTag,← valOne,valSplit]
 simp only [uniformFlatTop h]
 rw [hr,Pi.one_apply,mul_one,uTag,add_sub_cancel_left,
  Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,U20,ops,ite_eq_right hi.ne']
 simp only [LinearMap.sum_apply,Finset.sum_apply,LinearMap.smul_apply,Pi.smul_apply,
  smul_eq_mul,Pi.one_apply,mul_one]
 apply sum_congr rfl
 intro T _
 by_cases e:T.card< i*b
 ·have p:0< delta a b i T:=by unfold delta;omega
  have t:0<(z:ℤ)+delta a b i T:=by omega
  simp [e,rise,p,stay,t,rkU,min_eq_left e.le,tagUniform l e,mul_pow]
 ·have p:¬0< delta a b i T:=by unfold delta;omega
  simp [e,rise,p]
lemma chainRec (ha:0< a) (b:ℕ) (l:List ℚ) :
  lawful (cTag a b l) (uTag a b l):=by
 induction l with
 | nil =>
  intro n
  simp [cTag,uTag,total,tags,Nat.card_Icc]
 | cons u l ih =>
  let K (n:ℕ):=u^(n*b)*cTag a b l n
  let L (n:ℕ):=u^(n*b)*uTag a b l n
  let v (n:ℕ):=value (cm n a b) l u
  have step:lawful K L:=by
   intro n
   unfold K L
   rw [mul_left_comm,ih n,mul_sum]
   apply sum_congr rfl
   intro i hi
   have le:=(mem_Icc.mp hi).2
   rw [show n*b=i*b+(n-i)*b by rw [← add_mul,Nat.add_sub_of_le le],pow_add]
   ring
  have base (g):v 0 g=K 0*g 0:=by
   unfold v K cTag
   rw [valSplit]
   have e:matroidRank (cm 0 a b)=0*b:=(rkAll _ _ _).trans (len _ _ _)
   simp [e]
  intro n
  have e:=buildRec (u*freq l) a b v K L base step (fun j g=>cNext ha b j l u g) n 1
  unfold v at e
  rw [valOne] at e
  apply e.trans
  apply sum_congr rfl
  intro i hi
  rw [freeValue _ _ _ _ _ (mem_Icc.mp hi).1,map_smul,smul_eq_mul,valOne]
  unfold L cTag
  ring
-- The partition weights satisfy the same recurrence,obtained by
-- marking a part and removing one copy of it.
lemma sumParts {n:ℕ} (p:Nat.Partition n) :
  ∑i∈Icc 1 n,p.parts.count i*i=n:=by
 have sub:p.parts.toFinset⊆Icc 1 n:=by
  intro i hi
  have h:=Multiset.mem_toFinset.mp hi
  exact mem_Icc.mpr ⟨p.parts_pos h,Nat.Partition.le_of_mem_parts h⟩
 calc
  _=∑i∈p.parts.toFinset,p.parts.count i*i:=by
   symm
   apply sum_subset sub
   intro i _ hi
   rw [Multiset.count_eq_zero_of_notMem (fun h=>hi (Multiset.mem_toFinset.mpr h)),zero_mul]
  _=p.parts.sum:=by rw [sum_multiset_count];simp
  _=n:=p.parts_sum
lemma centralPos {n:ℕ} (p:Nat.Partition n):0< zLambda p:=by
 apply Finset.prod_pos
 intro i hi
 exact Nat.mul_pos (pow_pos (mem_Icc.mp hi).1 _) (Nat.factorial_pos _)
lemma zCons {n i:ℕ} (hi:i∈Icc 1 n)
  {p:Nat.Partition n} {q:Nat.Partition (n-i)} (he:p.parts=i ::ₘ q.parts) :
  zLambda p=zLambda q*(p.parts.count i*i):=by
 let f (s:Multiset ℕ) (j:ℕ):=j^(s.count j)*Nat.factorial (s.count j)
 have eq:zLambda q=∏ j∈Icc 1 n,f q.parts j:=by
  apply Finset.prod_subset
  ·intro j hj
   simp only [mem_Icc] at hj ⊢
   omega
  ·intro j hj hn
   have h:j∉q.parts:=fun hmem=>hn (mem_Icc.mpr
    ⟨q.parts_pos hmem,Nat.Partition.le_of_mem_parts hmem⟩)
   simp [Multiset.count_eq_zero_of_notMem h]
 have rest:(∏ j∈(Icc 1 n).erase i,f p.parts j) =
   ∏ j∈(Icc 1 n).erase i,f q.parts j:=by
  apply prod_congr rfl
  intro j hj
  unfold f
  rw [he,Multiset.count_cons_of_ne (mem_erase.mp hj).1]
 change (∏ j∈Icc 1 n,f p.parts j)=_
 rw [eq,← prod_erase_mul _ (f p.parts) hi,← prod_erase_mul _ (f q.parts) hi,rest]
 rw [mul_assoc]
 congr 1
 unfold f
 rw [he,Multiset.count_cons_self,pow_succ,Nat.factorial_succ]
 ring
variable {R13:Type} [CommRing R13]
noncomputable def term (c:ℚ →+* R13) (U:ℕ→R13) {n:ℕ} (p:Nat.Partition n):=
 c ((1:ℚ) / (zLambda p:ℚ))*(p.parts.map U).prod
noncomputable def parts (c:ℚ →+* R13) (U:ℕ→R13) (n:ℕ):=
 ∑p:Nat.Partition n,term c U p
lemma marked (c:ℚ →+* R13) (U:ℕ→R13) {n i:ℕ} (hi:i∈Icc 1 n)
  {p:Nat.Partition n} {q:Nat.Partition (n-i)} (he:p.parts=i ::ₘ q.parts) :
  ((p.parts.count i*i:ℕ):R13)*term c U p=U i*term c U q:=by
 have hn:0< p.parts.count i*i:=Nat.mul_pos (by rw [he]; simp) (mem_Icc.mp hi).1
 have hp:(zLambda q:ℚ)≠0:=by exact_mod_cast (centralPos q).ne'
 have hc:((p.parts.count i*i:ℕ):ℚ)≠0:=by exact_mod_cast hn.ne'
 have e:((p.parts.count i*i:ℕ):ℚ)*(1/(zLambda p:ℚ))=1/(zLambda q:ℚ):=by
  rw [zCons hi he,Nat.cast_mul (zLambda q)]
  field_simp
 have ee:=congrArg c e
 rw [map_mul,map_natCast] at ee
 unfold term
 rw [← mul_assoc,ee,he,Multiset.map_cons,Multiset.prod_cons]
 ring
lemma partRecurrence (c:ℚ →+* R13) (U:ℕ→R13) (n:ℕ) :
  (n:R13)*parts c U n =
   ∑i∈Icc 1 n,U i*parts c U (n-i):=by
 have mark (p:Nat.Partition n) :
   (n:R13)*term c U p =
   ∑i∈Icc 1 n,((p.parts.count i*i:ℕ):R13)*term c U p:=by
  rw [← sum_mul,← Nat.cast_sum,sumParts]
 unfold parts
 rw [mul_sum]
 simp_rw [mark]
 rw [sum_comm]
 apply sum_congr rfl
 intro i hi
 let W (p:Nat.Partition n):=((p.parts.count i*i:ℕ):R13)*term c U p
 let e:=Nat.Partition.partitionWithPartEquiv (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
 calc
  _=∑p∈univ.filter (fun p:Nat.Partition n=>i∈p.parts),W p:=by
   symm
   apply Finset.sum_subset (filter_subset _ _)
   intro p _ hn
   have hp:i∉p.parts:=fun h=>hn (mem_filter.mpr ⟨mem_univ _,h⟩)
   simp [W,Multiset.count_eq_zero_of_notMem hp]
  _=∑p:{p:Nat.Partition n // i∈p.parts},W p.val:=
   Finset.sum_subtype _ (fun p=>by simp) W
  _=_:=by
   rw [mul_sum]
   exact Fintype.sum_equiv e _ _ fun p=>marked c U hi
    (by rw [show (e p).parts=_ from Nat.Partition.partitionWithPartEquiv_apply_parts
     (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 p,Multiset.cons_erase p.property])
lemma base15 (M:FM N) (h:∀ i,M.indep {i}):Starts (net M) ∅:=by
 have e:rk M ∅=0:=by simp [rk,matroidRankFun]
 refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,e,fun _ _=>empty_subset _⟩
 intro i _
 change rk M ∅<_
 rw [e,insert_empty_eq]
 exact Nat.zero_lt_of_lt (by decide:0<(1:ℕ)) |>.trans_le
  ((card_singleton _).symm.le.trans (rkLe M Subset.rfl (h i)))
lemma baseCat (a b n:ℕ) (hb:0< b):Starts (net (cm n a b)) ∅:=by
 apply base15
 intro i j
 have h:i.val< n*(a+b):=i.isLt
 have p:0< n*(a+b):=by omega
 let x:Fin (n*(a+b)):=⟨n*(a+b)-1,by omega⟩
 have v:x.val % (a+b)=a+b-1:=by
  cases n with
  | zero=>simp at p
  | succ m =>
   change ((m+1)*(a+b)-1)%(a+b)=_
   rw [Nat.succ_mul,Nat.add_sub_assoc (by omega),Nat.mul_comm m (a+b),Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
 apply (card_filter_le _ _).trans
 rw [card_singleton]
 exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [v];omega⟩,
  by change j.val≤ n*(a+b)-1;omega⟩⟩
abbrev Lab (n:ℕ):=Option (↥(Icc 1 n))
noncomputable abbrev fam (a b n:ℕ):Lab n→Net15
 | none=>net (cm n a b)
 | some i=>crossD (net (um (i.val*b) (i.val*(a+b))))
  (net (cm (n-i.val) a b))
def weight (n:ℕ):Lab n→ℚ
 | none=>n
 | some _=>-1
noncomputable def bot15 (a b n:ℕ):∀ i,(fam a b n i).I
 | none=>(∅:Finset (Fin (n*(a+b))))
 | some i=>((∅:Finset (Fin (i.val*(a+b)))),(∅:Finset (Fin ((n-i.val)*(a+b)))))
lemma labSum {R:Type} [CommRing R] {n:ℕ} (f:Lab n→R)
  (x:R) (u:ℕ→R) (h:f none=n*x) (e:∀ i,f (some i)=-u i.val) :
  (∑i,f i)=0↔(n:R)*x=∑i∈Icc 1 n,u i:=by
 rw [Fintype.sum_option,h]
 simp_rw [e]
 rw [sum_neg_distrib,← sub_eq_add_neg,sub_eq_zero]
 have eq:(∑i:↥(Icc 1 n),u i.val)=∑i∈Icc 1 n,u i:=
  (Finset.sum_subtype _ (fun i=>by rfl) u).symm
 rw [eq]
noncomputable def fLink (a b n:ℕ):∀ i,Links (fam a b n i)
 | none=>kM _
 | some i=>pairK (kM (um (i.val*b) (i.val*(a+b)))) (kM (cm (n-i.val) a b))
lemma famLink (a b n:ℕ) (i:Lab n):Link (fam a b n i) (fLink a b n i) (n*b):=by
 have h (j:ℕ):Link (net (cm j a b)) (kM _) (j*b):=
  ((rkAll (j*(a+b)) a b).trans (len j a b)) ▸ kMlink (cm j a b)
 cases i with
 | none=>exact h n
 | some i =>
  have eq:i.val*b+(n-i.val)*b=n*b:=by
   rw [← add_mul,Nat.add_sub_of_le (mem_Icc.mp i.property).2]
  have hr:matroidRank (um (i.val*b) (i.val*(a+b)))=i.val*b:=by
   rw [matroidRank,rkU,card_univ,Fintype.card_fin,min_eq_right
    (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))]
  have p:=kMlink (um (i.val*b) (i.val*(a+b)))
  rw [hr] at p
  exact eq ▸ linkedPair p (h _)
lemma famBal (ha:0< a) (b n:ℕ) :
  balanced15 univ (fam a b n) (weight n):=by
 intro l u
 let H (D:Net15):=∑i∈D.S,u^D.r i*tags D l i
 have top (D:Net15) (i:D.I) (h:∀ j,D.rel j i) :
   H D=tags D (u::l) i:=by
  rw [tags,under,filter_true_of_mem (fun j _=>h j)]
 apply (labSum (fun i=>weight n i*H (fam a b n i)) (cTag a b (u::l) n)
  (fun i=>uTag a b (u::l) i*cTag a b (u::l) (n-i)) ?_ ?_).mpr (chainRec ha b _ n)
 ·rw [top _ (univ:Finset (Fin (n*(a+b)))) (fun _=>subset_univ _)]
  rfl
 ·intro i
  let U:=net (um (i.val*b) (i.val*(a+b)))
  let V:=net (cm (n-i.val) a b)
  change (-1:ℚ)*H (crossD U V)=_
  rw [top (crossD U V) (univ,univ) (fun _=>⟨subset_univ _,subset_univ _⟩),tagPair,neg_one_mul]
  rfl
lemma famStart (a b n:ℕ) (hb:0< b) (i:Lab n) :
  Starts (fam a b n i) (bot15 a b n i):=by
 cases i with
 | none=>exact baseCat _ _ _ hb
 | some i =>
  have p:=base15 (um (i.val*b) (i.val*(a+b)))
   (fun j=>(card_singleton j).le.trans (Nat.mul_pos (mem_Icc.mp i.property).1 hb))
  have q:=baseCat a b (n-i.val) hb
  refine ⟨mem_product.mpr ⟨p.mem,q.mem⟩,?_,fun _ _=>⟨empty_subset _,empty_subset _⟩⟩
  exact (congrArg₂ Nat.add p.rank q.rank).trans rfl
noncomputable def ck (a b n:ℕ):=invKlPoly (cm n a b)
noncomputable def uk (a b n:ℕ):=invKlPoly (um (n*b) (n*(a+b)))
lemma qEmpty (M:FM N):(net M).p ∅=invKlPoly M:=by
 have h:rk M ∅=0:=by simp [rk,matroidRankFun]
 simp [net,h,invKlPoly]
lemma finalRec (ha:0< a) (hb:0< b) (n:ℕ) :
  (n:QP)*ck a b n=∑i∈Icc 1 n,uk a b i*ck a b (n-i):=by
 let F:=fam a b n
 let B:=bot15 a b n
 have h:=moveQ (fun i _=>famLink a b n i) (famBal ha b n)
  B (fun i _=>famStart a b n hb i)
 refine (labSum (fun i=>C (weight n i)*(F i).p (B i)) _ _ ?_ ?_).mp h
 ·change C (n:ℚ)*(net (cm n a b)).p ∅=_
  rw [map_natCast,qEmpty]
  rfl
 ·intro i
  change C (-1:ℚ)*((net (um (i.val*b) (i.val*(a+b)))).p ∅ *
   (net (cm (n-i.val) a b)).p ∅)=_
  rw [map_neg,map_one,neg_one_mul,qEmpty,qEmpty]
  rfl
lemma cycles (V U:ℕ→QP) (v0:V 0=1)
  (recV:∀ n:ℕ,(n:QP)*V n=∑i∈Icc 1 n,U i*V (n-i)) (n:ℕ) :
  V n=parts C U n:=by
 induction n using Nat.strong_induction_on with
 | ind n ih =>
  by_cases h:n=0
  ·subst n; simp [v0,parts,term,zLambda]
  apply mul_left_cancel₀ (show (n:QP)≠0 by exact_mod_cast h)
  rw [recV,partRecurrence]
  exact sum_congr rfl fun i hi=>by rw [ih (n-i) (by have:=mem_Icc.mp hi;omega)]
theorem prove_claim_17:Audit.A1640.claim_17:=by
 intro n a b _ ha hb
 apply cycles (ck a b) (uk a b) _ (fun m=>finalRec ha hb m) n
 have e:(∅:Finset (Fin (0*(a+b))))=univ:=by rw [zero_mul];exact Subsingleton.elim _ _
 rw [ck,invKlPoly,e]
 have h (m:ℕ):invKlPolyAux (cm 0 a b) univ univ m=1:=by cases m <;> simp [invKlPolyAux]
 exact h _

end Sub.S8458
