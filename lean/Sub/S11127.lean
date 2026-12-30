import Mathlib
import Audit.A7975

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11127

open Finset Filter Audit.A7975
open scoped Classical

variable {V W U A B : Vert} {G H : Dig} {k m n d e : ℕ} {p q : ℕ → ℕ} {C : Paint 2}

-- Concatenate two vertex-disjoint paths across a single arc.
theorem joinP15 (a : pathOn V G d p) (b : pathOn V G e q)
    (sep : ∀ i ≤ d, ∀ j ≤ e, p i ≠ q j) (edge : G (p d) (q 0)) :
    ∃ r, pathOn V G (d+1+e) r ∧ r 0 = p 0 ∧ r (d+1+e) = q e := by
  let r (i : ℕ) := if i ≤ d then p i else q (i-(d+1))
  have left (i) (h : i ≤ d) : r i = p i := ite_eq_left h
  have right (i) (h : d < i) : r i = q (i-(d+1)) := ite_eq_right (by omega)
  refine ⟨r,⟨?_,?_,?_⟩,left _ (by omega),by rw [right _ (by omega),Nat.add_sub_cancel_left]⟩
  · intro i hi
    rcases le_or_gt i d with h|h
    · rw [left _ h]; exact a.1 _ h
    rw [right _ h]; exact b.1 _ (by omega)
  · intro i j ij hj
    by_cases h : j ≤ d
    · rw [left _ (by omega),left _ h]
      exact a.2.1 _ _ ij h
    rw [right j (by omega)]
    rcases le_or_gt i d with hi|hi
    · rw [left _ hi]; exact sep _ hi _ (by omega)
    rw [right _ hi]; exact b.2.1 _ _ (by omega) (by omega)
  intro i hi
  rcases lt_trichotomy i d with h|rfl|h
  · rw [left _ h.le,left _ h]; exact a.2.2 _ h
  · rw [left _ le_rfl,right _ (by omega),Nat.sub_self]; exact edge
  rw [right _ h,right _ (by omega),show i+1-(d+1) = i-(d+1)+1 by omega]
  exact b.2.2 _ (by omega)

theorem enlargeP15 (a : pathOn U G d p) (sub : U ⊆ V) : pathOn V G d p :=
  ⟨fun i hi => sub (a.1 i hi),a.2⟩

def coreP15 (W : Vert) (H : Dig) (k : ℕ) (A : Vert) : Prop :=
  A ⊆ W ∧ 3*k ≤ A.card ∧ ∀ x ∈ A, ∃ U ⊆ A, 2*k ≤ U.card ∧
    ∀ y ∈ U, ∃ d ≥ k, ∃ p, pathOn W H d p ∧ p 0 = x ∧ p d = y

def redPairP15 (H : Dig) (k : ℕ) (A B : Vert) : Prop :=
  ∃ U ⊆ A, 2*k ≤ U.card ∧ ∀ x ∈ U, ∀ y ∈ B, ¬ H x y

variable {S T : ℕ → Vert}

theorem tailSetsP15 (sub : ∀ i ≤ n+1, S i ⊆ V)
    (dis : ∀ i j, i < j → j ≤ n+1 → Disjoint (S i) (S j)) :
    ∀ i ≤ n, S (i+1) ⊆ V \ S 0 := by
  intro i hi x hx
  exact mem_sdiff.mpr ⟨sub _ (by omega) hx,fun h =>
    disjoint_left.mp (dis 0 (i+1) (by omega) (by omega)) h hx⟩

theorem blueWalkP15 (hk : 1 ≤ k) (sub : ∀ i ≤ n, S i ⊆ V)
    (rich : ∀ i ≤ n, coreP15 (S i) H k (T i))
    (dis : ∀ i j, i < j → j ≤ n → Disjoint (S i) (S j))
    (blue : ∀ i < n, ¬ redPairP15 H k (T i) (T (i+1))) :
    ∀ x ∈ T 0, ∃ d ≥ k*(n+1), ∃ p, pathOn V H d p ∧ p 0 = x := by
  induction n generalizing V S T with
  | zero =>
    intro x hx
    obtain ⟨U,_,sz,good⟩ := (rich 0 le_rfl).2.2 x hx
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < U.card by omega)
    obtain ⟨d,large,p,a,start,_⟩ := good y hy
    exact ⟨d,by simpa using large,p,enlargeP15 a (sub 0 le_rfl),start⟩
  | succ n ih =>
    intro x hx
    obtain ⟨U,ut,sz,good⟩ := (rich 0 (by omega)).2.2 x hx
    have step : ∃ y ∈ U, ∃ z ∈ T 1, H y z := by
      by_contra! no
      exact blue 0 (by omega) ⟨U,ut,sz,no⟩
    obtain ⟨y,hy,z,hz,e⟩ := step
    obtain ⟨d,large,p,a,start,finish⟩ := good y hy
    obtain ⟨l,lb,q,b,first⟩ := ih (V:=V \ S 0) (S:=fun i => S (i+1)) (T:=fun i => T (i+1))
      (tailSetsP15 sub dis) (fun i hi => rich _ (by omega))
      (fun i j ij hj => dis _ _ (by omega) (by omega))
      (fun i hi => blue _ (by omega)) z hz
    have rest : V \ S 0 ⊆ V := sdiff_subset
    obtain ⟨r,c,fst,_⟩ := joinP15 (enlargeP15 a (sub 0 (by omega))) (enlargeP15 b rest)
      (fun i hi j hj => ne_of_mem_of_not_mem (a.1 i hi) (mem_sdiff.mp (b.1 j hj)).2)
      (by rw [finish,first];exact e)
    exact ⟨d+1+l,by rw [Nat.mul_succ k (n+1)];omega,r,c,fst.trans start⟩

-- Any consecutive run of 2b distinct vertices in an alternating path
-- contributes at least b vertices to each side, by keeping one per pair.
theorem lwPairs {m a b : ℕ} {p : ℕ → ℕ} {U : Vert}
    (bound : a+2*b ≤ m)
    (fresh : ∀ i j, i < j → j < m → p i ≠ p j)
    (pairs : ∀ i, i+1 < m → p i ∈ U ∨ p (i+1) ∈ U) :
    b ≤ (U ∩ ((Ico a (a+2*b)).image p)).card := by
  let ix := fun i => if p (a+2*i) ∈ U then a+2*i else a+2*i+1
  have ineq (i : ℕ) : a+2*i ≤ ix i ∧ ix i ≤ a+2*i+1 := by unfold ix; split <;> omega
  have ok (i) (h : i ∈ range b) : ix i < m := by
    have := mem_range.mp h
    have := ineq i
    omega
  refine (card_range b).symm.le.trans ?_
  apply card_le_card_of_injOn (fun i => p (ix i))
  · intro i hi
    have lt := mem_range.mp hi
    refine mem_inter.mpr ⟨?_,mem_image.mpr ⟨ix i,mem_Ico.mpr ?_,rfl⟩⟩
    · change p (ix i) ∈ U
      unfold ix
      split
      · assumption
      exact (pairs _ (by omega)).resolve_left (by assumption)
    have := ineq i
    omega
  intro i hi j hj e
  have := ineq i
  have := ineq j
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (fresh _ _ (by omega : ix i < ix j) (ok j hj) e)
  · exact h
  exact False.elim (fresh _ _ (by omega : ix j < ix i) (ok i hi) e.symm)

theorem lwSideBound {V S T Z : Vert} {J : Dig} {m : ℕ} {p : ℕ → ℕ}
    (st : SearchState V J S T m p)
    (hit : ∀ i, i+1 < m → p i ∈ Z ∨ p (i+1) ∈ Z) :
    (S ∩ Z).card + (T ∩ Z).card + m/2 ≤ Z.card := by
  let U := Z ∩ ((Ico 0 (0+2*(m/2))).image p)
  have lo : m/2 ≤ U.card := lwPairs (by omega) st.fresh hit
  have dis : Disjoint (S ∩ Z) (T ∩ Z) := st.sep.mono inter_subset_left inter_subset_left
  have more : Disjoint ((S ∩ Z) ∪ (T ∩ Z)) U := by
    rw [disjoint_right]
    intro u hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_inter.mp hu).2
    have lt := (mem_Ico.mp hj).2
    have s := st.inside j (by omega)
    simp [s.2.1,s.2.2]
  apply le_trans (Nat.add_le_add_left lo _)
  rw [← card_union_of_disjoint dis,← card_union_of_disjoint more]
  apply card_le_card
  exact union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_left

theorem lwSideSplit {X Y S : Vert} (d : Disjoint X Y) (s : S ⊆ X ∪ Y) :
    (S ∩ X).card + (S ∩ Y).card = S.card := by
  have h : Disjoint (S ∩ X) (S ∩ Y) := d.mono inter_subset_right inter_subset_right
  rw [← card_union_of_disjoint h,← inter_union_distrib_left,inter_eq_left.mpr s]

theorem lwAlternating {V X Y : Vert} {H G : Dig} {k r : ℕ}
    (xv : X ⊆ V) (yv : Y ⊆ V) (dis : Disjoint X Y) (ps : pseudo V G k)
    (hk : 1 ≤ k) (hr : k ≤ r) (xc : X.card = 32*r) (yc : Y.card = 32*r)
    (cross : ∀ x ∈ X, ∀ y ∈ Y, (G x y → H x y) ∧ (G y x → H y x)) :
    ∃ (d : ℕ) (p : ℕ → ℕ), pathOn (X ∪ Y) H d p ∧ H (p d) (p 0) ∧
      16*r ≤ (X ∩ ((range (d+1)).image p)).card := by
  let J : Dig := fun x y => G x y ∧ ((x ∈ X ∧ y ∈ Y) ∨ (x ∈ Y ∧ y ∈ X))
  have init : SearchState (X ∪ Y) J ∅ (X ∪ Y) 0 (fun _ => 0) := by
    constructor <;> simp
  obtain ⟨S,T,m,p,st,same⟩ := searchCut (X ∪ Y).card init (by simp)
  have xx (i : ℕ) (hi : i+1 < m) : p i ∈ X ∨ p (i+1) ∈ X := by
    rcases (st.link i hi).2 with h|h
    · exact Or.inl h.1
    exact Or.inr h.2
  have yy (i : ℕ) (hi : i+1 < m) : p i ∈ Y ∨ p (i+1) ∈ Y := by
    rcases (st.link i hi).2 with h|h
    · exact Or.inr h.2
    exact Or.inl h.1
  have cx := lwSideBound st xx
  have cy := lwSideBound st yy
  have sc := lwSideSplit dis st.finished
  have tc := lwSideSplit dis st.waiting
  have ct := st.count
  rw [card_union_of_disjoint dis] at ct
  have sx : (S ∩ X).card < k := by
    by_contra! h
    have t : k ≤ (T ∩ Y).card := by omega
    obtain ⟨x,hx,y,hy,e⟩ := ps (S ∩ X) (inter_subset_right.trans xv) (T ∩ Y)
      (inter_subset_right.trans yv) (dis.mono inter_subset_right inter_subset_right) h t
    exact st.blocked _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1
      ⟨e,Or.inl ⟨(mem_inter.mp hx).2,(mem_inter.mp hy).2⟩⟩
  have sy : (S ∩ Y).card < k := by
    by_contra! h
    have t : k ≤ (T ∩ X).card := by omega
    obtain ⟨x,hx,y,hy,e⟩ := ps (S ∩ Y) (inter_subset_right.trans yv) (T ∩ X)
      (inter_subset_right.trans xv) (dis.symm.mono inter_subset_right inter_subset_right) h t
    exact st.blocked _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1
      ⟨e,Or.inr ⟨(mem_inter.mp hx).2,(mem_inter.mp hy).2⟩⟩
  have len : 60*r ≤ m := by omega
  let A := Y ∩ ((Ico (m-2*k) ((m-2*k)+2*k)).image p)
  let B := X ∩ ((Ico 0 (0+2*k)).image p)
  have bigA : k ≤ A.card := lwPairs (by omega) st.fresh yy
  have bigB : k ≤ B.card := lwPairs (by omega) st.fresh xx
  obtain ⟨y,hy,x,hx,e⟩ := ps A (inter_subset_left.trans yv) B (inter_subset_left.trans xv)
    (dis.symm.mono inter_subset_left inter_subset_left) bigA bigB
  obtain ⟨yx,hy⟩ := mem_inter.mp hy
  obtain ⟨xy,hx⟩ := mem_inter.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨il,iu⟩ := mem_Ico.mp hi
  obtain ⟨jl,ju⟩ := mem_Ico.mp hj
  let d := j-i
  have eq : i+d = j := by unfold d; omega
  have path : pathOn (X ∪ Y) H (m-1) p := by
    refine ⟨fun z hz => (st.inside z (by omega)).1,fun a b t u =>
      st.fresh a b t (by omega),?_⟩
    intro a ha
    obtain ⟨edge,h|h⟩ := st.link a (by omega)
    · exact (cross _ h.1 _ h.2).1 edge
    exact (cross _ h.2 _ h.1).2 edge
  refine ⟨d,fun z => p (i+z), pathPiece path (by omega),?_,?_⟩
  · change H (p (i+d)) (p (i+0))
    rw [eq,add_zero]
    exact (cross _ xy _ yx).2 e
  have enough : 16*r ≤ (X ∩ ((Ico i (i+2*(16*r))).image p)).card :=
    lwPairs (by omega) st.fresh xx
  apply enough.trans
  apply card_le_card
  intro z hz
  obtain ⟨a,image_mem⟩ := mem_inter.mp hz
  obtain ⟨b,hb,rfl⟩ := mem_image.mp image_mem
  obtain ⟨u,v⟩ := mem_Ico.mp hb
  have sz : b-i < d+1 := by omega
  exact mem_inter.mpr ⟨a,mem_image.mpr ⟨b-i,mem_range.mpr sz,
    congrArg p (Nat.add_sub_of_le u)⟩⟩

variable {r : ℕ}

-- From any chosen entry of a cycle, at most r exits occur too soon.
theorem lwCycleCore (hp : pathOn V H d p) (close : H (p d) (p 0))
    (inside : A ⊆ (range (d+1)).image p) (large : 3*r ≤ A.card) :
    coreP15 V H r A := by
  have mem (x) (hx : x ∈ A) : ∃ i ≤ d, p i = x := by
    obtain ⟨i,hi,eq⟩ := mem_image.mp (inside hx)
    exact ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),eq⟩
  refine ⟨?_,large,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem x hx
    exact hp.1 _ hi
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem x hx
  let next := fun j => if i+j ≤ d then p (i+j) else p (i+j-(d+1))
  let bad := (range r).image next
  have bc : bad.card ≤ r := card_image_le.trans (le_of_eq (card_range _))
  refine ⟨A \ bad,sdiff_subset,by have := le_card_sdiff bad A; omega,?_⟩
  intro y hy
  obtain ⟨hy,no⟩ := mem_sdiff.mp hy
  obtain ⟨j,hj,rfl⟩ := mem y hy
  by_cases ij : i ≤ j
  · have far : r ≤ j-i := by
      by_contra! lt
      exact no (mem_image.mpr ⟨j-i,mem_range.mpr lt,by simp [next,Nat.add_sub_of_le ij,hj]⟩)
    exact ⟨j-i,far,_,pathPiece (i:=i) hp (by omega),rfl,by rw [Nat.add_sub_of_le ij]⟩
  have far : r ≤ d-i+1+j := by
    by_contra! lt
    apply no
    refine mem_image.mpr ⟨d-i+1+j,mem_range.mpr lt,?_⟩
    unfold next
    rw [ite_eq_right (by omega),show i+(d-i+1+j)-(d+1) = j by omega]
  have pi := pathPiece (i:=i) (j:=d-i) hp (by omega)
  have pj := pathPiece (i:=0) (j:=j) hp (by omega)
  obtain ⟨q,hq,start,finish⟩ := joinP15 pi pj (by
    intro s hs t ht
    exact (hp.2.1 (0+t) (i+s) (by omega) (by omega)).symm)
    (by simpa [Nat.add_sub_of_le hi] using close)
  exact ⟨_,far,q,hq,start,by simpa using finish⟩

-- A single scale, measuring a cycle by its path length before closing.
def lwRed (H : Dig) (r : ℕ) (U : Vert) : Prop :=
  ∃ (d : ℕ) (p : ℕ → ℕ), 64*r ≤ d ∧ d < 128*r ∧
    pathOn U H d p ∧ H (p d) (p 0) ∧ (range (d+1)).image p = U

theorem lwRedCore (h : lwRed H r U) :
    64*r < U.card ∧ U.card ≤ 128*r ∧ coreP15 U H (16*r) U := by
  obtain ⟨d,p,lo,hi,hp,cl,eq⟩ := h
  have sz : U.card = d+1 := by
    rw [← eq,card_image_of_injOn,card_range]
    intro i hi j hj e
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    rcases lt_trichotomy i j with t|t|t
    · exact False.elim (hp.2.1 i j t (by omega) e)
    · exact t
    exact False.elim (hp.2.1 j i t (by omega) e.symm)
  exact ⟨by omega,by omega,lwCycleCore hp cl (by rw [eq]) (by omega)⟩

def lwMixed (G : Dig) (C : Paint 2) (r : ℕ) (U : Vert) : Prop :=
  U.card ≤ 256*r ∧ ∃ D : Vert, D.card = 3*r ∧ ∀ b, coreP15 U (hue G C b) r D

-- A pair with few red exits in both directions supplies a block usable
-- in both colours. Its representatives belong to both actual cycles.
theorem lwBadPair {b : Fin 2}
    (ps : pseudo V G k) (hk : 1 ≤ k) (hr : k ≤ r)
    (av : A ⊆ V) (bv : B ⊆ V) (dis : Disjoint A B)
    (a : lwRed (hue G C b) r A) (b' : lwRed (hue G C b) r B)
    (ab : redPairP15 (hue G C b) (16*r) A B)
    (ba : redPairP15 (hue G C b) (16*r) B A) : lwMixed G C r (A ∪ B) := by
  have ca := (lwRedCore a).2.1
  have cb := (lwRedCore b').2.1
  obtain ⟨R,ra,rs,rn⟩ := ab
  obtain ⟨S,sb,ss,sn⟩ := ba
  obtain ⟨X,xr,xc⟩ := exists_subset_card_eq (show 32*r ≤ R.card by omega)
  obtain ⟨Y,ys,yc⟩ := exists_subset_card_eq (show 32*r ≤ S.card by omega)
  have xa := xr.trans ra
  have yb := ys.trans sb
  let c : Fin 2 := if b = 0 then 1 else 0
  have other (j : Fin 2) (h : j ≠ b) : j = c := by
    unfold c
    split <;> omega
  have cross : ∀ x ∈ X, ∀ y ∈ Y,
      (G x y → hue G C c x y) ∧ (G y x → hue G C c y x) := by
    intro x hx y hy
    exact ⟨fun e => ⟨e,other _ (fun t => rn x (xr hx) y (yb hy) ⟨e,t⟩)⟩,
      fun e => ⟨e,other _ (fun t => sn y (ys hy) x (xa hx) ⟨e,t⟩)⟩⟩
  obtain ⟨d,p,hp,cl,sz⟩ := lwAlternating (xa.trans av) (yb.trans bv)
    (dis.mono xa yb) ps hk hr xc yc cross
  obtain ⟨D,ds,dc⟩ := exists_subset_card_eq (show 3*r ≤ (X ∩ ((range (d+1)).image p)).card by omega)
  refine ⟨by have := card_union_le A B; omega,D,dc,?_⟩
  intro j
  by_cases eq : j = b
  · subst j
    obtain ⟨e,q,_,_,hq,lq,me⟩ := a
    exact lwCycleCore (enlargeP15 hq subset_union_left) lq
      (by rw [me];exact ds.trans (inter_subset_left.trans xa)) dc.ge
  rw [other j eq]
  exact lwCycleCore (enlargeP15 hp (union_subset_union xa yb)) cl (ds.trans inter_subset_right) dc.ge

-- Between disjoint mixed blocks at least one colour has enough exits.
theorem lwMixStep (ps : pseudo V G k) (hr : k ≤ r)
    (av : A ⊆ V) (bv : B ⊆ V) (dis : Disjoint A B)
    (ca : A.card = 3*r) (cb : B.card = 3*r) :
    ∃ b, ¬ redPairP15 (hue G C b) r A B := by
  by_contra! h
  obtain ⟨X,xa,xc,nx⟩ := h 0
  obtain ⟨Y,ya,yc,ny⟩ := h 1
  have inside : X ∩ Y ⊆ A := inter_subset_left.trans xa
  have us := card_le_card (union_subset xa ya)
  have it := card_union_add_card_inter X Y
  obtain ⟨x,hx,y,hy,ar⟩ := ps _ (inside.trans av) _ bv (dis.mono_left inside)
    (by omega) (by omega)
  obtain ⟨xx,xy⟩ := mem_inter.mp hx
  rcases show C x y = 0 ∨ C x y = 1 by omega with e|e
  · exact nx x xx y hy ⟨ar,e⟩
  exact ny x xy y hy ⟨ar,e⟩

-- Greedily remove disjoint blocks and retain their index set.
theorem lwPack (P : Vert → Prop) {a : ℕ}
    (sz : ∀ U, P U → 0 < U.card ∧ U.card ≤ a) (V : Vert) :
    ∃ (W I : Vert) (S : ℕ → Vert), W ⊆ V ∧ V.card ≤ W.card + I.card*a ∧
      (∀ U ⊆ W, ¬ P U) ∧ (∀ i ∈ I, S i ⊆ V ∧ P (S i)) ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S i) (S j) := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    by_cases ex : ∃ U ⊆ V, P U
    · obtain ⟨U,uv,hU⟩ := ex
      obtain ⟨pos,ub⟩ := sz U hU
      obtain ⟨x,hx⟩ := card_pos.mp pos
      have lt : V \ U ⊂ V := (ssubset_iff_of_subset sdiff_subset).mpr
        ⟨x,uv hx,fun h => (mem_sdiff.mp h).2 hx⟩
      obtain ⟨W,I,S,sub,cnt,done,good,apart⟩ := ih _ lt
      obtain ⟨i,ni⟩ := Infinite.exists_notMem_finset I
      let R := Function.update S i U
      have here : R i = U := by simp [R]
      have there (j) (hj : j ∈ I) : R j = S j :=
        Function.update_of_ne (ne_of_mem_of_not_mem hj ni) _ _
      have away (j) (hj : j ∈ I) : Disjoint U (S j) :=
        disjoint_left.mpr fun _ h g => (mem_sdiff.mp ((good j hj).1 g)).2 h
      refine ⟨W,insert i I,R,sub.trans sdiff_subset,?_,done,?_,?_⟩
      · rw [card_insert_of_notMem ni,Nat.succ_mul]
        rw [card_sdiff_of_subset uv] at cnt
        omega
      · intro j hj
        rcases mem_insert.mp hj with rfl|h
        · rw [here]
          exact ⟨uv,hU⟩
        rw [there _ h]
        exact ⟨(good _ h).1.trans sdiff_subset,(good _ h).2⟩
      intro j hj k hk ne
      rcases mem_insert.mp hj with rfl|a <;> rcases mem_insert.mp hk with rfl|b
      · exact False.elim (ne rfl)
      · rw [here,there _ b]
        exact away _ b
      · rw [there _ a,here]
        exact (away _ a).symm
      rw [there _ a,there _ b]
      exact apart _ a _ b ne
    push Not at ex
    exact ⟨V,∅,fun _ => ∅,Subset.rfl,by simp,ex,by simp,by simp⟩

-- Lift any simple path of compatible blocks, counting the last block too.
theorem lwLift {I : Vert} {F : Dig} (hr : 0 < r)
    (sub : ∀ i ∈ I, S i ⊆ V)
    (good : ∀ i ∈ I, coreP15 (S i) H r (T i))
    (apart : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S i) (S j))
    (step : ∀ i ∈ I, ∀ j ∈ I, F i j → ¬ redPairP15 H r (T i) (T j))
    (hp : pathOn I F d p) (no : ¬ reaches V H n) : r*(d+1) < n := by
  have c := (good _ (hp.1 0 (by omega))).2.1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (T (p 0)).card by omega)
  obtain ⟨e,lb,q,hq,_⟩ := blueWalkP15 (S:=fun i => S (p i)) (T:=fun i => T (p i)) (n:=d)
    hr (fun _ hi => sub _ (hp.1 _ hi)) (fun _ hi => good _ (hp.1 _ hi))
    (fun _ _ ij hj => apart _ (hp.1 _ (by omega)) _ (hp.1 _ hj) (hp.2.1 _ _ ij hj))
    (fun i hi => step _ (hp.1 i hi.le) _ (hp.1 _ hi) (hp.2.2 i hi)) x hx
  exact lt_of_not_ge fun h => no ⟨e,h.trans lb,q,hq⟩

theorem lwPurgeMixed (ps : pseudo V G k) (hk : 1 ≤ k) (hr : k ≤ r)
    (no : ∀ b, ¬ reaches V (hue G C b) n) :
    ∃ W ⊆ V, V.card ≤ W.card + 512*n ∧ ∀ U ⊆ W, ¬ lwMixed G C r U := by
  have sz (U) (h : lwMixed G C r U) : 0 < U.card ∧ U.card ≤ 256*r := by
    obtain ⟨ub,D,cd,hD⟩ := h
    have := card_le_card (hD 0).1
    omega
  obtain ⟨W,I,S,sub,cnt,done,g,apart⟩ := lwPack _ sz V
  refine ⟨W,sub,?_,done⟩
  by_cases empty : I.card = 0
  · rw [empty,zero_mul] at cnt
    omega
  choose! T ct gt using fun i hi => (g i hi).2.2
  have st (i) (hi : i ∈ I) := (gt i hi 0).1
  have v (i) (hi : i ∈ I) := (st i hi).trans (g i hi).1
  have step (i j) : ∃ b, i ∈ I → j ∈ I → i ≠ j →
      ¬ redPairP15 (hue G C b) r (T i) (T j) := by
    by_cases t : i ∈ I ∧ j ∈ I ∧ i ≠ j
    · obtain ⟨hi,hj,ne⟩ := t
      obtain ⟨b,hb⟩ := lwMixStep (C:=C) ps hr (v i hi) (v j hj)
        ((apart _ hi _ hj ne).mono (st _ hi) (st _ hj)) (ct _ hi) (ct _ hj)
      exact ⟨b,fun _ _ _ => hb⟩
    exact ⟨0,fun hi hj ne => False.elim (t ⟨hi,hj,ne⟩)⟩
  choose D hD using step
  have path : ∃ b d p, I.card ≤ 2*(d+1) ∧ pathOn I (hue completeDig D b) d p := by
    by_cases large : 2 ≤ I.card
    · obtain ⟨b,d,lo,p,hp⟩ := (prove_claim_6 I large D).2
      exact ⟨b,d,p,by omega,hp⟩
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < I.card by omega)
    exact ⟨0,0,fun _ => x,by omega,fun _ _ => hx,by intros; omega,by intros; omega⟩
  obtain ⟨b,d,p,lo,hp⟩ := path
  have lift := lwLift (hk.trans hr) (fun i hi => (g i hi).1) (fun i hi => gt i hi b)
    apart (by
      intro i hi j hj edge
      change i ≠ j ∧ D i j = b at edge
      rw [← edge.2]
      exact hD i j hi hj edge.1) hp (no b)
  have le := Nat.mul_le_mul_left r lo
  rw [show r * (2*(d+1)) = 2*(r*(d+1)) by ring] at le
  rw [show I.card * (256*r) = 256*(r*I.card) by ring] at cnt
  omega

-- A semicomplete loop-free digraph has a spanning directed path.
theorem lwSemi {I : Vert} (pos : 0 < I.card) (free : loopsFree I H)
    (semi : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → H i j ∨ H j i) :
    ∃ d p, I.card ≤ d+1 ∧ pathOn I H d p := by
  by_cases large : 2 ≤ I.card
  · by_contra! h
    have short : cap I H (I.card-2) := by
      intro d p hp
      by_contra! ge
      exact h d p (by omega) hp
    obtain ⟨f,hf⟩ := prove_claim_7 I H _ free short
    have sub := card_le_card_of_injOn (s:=I) (t:=univ) f (fun _ _ => mem_univ _) (by
      intro i hi j hj e
      by_contra ne
      rcases semi i hi j hj ne with ar|ar
      · exact hf i hi j hj ar e
      exact hf j hj i hi ar e.symm)
    rw [card_univ,Fintype.card_fin] at sub
    omega
  obtain ⟨x,hx⟩ := card_pos.mp pos
  exact ⟨0,fun _ => x,by omega,fun _ _ => hx,by intros; omega,by intros; omega⟩

theorem lwPurgeOne (ps : pseudo V G k) (hk : 1 ≤ k) (hr : k ≤ r)
    (no : ∀ b, ¬ reaches V (hue G C b) n)
    (clean : ∀ U ⊆ V, ¬ lwMixed G C r U) (b : Fin 2) :
    ∃ W ⊆ V, V.card ≤ W.card + 8*n ∧
      ∀ d p, pathOn W (hue G C b) d p → hue G C b (p d) (p 0) → 64*r ≤ d → 128*r ≤ d := by
  have sz (U) (h : lwRed (hue G C b) r U) : 0 < U.card ∧ U.card ≤ 128*r := by
    obtain ⟨lb,ub,_⟩ := lwRedCore h
    omega
  obtain ⟨W,I,S,sub,cnt,done,g,apart⟩ := lwPack _ sz V
  refine ⟨W,sub,?_,?_⟩
  · by_cases empty : I.card = 0
    · rw [empty,zero_mul] at cnt
      omega
    let F : Dig := fun i j => i ≠ j ∧ ¬ redPairP15 (hue G C b) (16*r) (S i) (S j)
    have free : loopsFree I F := fun _ _ h => h.1 rfl
    have semi : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → F i j ∨ F j i := by
      intro i hi j hj ne
      by_contra! neither
      have fo : redPairP15 (hue G C b) (16*r) (S i) (S j) :=
        by_contra fun t => neither.1 ⟨ne,t⟩
      have ba : redPairP15 (hue G C b) (16*r) (S j) (S i) :=
        by_contra fun t => neither.2 ⟨ne.symm,t⟩
      exact clean _ (union_subset (g _ hi).1 (g _ hj).1)
        (lwBadPair ps hk hr (g _ hi).1 (g _ hj).1 (apart _ hi _ hj ne)
          (g _ hi).2 (g _ hj).2 fo ba)
    obtain ⟨d,p,lo,hp⟩ := lwSemi (by omega) free semi
    have lift := lwLift (r:=16*r) (by omega) (fun i hi => (g i hi).1)
      (fun i hi => (lwRedCore (g i hi).2).2.2) apart (fun _ _ _ _ h => h.2) hp (no b)
    have le := (Nat.mul_le_mul_left (16*r) lo).trans_lt lift
    rw [show I.card * (128*r) = 8*(16*r*I.card) by ring] at cnt
    omega
  intro d p hp cl lo
  by_contra! hi
  let U := (range (d+1)).image p
  have uw : U ⊆ W := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact hp.1 i (Nat.le_of_lt_succ (mem_range.mp hi))
  apply done U uw
  exact ⟨d,p,lo,hi,⟨fun _ t => mem_image_of_mem p (mem_range.mpr (Nat.lt_succ_of_le t)),hp.2⟩,cl,rfl⟩

theorem lwInherit (ps : pseudo V G k) (no : ∀ b, ¬ reaches V (hue G C b) n) (sub : W ⊆ V) :
    pseudo W G k ∧ ∀ b, ¬ reaches W (hue G C b) n := by
  refine ⟨fun _ a _ b => ps _ (a.trans sub) _ (b.trans sub),?_⟩
  rintro b ⟨d,l,p,hp⟩
  exact no b ⟨d,l,p,enlargeP15 hp sub⟩

theorem lwPurgeBand (ps : pseudo V G k) (hk : 1 ≤ k) (hr : k ≤ r)
    (no : ∀ b, ¬ reaches V (hue G C b) n) :
    ∃ W ⊆ V, V.card ≤ W.card + 528*n ∧
      ∀ b d p, pathOn W (hue G C b) d p → hue G C b (p d) (p 0) → 64*r ≤ d → 128*r ≤ d := by
  obtain ⟨U,uv,cu,clean⟩ := lwPurgeMixed ps hk hr no
  obtain ⟨psu,nu⟩ := lwInherit ps no uv
  obtain ⟨A,au,ca,z⟩ := lwPurgeOne psu hk hr nu clean 0
  obtain ⟨psa,na⟩ := lwInherit psu nu au
  obtain ⟨W,wa,cw,o⟩ := lwPurgeOne psa hk hr na (fun _ h => clean _ (h.trans au)) 1
  refine ⟨W,wa.trans (au.trans uv),by omega,?_⟩
  intro b d p hp
  rcases show b = 0 ∨ b = 1 by omega with e|e <;> subst b
  · exact z d p (enlargeP15 hp wa)
  exact o d p hp

-- Double the lower threshold after each removal. No cycle can remain
-- above the last threshold, since even the open path would be too long.
theorem lwPurgeTo (ps : pseudo V G k) (hk : 1 ≤ k)
    (no : ∀ b, ¬ reaches V (hue G C b) n) (l : ℕ) :
    ∃ W ⊆ V, V.card ≤ W.card + 528*l*n ∧
      ∀ b d p, pathOn W (hue G C b) d p → hue G C b (p d) (p 0) → 64*k ≤ d →
        64*(k*2^l) ≤ d := by
  induction l with
  | zero => exact ⟨V,Subset.rfl,by simp,fun _ _ _ _ _ h => by simpa using h⟩
  | succ l ih =>
    obtain ⟨U,uv,cu,clean⟩ := ih
    obtain ⟨psu,nu⟩ := lwInherit ps no uv
    have hr : k ≤ k*2^l := Nat.le_mul_of_pos_right _ (by positivity)
    obtain ⟨W,wu,cw,step⟩ := lwPurgeBand psu hk hr nu
    refine ⟨W,wu.trans uv,?_,?_⟩
    · rw [show 528*(l+1)*n = 528*l*n + 528*n by ring]
      omega
    intro b d p hp cl lo
    rw [show 64*(k*2^(l+1)) = 128*(k*2^l) by ring]
    exact step b d p hp cl (clean b d p (enlargeP15 hp wu) cl lo)

theorem lwLong {V : Vert} {G : Dig} {k n : ℕ} {C : Paint 2}
    (ps : pseudo V G k) (hk : 1 ≤ k) (hn : 0 < n)
    (no : ∀ b, ¬ reaches V (hue G C b) n) :
    ∃ W ⊆ V, V.card ≤ W.card + 4096*(n.log2+1)*n ∧
      ∀ b d p, pathOn W (hue G C b) d p → hue G C b (p d) (p 0) → d < 64*k := by
  obtain ⟨W,wv,cw,clean⟩ := lwPurgeTo ps hk no (n.log2+1)
  refine ⟨W,wv,?_,?_⟩
  · exact cw.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by decide : 528 ≤ 4096))) _)
  intro b d p hp cl
  by_contra! lo
  have ge := clean b d p hp cl lo
  have hi := (Nat.log2_lt hn.ne').mp (lt_add_one n.log2)
  have le : 2^(n.log2+1) ≤ k*2^(n.log2+1) := Nat.le_mul_of_pos_left _ hk
  exact no b ⟨d,hi.le.trans (le.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 64)).trans ge)),p,
    enlargeP15 hp wv⟩

-- In each block choose a colour that still supports t edges after
-- arbitrary deletion of up to 2K vertices.
def lwStout (U : Vert) (H : Dig) (K t : ℕ) : Prop :=
  ∀ D : Vert, D.card ≤ 2*K → reaches (U \ D) H t

theorem lwStoutColour {K t : ℕ} (hk : 1 ≤ K) (ht : t*t ≤ K)
    (tr : tourney V G) (sub : U ⊆ V) (big : 8*K ≤ U.card) :
    ∃ b, lwStout U (hue G C b) K t := by
  by_contra! h
  unfold lwStout at h
  push Not at h
  choose D sz bad using h
  let A := U \ (D 0 ∪ D 1)
  have ca : t*t < A.card := by
    have := card_union_le (D 0) (D 1)
    have c := le_card_sdiff (D 0 ∪ D 1) U
    have s := sz 0
    have u := sz 1
    unfold A
    omega
  have av : A ⊆ V := sdiff_subset.trans sub
  have short (b) (d) (p) (hp : pathOn A (hue G C b) d p) : d < t := by
    apply lt_of_not_ge
    intro ge
    refine bad b ⟨d,ge,p,enlargeP15 hp ?_⟩
    intro x hx
    obtain ⟨u,nx⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨u,fun xb => nx ?_⟩
    rcases show b = 0 ∨ b = 1 by omega with rfl|rfl
    · exact mem_union_left _ xb
    exact mem_union_right _ xb
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  have pos := short 0 0 (fun _ => x) ⟨fun _ _ => hx,by intros; omega,by intros; omega⟩
  have lab (b) : proper A (hue G C b) t := by
    have pr := prove_claim_7 A (hue G C b) (t-1)
      (fun y hy e => noLoop tr.1 y (av hy) e.1)
      (fun d p hp => by have := short b d p hp; omega)
    rwa [Nat.sub_add_cancel pos] at pr
  obtain ⟨f,ff⟩ := lab 0
  obtain ⟨g,gg⟩ := lab 1
  have inj : Set.InjOn (fun i => (f i,g i)) A := by
    have edge (i) (hi : i ∈ A) (j) (hj : j ∈ A) (a : G i j) (e : (f i,g i) = (f j,g j)) :
        False := by
      rcases show C i j = 0 ∨ C i j = 1 by omega with u|u
      · exact ff i hi j hj ⟨a,u⟩ (congrArg Prod.fst e)
      exact gg i hi j hj ⟨a,u⟩ (congrArg Prod.snd e)
    intro i hi j hj eq
    by_contra ne
    rcases tr.2 i (av hi) j (av hj) ne with a|a
    · exact edge i hi j hj a eq
    exact edge j hj i hi a eq.symm
  have bound := card_le_card_of_injOn (s:=A) (t:=univ) _ (fun _ _ => mem_univ _) inj
  exact ca.not_ge (by simpa using bound)

-- Deleting the few bad exits and the allegedly few successful entries
-- leaves a local path joining a new successful entry to an allowed exit.
theorem lwEntries {K t : ℕ} (h : lwStout U H K t)
    (forbid : B.card ≤ K) (P : ℕ → Prop)
    (step : ∀ d ≥ t, ∀ p, pathOn U H d p → p d ∉ B → P (p 0)) :
    ∃ X ⊆ U, K ≤ X.card ∧ ∀ x ∈ X, P x := by
  let X := U.filter P
  refine ⟨X,filter_subset _ _,?_,fun _ hx => (mem_filter.mp hx).2⟩
  by_contra! few
  have le : (X ∪ B).card ≤ 2*K := by have := card_union_le X B; omega
  obtain ⟨d,lo,p,hp⟩ := h _ le
  obtain ⟨a,b⟩ := mem_sdiff.mp (hp.1 0 (by omega))
  have out : p d ∉ B := fun v => (mem_sdiff.mp (hp.1 d le_rfl)).2 (mem_union_right _ v)
  exact b (mem_union_left _ (mem_filter.mpr ⟨a,step d lo p (enlargeP15 hp sdiff_subset) out⟩))

theorem lwChain {K t : ℕ} {S : ℕ → Vert}
    (sub : ∀ i ≤ n, S i ⊆ V)
    (good : ∀ i ≤ n, lwStout (S i) H K t)
    (dis : ∀ i j, i < j → j ≤ n → Disjoint (S i) (S j))
    (bridge : ∀ i < n, ∀ X ⊆ S i, ∀ Y ⊆ S (i+1), K ≤ X.card → K ≤ Y.card →
      ∃ x ∈ X, ∃ y ∈ Y, H x y) :
    ∃ X ⊆ S 0, K ≤ X.card ∧ ∀ x ∈ X, ∃ d ≥ t*(n+1), ∃ p, pathOn V H d p ∧ p 0 = x := by
  induction n generalizing V S with
  | zero =>
    apply lwEntries (good 0 le_rfl) (B:=∅) (by simp)
    intro d lo p hp _
    exact ⟨d,by simpa using lo,p,enlargeP15 hp (sub 0 le_rfl),rfl⟩
  | succ n ih =>
    obtain ⟨Y,ys,yc,start⟩ := ih (V:=V \ S 0) (S:=fun i => S (i+1))
      (tailSetsP15 sub dis) (fun i hi => good _ (by omega)) (fun i j ij hj => dis _ _ (by omega) (by omega))
      (fun i hi => bridge _ (by omega))
    let B := (S 0).filter fun x => ¬ ∃ y ∈ Y, H x y
    have few : B.card ≤ K := by
      by_contra! many
      obtain ⟨x,hx,y,hy,e⟩ := bridge 0 (by omega) B (filter_subset _ _) Y ys many.le yc
      exact (mem_filter.mp hx).2 ⟨y,hy,e⟩
    apply lwEntries (good 0 (by omega)) few
    intro d lo p hp out
    obtain ⟨y,hy,e⟩ : ∃ y ∈ Y, H (p d) y :=
      by_contra fun bad => out (mem_filter.mpr ⟨hp.1 d le_rfl,bad⟩)
    obtain ⟨l,lb,q,hq,first⟩ := start y hy
    obtain ⟨r,path,eq,_⟩ := joinP15 (enlargeP15 hp (sub 0 (by omega)))
      (enlargeP15 hq sdiff_subset)
      (fun i hi j hj => ne_of_mem_of_not_mem (hp.1 i hi) (mem_sdiff.mp (hq.1 j hj)).2)
      (by rwa [first])
    exact ⟨_,by rw [Nat.mul_succ t (n+1)];omega,r,path,eq⟩

theorem lwShortWalk {V : Vert} {G : Dig} {C : Paint 2} {K t n : ℕ} {S : ℕ → Vert}
    (hk : 1 ≤ K) (ht : t*t ≤ K) (tr : tourney V G) (sub : ∀ i < 2*n, S i ⊆ V)
    (big : ∀ i < 2*n, 8*K ≤ (S i).card)
    (dis : ∀ i < 2*n, ∀ j < 2*n, i ≠ j → Disjoint (S i) (S j))
    (bridge : ∀ b : Fin 2, ∀ i < 2*n, ∀ j < 2*n, (if b = 1 then i < j else j < i) →
      ∀ X ⊆ S i, ∀ Y ⊆ S j, K ≤ X.card → K ≤ Y.card → ∃ x ∈ X, ∃ y ∈ Y, hue G C b x y)
    (hn : 1 ≤ n) : ∃ b, reaches V (hue G C b) (t*n) := by
  choose! D colour using fun i (hi : i < 2*n) => lwStoutColour (C:=C) hk ht tr (sub i hi) (big i hi)
  obtain ⟨b,_,many⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s:=range (2*n)) (t:=univ) (b:=n) (f:=D) (fun _ _ => mem_univ _) univ_nonempty
    (by simp)
  let I := (range (2*n)).filter fun i => D i = b
  have cnt : n ≤ I.card := many
  let F : Dig := fun i j => if b = 1 then i < j else j < i
  have free : loopsFree I F := fun i _ => by simp [F]
  have semi : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → F i j ∨ F j i := by
    intro i _ j _ ne
    unfold F
    split <;> omega
  obtain ⟨d,p,lo,hp⟩ := lwSemi (by omega) free semi
  have small (i) (hi : i ≤ d) : p i < 2*n := mem_range.mp (mem_filter.mp (hp.1 _ hi)).1
  have good (i) (hi : i ≤ d) : lwStout (S (p i)) (hue G C b) K t := by
    rw [← (mem_filter.mp (hp.1 _ hi)).2]
    exact colour _ (small _ hi)
  obtain ⟨X,_,xc,path⟩ := lwChain (n:=d) (S:=fun i => S (p i))
    (fun _ hi => sub _ (small _ hi)) good
    (fun i j ij hj => dis _ (small i (ij.le.trans hj)) _ (small j hj) (hp.2.1 i j ij hj))
    (fun i hi => bridge b _ (small i hi.le) _ (small (i+1) hi) (hp.2.2 i hi))
  obtain ⟨x,hx⟩ := card_pos.mp (hk.trans xc)
  obtain ⟨e,lb,q,hq,_⟩ := path x hx
  exact ⟨b,e,(Nat.mul_le_mul_left t (cnt.trans lo)).trans lb,q,hq⟩

-- A DFS cut has short ranges of targets on the active stack.
def lwSpan (V lwS : Vert) (H : Dig) (L : ℕ) :=
  ∃ h p : ℕ → ℕ, ∀ x ∈ lwS, ∀ y ∈ V, y ∉ lwS → H x y →
    p (h y) = y ∧ ∀ z ∈ V, z ∉ lwS → H x z → h y ≤ h z + L

def lwTight (lwS : Vert) (H : Dig) (L m : ℕ) (p : ℕ → ℕ) :=
  ∀ x ∈ lwS, ∀ i < m, ∀ j < m, H x (p i) → H x (p j) → i ≤ j + L

variable {L : ℕ} {lwS lwT : Vert}

theorem lwStack (st : SearchState V H lwS lwT m p) (tight : lwTight lwS H L m p) :
    lwSpan V lwS H L := by
  let R := (range m).image p
  have rs : Disjoint (lwS ∪ lwT) R := by
    refine disjoint_right.mpr ?_
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨_,a,b⟩ := st.inside _ (mem_range.mp hi)
    simp [a,b]
  have sub : R ⊆ V := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (st.inside _ (mem_range.mp hi)).1
  have num : R.card = m := by
    unfold R
    rw [card_image_of_injOn, card_range]
    intro i hi j hj e
    rw [mem_coe, mem_range] at hi hj
    rcases lt_trichotomy i j with b|b|b
    · exact (st.fresh i j b hj e).elim
    · exact b
    exact (st.fresh j i b hi e.symm).elim
  have all : lwS ∪ lwT ∪ R = V := by
    apply eq_of_subset_of_card_le (union_subset (union_subset st.finished st.waiting) sub)
    rw [card_union_of_disjoint rs,card_union_of_disjoint st.sep,num,st.count]
  have some (y) : ∃ i, y ∈ R → i < m ∧ p i = y := by
    by_cases h : y ∈ R
    · obtain ⟨i,hi,e⟩ := mem_image.mp h
      exact ⟨i,fun _ => ⟨mem_range.mp hi,e⟩⟩
    exact ⟨0,fun a => (h a).elim⟩
  choose h good using some
  refine ⟨h,p,?_⟩
  intro x hx
  have hit (y) (hy : y ∈ V) (out : y ∉ lwS) (e : H x y) : h y < m ∧ p (h y) = y := by
    apply good
    rw [← all,mem_union,mem_union] at hy
    exact hy.resolve_left (fun v => st.blocked x hx y (v.resolve_left out) e)
  intro y hy oy ey
  obtain ⟨a,b⟩ := hit y hy oy ey
  refine ⟨b,?_⟩
  intro z hz oz ez
  obtain ⟨c,d⟩ := hit z hz oz ez
  exact tight x hx _ a _ c (by rwa [b]) (by rwa [d])

def lwRank (V lwS : Vert) (H : Dig) (L : ℕ) (f : ℕ → ℕ) :=
  Set.InjOn f lwS ∧ (∀ x ∈ lwS, f x < lwS.card) ∧
  ∀ j ≤ lwS.card, lwSpan V (lwS.filter fun x => f x < j) H L

theorem lwPop (r : lwRank V lwS H L p) {x : ℕ} (no : x ∉ lwS)
    (cut : lwSpan V (insert x lwS) H L) : ∃ f, lwRank V (insert x lwS) H L f := by
  let f (y : ℕ) := if y = x then lwS.card else p y
  have last : f x = lwS.card := by simp [f]
  have old (y) (h : y ∈ lwS) : f y = p y := ite_eq_right (ne_of_mem_of_not_mem h no)
  have sz := card_insert_of_notMem no
  have bd (y) (h : y ∈ insert x lwS) : f y < (insert x lwS).card := by
    rw [sz]
    rcases mem_insert.mp h with rfl | u
    · simp [f]
    rw [old y u]; exact Nat.lt_succ_of_lt (r.2.1 _ u)
  refine ⟨f,?_,bd,?_⟩
  · intro a ha b hb eq
    rcases mem_insert.mp ha with rfl | u <;> rcases mem_insert.mp hb with rfl | v
    · rfl
    · rw [last,old _ v] at eq; exact ((r.2.1 _ v).ne eq.symm).elim
    · rw [old _ u,last] at eq; exact ((r.2.1 _ u).ne eq).elim
    rw [old _ u,old _ v] at eq
    exact r.1 u v eq
  intro j hj
  by_cases eq : j = (insert x lwS).card
  · rw [eq,filter_true_of_mem bd];exact cut
  have le : j ≤ lwS.card := by omega
  have same : ((insert x lwS).filter fun y => f y < j) = lwS.filter fun y => p y < j := by
    ext y
    simp only [mem_filter,mem_insert]
    by_cases h : y=x
    · subst y; simp [last,no,not_lt.mpr le]
    simp [h,f]
  rw [same]
  exact r.2.2 j le

-- Carry the depth interval invariant when running the search to completion.
theorem lwDFS (short : ∀ d p, pathOn V G d p → G (p d) (p 0) → d < L)
    (δ : ℕ) (state : SearchState V G lwS lwT m p) (diff : 2*lwT.card+m = δ)
    (tight : lwTight lwS G L m p) (f : ℕ → ℕ) (rank : lwRank V lwS G L f) :
    ∃ r, lwRank V V G L r := by
  induction δ generalizing lwS lwT m p f with
  | zero =>
    have sz := state.count
    have eq := eq_of_subset_of_card_le state.finished (by omega)
    rw [eq] at rank
    exact ⟨f,rank⟩
  | succ δ ih =>
    by_cases next : ∃ x ∈ lwT, ∀ i, i+1 = m → G (p i) x
    · obtain ⟨x,hx,arc⟩ := next
      let u (j : ℕ) := if j < m then p j else x
      have here := state.waiting hx
      have out := disjoint_right.mp state.sep hx
      have pos : 0 < lwT.card := card_pos.mpr ⟨x,hx⟩
      have cnt := card_erase_of_mem hx
      have size := state.count
      have old (i) (hi : i < m) : u i = p i := ite_eq_left hi
      have last : u m = x := ite_eq_right (by omega)
      have new : lwTight lwS G L (m+1) u := by
        intro v hv i hi j hj a b
        have neq (t : ℕ) (e : G v (u t)) : t < m := by
          by_contra! ge
          exact state.blocked _ hv _ hx (by simpa [u,not_lt.mpr ge] using e)
        exact tight _ hv _ (neq i a) _ (neq j b) (by rwa [←old i (neq i a)]) (by rwa [←old j (neq j b)])
      refine ih (lwS:=lwS) (lwT:=lwT.erase x) (m:=m+1) (p:=u) ?_ (by omega) new f rank
      refine ⟨state.finished,(erase_subset _ _).trans state.waiting,
        state.sep.mono_right (erase_subset _ _),?_,by omega,?_,?_,?_⟩
      · exact fun a ha b hb => state.blocked a ha b (mem_erase.mp hb).2
      · intro i hi
        by_cases lt : i < m
        · rw [old i lt]
          obtain ⟨a,b,c⟩ := state.inside i lt
          exact ⟨a,b,fun h => c (mem_erase.mp h).2⟩
        rw [show i = m by omega,last]
        exact ⟨here,out,notMem_erase _ _⟩
      · intro i j ij jm
        rw [old i (by omega)]
        by_cases lt : j < m
        · rw [old j lt]
          exact state.fresh _ _ ij lt
        rw [show j = m by omega,last]
        exact ne_of_mem_of_not_mem hx (state.inside i (by omega)).2.2 |>.symm
      · intro i hi
        rw [old i (by omega)]
        by_cases lt : i+1 < m
        · rw [old _ lt];exact state.link _ lt
        rw [show i+1=m by omega,last]
        exact arc _ (by omega)
    have mp : 0 < m := by
      by_contra! bad
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < lwT.card by omega)
      exact next ⟨x,hx,fun i hi => by omega⟩
    let x := p (m-1)
    obtain ⟨here,out,fresh⟩ := state.inside (m-1) (by omega)
    have cnt : (insert x lwS).card = lwS.card+1 := card_insert_of_notMem out
    have size := state.count
    have new : lwTight (insert x lwS) G L (m-1) p := by
      intro v hv i hi j hj a b
      rcases mem_insert.mp hv with rfl|v0
      · have z : pathOn V G (m-1) p :=
          ⟨fun t ht => (state.inside _ (by omega)).1,
           fun _ _ h e => state.fresh _ _ h (by omega),fun _ h => state.link _ (by omega)⟩
        have bound := short _ _ (pathPiece (i:=j) (j:=m-1-j) z (by omega)) (by
          rw [Nat.add_sub_of_le (show j ≤ m-1 by omega),Nat.add_zero]; exact b)
        omega
      exact tight v v0 i (by omega) j (by omega) a b
    suffices u : SearchState V G (insert x lwS) lwT (m-1) p by
      obtain ⟨g,q⟩ := lwPop rank out (lwStack u new)
      exact ih u (by omega) new g q
    refine ⟨insert_subset here state.finished,state.waiting,?_,?_,by omega,?_,?_,?_⟩
    · exact disjoint_insert_left.mpr ⟨fresh,state.sep⟩
    · intro a ha b hb
      rcases mem_insert.mp ha with rfl|h
      · intro e
        apply next
        refine ⟨b,hb,?_⟩
        intro i hi
        rw [show i=m-1 by omega]
        exact e
      exact state.blocked _ h _ hb
    · intro i hi
      obtain ⟨a,b,c⟩ := state.inside i (by omega)
      exact ⟨a,fun h => b ((mem_insert.mp h).resolve_left (state.fresh _ (m-1) hi (by omega))),c⟩
    · exact fun i j ij jm => state.fresh _ _ ij (by omega)
    exact fun i hi => state.link _ (by omega)



theorem lwOrder (short : ∀ d p, pathOn V G d p → G (p d) (p 0) → d < L) :
    ∃ r, lwRank V V G L r := by
  have st : SearchState V G ∅ V 0 (fun _ => 0) := by constructor <;> simp
  refine lwDFS short _ st rfl (by simp [lwTight]) id ⟨by simp,by simp,?_⟩
  intro j _
  exact ⟨id,id,by simp⟩

def lwBefore (f : ℕ → ℕ) (X Y : Vert) :=
  ∀ x ∈ X, ∀ y ∈ Y, f x < f y

theorem lwFirst {f : ℕ → ℕ} (inj : Set.InjOn f V) (size : n ≤ V.card) :
    ∃ X ⊆ V, ∃ Y ⊆ V, X.card = n ∧ X.card + Y.card = V.card ∧ lwBefore f X Y := by
  induction n generalizing V with
  | zero => exact ⟨∅,empty_subset _,V,Subset.rfl,by simp [lwBefore]⟩
  | succ n ih =>
    obtain ⟨x,hx,lp⟩ := exists_min_image V f (card_pos.mp (by omega))
    have eq := card_erase_of_mem hx
    have ev : V.erase x ⊆ V := erase_subset _ _
    obtain ⟨X,a,Y,b,c,e,w⟩ := ih (V:=V.erase x)
      (fun _ h _ g z => inj (ev h) (ev g) z) (by omega)
    have num := card_insert_of_notMem (show x ∉ X from fun h => notMem_erase _ _ (a h))
    refine ⟨insert x X,insert_subset hx (a.trans ev),Y,b.trans ev,by omega,by omega,?_⟩
    intro u hu y hy
    rcases mem_insert.mp hu with rfl | h
    · obtain ⟨ne,v⟩ := mem_erase.mp (b hy)
      exact lt_of_le_of_ne (lp _ v) (fun z => ne (inj v hx z.symm))
    exact w _ h _ hy

theorem lwTrim {f : ℕ → ℕ} (inj : Set.InjOn f V) (size : 2*n + m ≤ V.card) :
    ∃ X ⊆ V, ∃ Y ⊆ V, ∃ Z ⊆ V, X.card = n ∧ Y.card = m ∧ n ≤ Z.card ∧
      lwBefore f X Y ∧ lwBefore f Y Z ∧ lwBefore f X Z := by
  obtain ⟨X,a,R,b,c,d,e⟩ := lwFirst (n:=n) inj (by omega)
  obtain ⟨Y,u,Z,v,w,h,t⟩ := lwFirst (n:=m) (V:=R)
    (f:=f) (fun _ i _ j z => inj (b i) (b j) z) (by omega)
  exact ⟨X,a,Y,u.trans b,Z,v.trans b,c,w,by omega,
    fun _ i _ j => e _ i _ (u j),t,fun _ i _ j => e _ i _ (v j)⟩

theorem lwReduce {X Y : Vert} {f : ℕ → ℕ} (r : lwRank V V G L f)
    (xs : X ⊆ V) (ys : Y ⊆ V) (ord : lwBefore f X Y)
    (hx : 2*n ≤ X.card) (hy : 3*n + L ≤ Y.card) (hn : 1 ≤ n) :
    ∃ A ⊆ X, ∃ B ⊆ Y, n ≤ A.card ∧ n ≤ B.card ∧ (∀ a ∈ A, ∀ b ∈ B, ¬G a b) := by
  obtain ⟨u,hu,top⟩ := exists_max_image X f (card_pos.mp (by omega))
  let lwS := V.filter fun x => f x < f u+1
  have a : X ⊆ lwS := fun x h => mem_filter.mpr ⟨xs h,Nat.lt_succ_iff.mpr (top _ h)⟩
  have b (y) (h : y ∈ Y) : y ∉ lwS := fun e =>
    (ord u hu y h).not_ge (Nat.lt_succ_iff.mp (mem_filter.mp e).2)
  obtain ⟨g,p,sp⟩ := r.2.2 (f u+1) (r.2.1 _ (xs hu))
  let P (y : ℕ) := ∃ x ∈ X, G x y
  let D := Y.filter P
  have dy : D ⊆ Y := filter_subset _ _
  by_cases sm : n ≤ (Y.filter fun y => ¬P y).card
  · refine ⟨X,Subset.rfl,_,filter_subset _ _,by omega,sm,?_⟩
    intro x e y j q
    exact (mem_filter.mp j).2 ⟨x,e,q⟩
  have ok (y) (h : y ∈ D) : p (g y) = y := by
    obtain ⟨v,j,e⟩ := (mem_filter.mp h).2
    exact (sp v (a j) y (ys (dy h)) (b y (dy h)) e).1
  have ig : Set.InjOn g D := fun i hi j hj eq => by rw [←ok i hi,←ok j hj,eq]
  have cnt : D.card + (Y.filter fun y => ¬P y).card = Y.card := card_filter_add_card_filter_not P
  obtain ⟨A,av,M,mv,B,bv,ac,mc,bc,am,mb,ab⟩ := lwTrim (n:=n) (m:=L) ig (by omega)
  have far (i) (hi : i ∈ A) (j) (hj : j ∈ B) : g i + L < g j := by
    have sub : M.image g ⊆ Ioo (g i) (g j) := by
      intro x h
      obtain ⟨w,g',rfl⟩ := mem_image.mp h
      exact mem_Ioo.mpr ⟨am i hi w g',mb w g' j hj⟩
    have bound := card_le_card sub
    rw [card_image_of_injOn (fun _ u _ v z => ig (mv u) (mv v) z),Nat.card_Ioo,mc] at bound
    have sep := ab i hi j hj
    omega
  let Q (x : ℕ) := ∃ y ∈ A, G x y
  have size := card_filter_add_card_filter_not (s:=X) Q
  by_cases ge : n ≤ (X.filter Q).card
  · refine ⟨_,filter_subset _ _,B,bv.trans dy,ge,bc,?_⟩
    intro x hh j hj edge
    obtain ⟨h,i,hi,v⟩ := mem_filter.mp hh
    exact (far i hi j hj).not_ge ((sp _ (a h) j (ys (dy (bv hj))) (b _ (dy (bv hj))) edge).2
      i (ys (dy (av hi))) (b _ (dy (av hi))) v)
  refine ⟨X.filter fun x => ¬Q x,filter_subset _ _,A,av.trans dy,by omega,by omega,?_⟩
  intro x hh i hi edge
  exact (mem_filter.mp hh).2 ⟨_,hi,edge⟩

theorem lwBlocks {f : ℕ → ℕ} (inj : Set.InjOn f V) (size : m*n ≤ V.card) :
    ∃ P : ℕ → Vert, (∀ i < n, P i ⊆ V ∧ (P i).card = m) ∧
      ∀ i j, i < j → j < n → lwBefore f (P i) (P j) := by
  induction n generalizing V with
  | zero => exact ⟨fun _ => ∅,by simp⟩
  | succ n ih =>
    rw [Nat.mul_succ] at size
    obtain ⟨A,a,B,b,c,d,u⟩ := lwFirst (n:=m) inj (by omega)
    obtain ⟨P,h,g⟩ := ih (V:=B) (fun _ i _ j z => inj (b i) (b j) z) (by omega)
    refine ⟨fun i => if i=0 then A else P (i-1),?_,?_⟩
    · intro i hi
      dsimp only
      split
      · exact ⟨a,c⟩
      obtain ⟨s,r⟩ := h (i-1) (by omega)
      exact ⟨s.trans b,r⟩
    intro i j ij hj
    dsimp only
    rw [ite_eq_right (show j ≠ 0 by omega)]
    split
    · exact fun _ e _ v => u _ e _ ((h _ (by omega)).1 v)
    exact g _ _ (by omega) (by omega)

theorem lwBridge {f : ℕ → ℕ} {X Y : Vert} {b : Fin 2}
    (r : lwRank V V (hue G C b) (64*k) f) (ps : pseudo V G k) (hk : 1 ≤ k)
    (xv : X ⊆ V) (yv : Y ⊆ V) (ord : lwBefore f X Y)
    (a : 67*k ≤ X.card) (b' : 67*k ≤ Y.card) :
    ∃ x ∈ X, ∃ y ∈ Y, G x y ∧ C x y ≠ b := by
  obtain ⟨P,u,Q,v,i,j,q⟩ := lwReduce r xv yv ord (by omega) (by omega) hk
  have dis : Disjoint P Q := disjoint_left.mpr fun x x1 x2 =>
    (ord x (u x1) x (v x2)).false
  obtain ⟨x,h,y,o,e⟩ := ps P (u.trans xv) Q (v.trans yv) dis i j
  exact ⟨x,u h,y,v o,e,fun eh => q x h y o ⟨e,eh⟩⟩

-- The middle of each block in one finishing order is forced to
-- occur in reverse order in the other color.
theorem lwCross {X Y : Vert} {f g : ℕ → ℕ}
    (r : lwRank V V (hue G C 0) (64*k) f) (s : lwRank V V (hue G C 1) (64*k) g)
    (ps : pseudo V G k) (hk : 1 ≤ k)
    (xv : X ⊆ V) (yv : Y ⊆ V) (ord : lwBefore f X Y)
    (a : 300*k ≤ X.card) (b : 300*k ≤ Y.card) : ¬ lwBefore g X Y := by
  intro w
  obtain ⟨P,p,Q,q,i,j,none⟩ := lwReduce (n:=67*k) r xv yv ord (by omega) (by omega) (by omega)
  obtain ⟨x,h,y,o,e,ne⟩ := lwBridge s ps hk (p.trans xv) (q.trans yv)
    (fun _ e _ v => w _ (p e) _ (q v)) i j
  exact none _ h _ o ⟨e,by omega⟩

theorem lwStitch {f g : ℕ → ℕ} {t : ℕ}
    (r : lwRank V V (hue G C 0) (64*k) f) (s : lwRank V V (hue G C 1) (64*k) g)
    (ps : pseudo V G k) (hk : 1 ≤ k) (tr : tourney V G) (ht : t*t ≤ 300*k)
    (size : 10*(300*k)*(2*n) ≤ V.card) (hn : 1 ≤ n) :
    ∃ b, reaches V (hue G C b) (t*n) := by
  let K := 300*k
  have kp : 1 ≤ K := by unfold K;omega
  obtain ⟨P,p,h⟩ := lwBlocks r.1 size
  choose! A a M m' B b ac mc bc am mb _ using fun i (hi : i < 2*n) =>
    lwTrim (V:=P i) (n:=K) (m:=8*K) (f:=g)
      (fun _ e _ v z => s.1 ((p i hi).1 e) ((p i hi).1 v) z)
      (by rw [(p i hi).2]; unfold K;omega)
  have sub (i) (hi : i < 2*n) : M i ⊆ V := (m' i hi).trans (p i hi).1
  have early (i j) (ij : i < j) (hj : j < 2*n) : lwBefore f (M i) (M j) :=
    fun _ u _ v => h _ _ ij hj _ (m' i (by omega) u) _ (m' j hj v)
  have late (i j) (ij : i < j) (hj : j < 2*n) : lwBefore g (M j) (M i) := by
    intro x hx y hy
    by_contra! rel
    have hi : i < 2*n := by omega
    apply lwCross r s ps hk ((a i hi).trans (p i hi).1) ((b j hj).trans (p j hj).1)
      (fun _ u _ v => h _ _ ij hj _ (a i hi u) _ (b j hj v)) (ac i hi).ge (bc j hj)
    intro v hv w hw
    exact ((am i hi v hv y hy).trans_le rel).trans (mb j hj x hx w hw)
  refine lwShortWalk (C:=C) (t:=t) kp ht tr sub (fun i hi => (mc i hi).ge) ?_ ?_ hn
  · intro i hi j hj ne
    refine disjoint_left.mpr fun x u v => ?_
    rcases lt_or_gt_of_ne ne with z|z
    · exact (early _ _ z hj _ u _ v).false
    exact (early _ _ z hi _ v _ u).false
  intro c i hi j hj ij X xi Y yj x y
  have xv := xi.trans (sub i hi)
  have yv := yj.trans (sub j hj)
  unfold K at x y
  by_cases e : c = 1
  · rw [ite_eq_left e] at ij
    obtain ⟨v,u,w,o,z,ne⟩ := lwBridge r ps hk xv yv
      (fun _ a' _ b' => early i j ij hj _ (xi a') _ (yj b')) (by omega) (by omega)
    exact ⟨v,u,w,o,z,by omega⟩
  rw [ite_eq_right e] at ij
  obtain ⟨v,u,w,o,z,ne⟩ := lwBridge s ps hk xv yv
    (fun _ a' _ b' => late j i ij hi _ (xi a') _ (yj b')) (by omega) (by omega)
  exact ⟨v,u,w,o,z,by omega⟩

-- The block length t is fixed before n tends to infinity.
-- Taking t steps per block cancels the additional factor t in k.
theorem lwTwo : ∃ C : ℕ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t → ∀ᶠ n : ℕ in atTop,
    ∀ (V : Vert) (G : Dig), tourney V G → pseudo V G (t*(n.log2+1)) →
      C*(n.log2+1)*n ≤ V.card → arrow V G 2 n := by
  refine ⟨16096,by decide,fun t ht => ?_⟩
  filter_upwards [eventually_ge_atTop t,eventually_ge_atTop (2^t)] with n nt np
  intro V G tr ps size C
  by_contra! no
  let k := t*(n.log2+1)
  have hn : 0 < n := by omega
  have kp : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by unfold k; positivity)
  have ll : t ≤ n.log2 := by
    by_contra! h
    exact np.not_gt (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) h))
  have ht' : t*t ≤ 300*k := by
    have e : t*t ≤ k := Nat.mul_le_mul_left t (by omega)
    omega
  obtain ⟨W,w,sz,s⟩ := lwLong ps kp hn no
  have tw : tourney W G :=
    ⟨fun _ a _ b => tr.1 _ (w a) _ (w b),fun _ a _ b => tr.2 _ (w a) _ (w b)⟩
  have pw : pseudo W G k :=
    fun _ a _ b => ps _ (a.trans w) _ (b.trans w)
  obtain ⟨f,r⟩ := lwOrder (s 0)
  obtain ⟨g,u⟩ := lwOrder (s 1)
  let m := n/t+1
  have bound : n ≤ t*m ∧ t*m ≤ 2*n := by
    have a := Nat.mod_add_div n t
    have b := Nat.mod_lt n ht
    unfold m
    rw [Nat.mul_succ]
    omega
  have enough : 10*(300*k)*(2*m) ≤ W.card := by
    calc
      _ = 6000*(n.log2+1)*(t*m) := by unfold k;ring
      _ ≤ 6000*(n.log2+1)*(2*n) := Nat.mul_le_mul_left _ bound.2
      _ ≤ W.card := by
        have eq : 16096*(n.log2+1)*n = 6000*(n.log2+1)*(2*n) + 4096*(n.log2+1)*n := by ring
        omega
  obtain ⟨b,d,l,p,e⟩ := lwStitch r u pw kp tw ht' enough (Nat.succ_pos _)
  exact no b ⟨d,bound.1.trans l,p,enlargeP15 e w⟩

abbrev lwTape := Finset (ℕ × ℕ)

noncomputable def lwUpper (V : Vert) : lwTape :=
  (V ×ˢ V).filter (fun p => p.1 < p.2)

noncomputable def lwTournaments (V : Vert) :=
  ((V ×ˢ V).powerset).filter fun E => tourney V (relOf E)

def lwDir (E : lwTape) : Dig := fun i j =>
  (i < j ∧ (i,j) ∈ E) ∨ (j < i ∧ (j,i) ∉ E)

theorem lwDirTour (V : Vert) (E : lwTape) : tourney V (lwDir E) := by
  constructor
  · intro i _ j _ a b
    rcases a with a|a <;> rcases b with b|b <;> first | exact a.2 b.2 | exact b.2 a.2 | omega
  intro i _ j _ h
  unfold lwDir
  rcases lt_or_gt_of_ne h with h|h
  · by_cases u : (i,j) ∈ E
    · exact Or.inl (Or.inl ⟨h,u⟩)
    exact Or.inr (Or.inr ⟨h,u⟩)
  by_cases u : (j,i) ∈ E
  · exact Or.inr (Or.inl ⟨h,u⟩)
  exact Or.inl (Or.inr ⟨h,u⟩)

-- Each choice of upper-triangle bits gives a distinct tournament on V.
theorem lwTournamentCount (V : Vert) : 2^(lwUpper V).card ≤ (lwTournaments V).card := by
  rw [← card_powerset]
  let F := fun E => arcs V (lwDir E)
  have code (E : lwTape) (e : E ∈ (lwUpper V).powerset) : F E ∩ lwUpper V = E := by
    ext ⟨i,j⟩
    constructor
    · intro h
      obtain ⟨u,w⟩ := mem_inter.mp h
      have a : i < j := (mem_filter.mp w).2
      rcases (show lwDir E i j from (mem_filter.mp u).2) with x|x
      · exact x.2
      omega
    intro h
    have z := mem_powerset.mp e h
    obtain ⟨u,t⟩ := mem_filter.mp z
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨u,Or.inl ⟨t,h⟩⟩,z⟩
  refine card_le_card_of_injOn F ?_ ?_
  · intro E _
    refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),?_⟩
    have h := lwDirTour V E
    have rel (x) (hx : x ∈ V) (y) (hy : y ∈ V) :
        relOf (F E) x y ↔ lwDir E x y := by simp [relOf,F,arcs,hx,hy]
    constructor
    · intro i hi j hj a b
      exact h.1 i hi j hj ((rel i hi j hj).mp a) ((rel j hj i hi).mp b)
    intro i hi j hj ij
    rw [rel i hi j hj,rel j hj i hi]
    exact h.2 i hi j hj ij
  intro E e U u h
  exact (code E e).symm.trans ((congrArg (fun S => S ∩ lwUpper V) h).trans (code U u))

theorem lwUpperInj {V : Vert} {T U : lwTape} (t : T ∈ lwTournaments V)
    (u : U ∈ lwTournaments V) (eq : T ∩ lwUpper V = U ∩ lwUpper V) : T = U := by
  have sub (i j) (hi : i ∈ V) (hj : j ∈ V) (lt : i < j) : (i,j) ∈ T ↔ (i,j) ∈ U := by
    have w : (i,j) ∈ lwUpper V := mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,lt⟩
    simpa [w] using (show (i,j) ∈ T ∩ lwUpper V ↔ (i,j) ∈ U ∩ lwUpper V by rw [eq])
  obtain ⟨v,t₀,t₁⟩ := mem_filter.mp t
  obtain ⟨w,u₀,u₁⟩ := mem_filter.mp u
  ext ⟨i,j⟩
  constructor
  · intro h
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_powerset.mp v h)
    have ne : i ≠ j := by rintro rfl; exact t₀ i hi i hi h h
    by_cases ij : i < j
    · exact (sub i j hi hj ij).mp h
    exact (u₁ i hi j hj ne).resolve_right fun a => t₀ i hi j hj h ((sub j i hj hi (by omega)).mpr a)
  intro h
  obtain ⟨hi,hj⟩ := mem_product.mp (mem_powerset.mp w h)
  have ne : i ≠ j := by rintro rfl; exact u₀ i hi i hi h h
  by_cases ij : i < j
  · exact (sub i j hi hj ij).mpr h
  exact (t₁ i hi j hj ne).resolve_right fun a => u₀ i hi j hj h ((sub j i hj hi (by omega)).mp a)


def lwKey (e : ℕ × ℕ) := if e.1 < e.2 then e else e.swap

def lwMiss (A B : Vert) (E : lwTape) : Prop := ∀ x ∈ A, ∀ y ∈ B, (x,y) ∉ E

noncomputable def lwFailure (V A B : Vert) :=
  (lwTournaments V).filter (lwMiss A B)

-- A fixed pair of disjoint sets dictates one bit for each cross-pair.
theorem lwFailureCount {V A B : Vert} (u : A ⊆ V) (v : B ⊆ V) (d : Disjoint A B) :
    (lwFailure V A B).card * 2^(A.card*B.card) ≤ (lwTournaments V).card := by
  let R := (A ×ˢ B).image lwKey
  have sub : R ⊆ lwUpper V := by
    intro z hz
    obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp h
    have ne : a ≠ b := by rintro rfl; exact disjoint_left.mp d ha hb
    simp only [lwKey,Prod.swap_prod_mk]
    split
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨u ha,v hb⟩,by assumption⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨v hb,u ha⟩,show b < a by omega⟩
  have rc : R.card = A.card*B.card := by
    rw [← card_product]
    apply card_image_of_injOn
    rintro ⟨a,b⟩ hab ⟨c,e⟩ hce eq
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,he⟩ := mem_product.mp hce
    simp only [lwKey,Prod.swap_prod_mk] at eq
    split at eq <;> split at eq
    · exact eq
    · exact (disjoint_left.mp d ha ((Prod.mk.inj eq).1.symm ▸ he)).elim
    · exact (disjoint_left.mp d hc (by rw [← (Prod.mk.inj eq).1]; exact hb)).elim
    exact Prod.ext (Prod.mk.inj eq).2 (Prod.mk.inj eq).1
  have hits {T U : lwTape} (t : T ∈ lwFailure V A B) (w : U ∈ lwFailure V A B)
      {z} (hz : z ∈ R) (h : z ∈ T) : z ∈ U := by
    obtain ⟨⟨a,b⟩,ab,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp ab
    have l := (mem_filter.mp t).2 a ha b hb
    have diff : a ≠ b := by rintro rfl; exact disjoint_left.mp d ha hb
    simp only [lwKey,Prod.swap_prod_mk] at h ⊢
    split
    · next e => rw [ite_eq_left e] at h; exact (l h).elim
    exact ((mem_filter.mp (mem_filter.mp w).1).2.2 a (u ha) b (v hb) diff).resolve_left
      ((mem_filter.mp w).2 a ha b hb)
  have b : (lwFailure V A B).card ≤ (lwUpper V \ R).powerset.card := by
    refine card_le_card_of_injOn (fun E => ((E ∩ lwUpper V) \ R)) ?_ ?_
    · intro E _
      exact mem_powerset.mpr (fun z hz =>
        Finset.mem_sdiff.mpr ⟨(mem_inter.mp (Finset.mem_sdiff.mp hz).1).2,(Finset.mem_sdiff.mp hz).2⟩)
    intro T t U w eq
    change (T ∩ lwUpper V) \ R = (U ∩ lwUpper V) \ R at eq
    apply lwUpperInj (mem_filter.mp t).1 (mem_filter.mp w).1
    ext z
    by_cases hz : z ∈ R
    · simpa [sub hz] using (show z ∈ T ↔ z ∈ U from ⟨hits t w hz,hits w t hz⟩)
    simpa [hz] using (show z ∈ ((T ∩ lwUpper V) \ R) ↔ z ∈ ((U ∩ lwUpper V) \ R) by rw [eq])
  apply le_trans (Nat.mul_le_mul_right _ b)
  rw [card_powerset,card_sdiff_of_subset sub,← rc,← pow_add,Nat.sub_add_cancel (card_le_card sub)]
  exact lwTournamentCount _

theorem lwBad {V : Vert} {k n : ℕ} (tiny : n * (V.card^k * V.card^k) ≤ 2^(k*k)) :
    n * ((lwTournaments V).filter (fun E => ¬ pseudo V (relOf E) k)).card ≤
      (lwTournaments V).card := by
  let L := V.powersetCard k
  let W := (L ×ˢ L).filter fun P => Disjoint P.1 P.2
  let F := fun (P : Vert × Vert) => lwFailure V P.1 P.2
  have b : W.card ≤ V.card^k * V.card^k := by
    apply (card_le_card (filter_subset _ _)).trans
    rw [card_product]
    unfold L
    rw [card_powersetCard]
    exact Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.choose_le_pow _ _)
  have sub : (lwTournaments V).filter (fun E => ¬ pseudo V (relOf E) k) ⊆ W.biUnion F := by
    intro E he
    obtain ⟨e,fail⟩ := mem_filter.mp he
    by_contra nope
    apply fail
    intro A au B bv d la lb
    obtain ⟨X,xa,xk⟩ := exists_subset_card_eq la
    obtain ⟨Y,yb,yk⟩ := exists_subset_card_eq lb
    by_contra! no
    apply nope
    refine mem_biUnion.mpr ⟨(X,Y),?_,?_⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨xa.trans au,xk⟩,
        mem_powersetCard.mpr ⟨yb.trans bv,yk⟩⟩,d.mono xa yb⟩
    exact mem_filter.mpr ⟨e,fun x hx y hy => no x (xa hx) y (yb hy)⟩
  apply le_trans (Nat.mul_le_mul_left n ((card_le_card sub).trans card_biUnion_le))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^(k*k) by positivity)
  rw [mul_assoc,Finset.sum_mul]
  have per (P : Vert × Vert) (hw : P ∈ W) : (F P).card * 2^(k*k) ≤ (lwTournaments V).card := by
    obtain ⟨w,d⟩ := mem_filter.mp hw
    obtain ⟨a,c⟩ := mem_product.mp w
    obtain ⟨u,r⟩ := mem_powersetCard.mp a
    obtain ⟨v,s⟩ := mem_powersetCard.mp c
    have h := lwFailureCount u v d
    rw [r,s] at h
    exact h
  apply le_trans (Nat.mul_le_mul_left n (sum_le_sum per))
  rw [sum_const,smul_eq_mul,←mul_assoc,mul_comm (lwTournaments V).card]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ b).trans tiny)


noncomputable def lwSize (C q n : ℕ) := C * (n.log2+1) * n^q

theorem lwParams (C q n : ℕ) (hn : 2 ≤ n) (hc : C ≤ n) (hC : 0 < C) :
    (n:ℝ)^q * lg n ≤ (lwSize C q n:ℝ) ∧
    (lwSize C q n:ℝ) ≤ (2*C:ℝ) * (n:ℝ)^q * lg n ∧
    let k := 8*(q+1)*(n.log2+1)
    n * ((lwSize C q n)^k * (lwSize C q n)^k) ≤ 2^(k*k) := by
  let l := n.log2+1
  have pos : 0 < n := by omega
  have lp : 0 < l := Nat.succ_pos _
  have small : l ≤ n := by
    unfold l
    rw [Nat.log2_eq_log_two]
    exact Nat.log_lt_self _ (by omega)
  have t : n < 2^l := Nat.lt_log2_self
  have m : n.log2 ≥ 1 := by
    by_contra! a
    have e : l = 1 := by unfold l; omega
    rw [e,pow_one] at t
    omega
  have low : (n.log2:ℝ) ≤ lg n := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) (by positivity)).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.log2_self_le (show n ≠ 0 by omega)
  have high : lg n < l := by
    apply (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) (by positivity)).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast t
  refine ⟨?_,?_,?_⟩
  · have smallC : (l:ℝ) ≤ C * (l:ℝ) :=
      le_mul_of_one_le_left (by positivity) (by exact_mod_cast hC)
    change _ ≤ ((C*l*n^q : ℕ):ℝ)
    push_cast
    rw [mul_comm ((n:ℝ)^q)]
    exact mul_le_mul_of_nonneg_right (high.le.trans smallC) (by positivity)
  · have b : (1:ℝ) ≤ n.log2 := by exact_mod_cast m
    have c : (l:ℝ) ≤ 2*lg n := by unfold l; push_cast; linarith
    change ((C*l*n^q : ℕ):ℝ) ≤ _
    push_cast
    calc
      _ ≤ C * (2*lg n) * (n:ℝ)^q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c (by positivity)) (by positivity)
      _ = _ := by ring
  intro k
  have b : lwSize C q n ≤ 2^(l*(q+2)) := by
    rw [pow_mul]
    calc
      lwSize C q n = C*l*n^q := rfl
      _ ≤ n*n*n^q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hc small)
      _ = n^(q+2) := by ring
      _ ≤ _ := Nat.pow_le_pow_left t.le _
  refine (Nat.mul_le_mul t.le (Nat.mul_le_mul (Nat.pow_le_pow_left b k)
    (Nat.pow_le_pow_left b k))).trans ?_
  rw [← pow_mul,← pow_add,← pow_add]
  have eq : k = 8*(q+1)*l := rfl
  exact Nat.pow_le_pow_right (by decide) (by
    have big : 1 + (l*(q+2) + l*(q+2)) ≤ k := by rw [eq]; nlinarith
    have ll : l ≤ k := by rw [eq]; nlinarith
    have total := Nat.mul_le_mul_right k big
    rw [Nat.add_mul,one_mul,Nat.add_mul] at total
    exact (Nat.add_le_add_right ll _).trans total)


theorem lwTransfer (q n N k : ℕ) (hn : 2 ≤ n) (tiny : n * (N^k*N^k) ≤ 2^(k*k))
    (force : ∀ G, tourney (range N) G → pseudo (range N) G k → arrow (range N) G (q+1) n) :
    (∃ G, tourney (range N) G ∧ arrow (range N) G (q+1) n) ∧
      1 - (n:ℝ)⁻¹ ≤ probArrow N (q+1) n ∧ probArrow N (q+1) n ≤ 1 := by
  let V := range N
  let T := lwTournaments V
  let win := fun E => arrow V (relOf E) (q+1) n
  let W := T.filter win
  let L := T.filter (fun E => ¬win E)
  have tp : 0 < T.card := lt_of_lt_of_le (by positivity) (lwTournamentCount V)
  have sum : W.card + L.card = T.card := card_filter_add_card_filter_not win
  have le : n * L.card ≤ T.card := by
    refine (Nat.mul_le_mul_left n (card_le_card ?_)).trans (lwBad (V:=V) (k:=k)
      (by simpa [V] using tiny))
    intro E e
    obtain ⟨a,b⟩ := mem_filter.mp e
    exact mem_filter.mpr ⟨a,fun ps => b (force _ (mem_filter.mp a).2 ps)⟩
  have strict : L.card < T.card := by nlinarith
  have wp : 0 < W.card := by omega
  obtain ⟨E,hE⟩ := card_pos.mp wp
  obtain ⟨t,h⟩ := mem_filter.mp hE
  have tp' : 0 < (T.card:ℝ) := by exact_mod_cast tp
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  change _ ∧ 1-(n:ℝ)⁻¹ ≤ (W.card:ℝ) / T.card ∧ (W.card:ℝ) / T.card ≤ 1
  refine ⟨⟨relOf E,(mem_filter.mp t).2,h⟩,(le_div_iff₀ tp').mpr ?_,(div_le_iff₀ tp').mpr ?_⟩
  · have l : (n:ℝ) * L.card ≤ T.card := by exact_mod_cast le
    have s : (W.card:ℝ) + L.card = T.card := by exact_mod_cast sum
    have b : (L.card:ℝ) ≤ (n:ℝ)⁻¹ * T.card := (le_inv_mul_iff₀ np).mpr l
    linarith
  rw [one_mul]
  exact_mod_cast (show W.card ≤ T.card by omega)

-- [REPAIR] Proof detail for the absolute constant in Theorem 2. The pseudorandomness threshold grows with q. The two-color argument uses t steps per block for t proportional to q to cancel this factor before the multicolor induction. No change in quantifiers.
theorem lwGeneral (two : ∃ C : ℕ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t → ∀ᶠ n : ℕ in atTop,
    ∀ (V : Vert) (G : Dig), tourney V G → pseudo V G (t*(n.log2+1)) →
      C*(n.log2+1)*n ≤ V.card → arrow V G 2 n) : Audit.A7975.claim_2 := by
  obtain ⟨C,hC,base⟩ := two
  refine ⟨(2*(C:ℝ))^2,by positivity,fun q hq => ?_⟩
  let N := lwSize C q
  let t := 8*(q+1)
  have both : ∀ᶠ n : ℕ in atTop,
      ((n:ℝ)^q * lg n ≤ (N n:ℝ) ∧ (N n:ℝ) ≤ (2*C:ℝ)*(n:ℝ)^q*lg n) ∧
      ramUpper oriented (q+1) n ((2*(C:ℝ))^2*(n:ℝ)^(2*q)*lg n^2) ∧
      1 - (n:ℝ)⁻¹ ≤ probArrow (N n) (q+1) n ∧ probArrow (N n) (q+1) n ≤ 1 := by
    filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop C,
      base t (by unfold t; omega)] with n hn hc bound
    obtain ⟨lo,hi,tiny⟩ := lwParams C q n hn hc hC
    have force (G : Dig) (tour : tourney (range (N n)) G)
        (ps : pseudo (range (N n)) G (t*(n.log2+1))) : arrow (range (N n)) G (q+1) n := by
      apply liftTwo (by omega) (B := C*(n.log2+1)) _ _ q hq (by rw [card_range]; exact le_rfl)
      · exact fun i a e => tour.1 i a i a e e
      intro U sub sz
      have small : tourney U G :=
        ⟨fun x hx y hy => tour.1 _ (sub hx) _ (sub hy),
          fun x hx y hy => tour.2 _ (sub hx) _ (sub hy)⟩
      exact bound U G small (fun A a B b => ps A (a.trans sub) B (b.trans sub)) sz
    obtain ⟨⟨G,tour,win⟩,prob⟩ := lwTransfer q n (N n) _ hn tiny force
    refine ⟨⟨lo,hi⟩,⟨range (N n),G,tour.1,win,?_⟩,prob⟩
    have cnt := card_le_card (filter_subset (fun e : ℕ × ℕ => G e.1 e.2)
      (range (N n) ×ˢ range (N n)))
    rw [card_product,card_range] at cnt
    calc
      _ ≤ ((N n:ℝ))^2 := by rw [sq]; exact_mod_cast cnt
      _ ≤ ((2*C:ℝ)*(n:ℝ)^q*lg n)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2
      _ = _ := by rw [mul_pow,mul_pow,←pow_mul,mul_comm q 2]
  refine ⟨both.mono (fun _ h => h.2.1),N,1,2*C,by norm_num,by positivity,?_,?_⟩
  · filter_upwards [both] with n h
    rw [one_mul]
    exact h.1
  have lim : Tendsto (fun n : ℕ => 1 - (n:ℝ)⁻¹) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds
    (both.mono fun _ h => h.2.2.1) (both.mono fun _ h => h.2.2.2)

theorem prove_claim_2 : Audit.A7975.claim_2 := lwGeneral lwTwo

end Sub.S11127
