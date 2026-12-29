import Audit.A9817
import Audit.A9817s2
import Mathlib.Data.EReal.Operations
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.LatticeIntervals
import Mathlib.Order.Interval.Set.OrderEmbedding
import Mathlib.Order.CompleteLatticeIntervals

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10846

open Audit.A9817 Audit.A9817s2 Set
variable {L : Type} [Lattice L] [BoundedOrder L] {f : L → EReal} {b a c : L}

omit [Lattice L] [BoundedOrder L] in
private theorem agreeSumm (x z : L) :
    properPart (Set.range f) (f x) (f z) ↔ summ f x z := by
  constructor
  · rintro ⟨_,_,p,q,w,⟨v,rfl⟩,r,s⟩
    exact ⟨p,q,v,r,s⟩
  · rintro ⟨p,q,v,r,s⟩
    exact ⟨⟨x,rfl⟩,⟨z,rfl⟩,p,q,f v,⟨v,rfl⟩,r,s⟩

private theorem agreeHyp :
    downAssumptions f b a c ↔ hypotheses f b a c := by
  constructor
  · rintro ⟨p,q,i,m,e,cl,ct,cr,co,s⟩
    refine ⟨p,q,i,m,e,fun x y => ⟨cl x y,?_,cr x y,?_,s x y⟩⟩
    · rintro reg ⟨z,l,r⟩
      exact ct _ _ reg ⟨z,(agreeSumm _ _).mpr l,(agreeSumm _ _).mpr r⟩
    · exact fun h => co x y (h.imp And.symm id)
  · rintro ⟨p,q,i,m,e,h⟩
    refine ⟨p,q,i,m,e,fun x y => (h x y).1,?_,fun x y => (h x y).2.2.1,
        fun x y v => (h x y).2.2.2.1 (v.imp And.symm id),fun x y => (h x y).2.2.2.2⟩
    rintro x y reg ⟨z,l,r⟩
    exact (h x y).2.1 reg ⟨z,(agreeSumm _ _).mp l,(agreeSumm _ _).mp r⟩



private theorem oldAt {r : EReal → L} (p : downAssumptions f b a c)
    {w : L} (t : downOther f r b a c b a w) : b = a := by
  obtain ⟨ba,_,_,m,fb,_⟩ := p
  have wx : w = b := t.2.2.2.2.1 (.inl ⟨fb.ge,(m ba).trans fb.le⟩)
  have wa : w = a := t.2.2.2.1 (.inl ⟨⟨m ba,le_rfl⟩,le_rfl⟩)
  exact wx.symm.trans wa

private theorem newAt (p : hypotheses f b a c) {w : L}
    (t : ∀ z, altRow f b a c b a z ↔ z = w) : b = a := by
  obtain ⟨ba,_,_,m,fb,_⟩ := p
  have bw : b = w := (t b).mp (.inr (.inr (.inr (.inl
    ⟨.inl ⟨fb.ge,(m ba).trans fb.le⟩,rfl⟩))))
  have aw : a = w := (t a).mp (.inr (.inr (.inl
    ⟨.inl ⟨⟨m ba,le_rfl⟩,le_rfl⟩,rfl⟩)))
  exact bw.trans aw.symm

private def pickHigh (t u v : EReal) : Prop :=
  (0 ≤ u ∧ v ≤ 0) ∨ (inBand t 0 u ∧ v ≤ t) ∨ (box t 0 u v ∧ v ≤ u) ∨
  (u ≤ t ∧ v ≤ t ∧ v ≤ u)
private theorem pickHi {t u v : EReal} (hu : u ≤ 0) (hv : v ≤ u) :
    pickHigh t u v := by
  rcases le_total u t with ut|tu
  · exact .inr (.inr (.inr ⟨ut,hv.trans ut,hv⟩))
  rcases le_total v t with vt|tv
  · exact .inr (.inl ⟨⟨tu,hu⟩,vt⟩)
  exact .inr (.inr (.inl ⟨⟨⟨tu,hu⟩,tv,hv.trans hu⟩,hv⟩))

private theorem oldNegative (e : f a = 0) {x y w : L}
    (neg : lowPair (f a) (f c) (f x) (f y)) {r : EReal → L}
    (i : downInv f r) (u : downOriginal f r a c x y w)
    (v : downOther f r a a c x y w) : x = y := by
  have l := neg.1.le.trans e.le
  have k := neg.2.1.le.trans e.le
  have z : w = r (min (f x) (f y)) := u.2.2.2.2.1 neg
  rcases le_total (f y) (f x) with yx|xy
  · have wx : w = x := by
      apply v.2.2.2.2.1
      rw [e]
      simpa only [pickHigh,box,inBand,Set.mem_Icc,and_assoc] using pickHi (t:=f c) l yx
    rw [min_eq_right yx, i.1 y] at z
    exact wx.symm.trans z
  · have wy : w = y := by
      apply v.2.2.2.2.2
      rw [e]
      rcases pickHi (t:=f c) k xy with ⟨aa,bb⟩|⟨aa,bb⟩|⟨⟨aa,bb⟩,cc⟩|⟨aa,bb,cc⟩
      · exact .inl ⟨bb,aa⟩
      · exact .inr (.inl ⟨bb,aa⟩)
      · exact .inr (.inr (.inl ⟨bb,aa,cc⟩))
      · exact .inr (.inr (.inr ⟨bb,aa,cc⟩))
    rw [min_eq_left xy,i.1 x] at z
    exact z.symm.trans wy


private theorem liftParts (h : Audit.A9817.claim_2) (p : hypotheses f b a c) :
    b = a ∧ ∀ x y, lowPair (f a) (f c) (f x) (f y) → x = y := by
  obtain ⟨ba,ac,i,m,fb,_⟩ := p
  let d := f ⊤
  have hd : d ≤ 0 := (m (le_top : b ≤ ⊤)).trans fb.le
  let _ : Fact (d ≤ (0:EReal)) := ⟨hd⟩
  let J := (Set.Icc d (0:EReal))ᵒᵈ
  let b₀ : J := OrderDual.toDual (⟨0,hd,le_rfl⟩ : Set.Icc d (0:EReal))
  let a₀ : J := OrderDual.toDual (⟨f a,m le_top,(m ba).trans fb.le⟩ : Set.Icc d 0)
  let c₀ : J := OrderDual.toDual (⟨f c,m le_top,(m (ba.trans ac)).trans fb.le⟩ : Set.Icc d 0)
  let g : J → EReal := fun x => (OrderDual.ofDual x).val
  have gm : Antitone g := fun _ _ h => h
  have gi : Function.Injective g := fun _ _ e => congrArg OrderDual.toDual (Subtype.ext e)
  have hJ : downAssumptions g b₀ a₀ c₀ := by
    refine ⟨(m ba).trans fb.le,m ac,gi,gm,rfl,?_,?_,?_,?_,?_⟩
    · intro x y _
      have l : d ≤ max (g x+g y) (g a₀) := (m (le_top : a ≤ ⊤)).trans (le_max_right _ _)
      have u : max (g x+g y) (g a₀) ≤ 0 :=
        max_le (add_nonpos (OrderDual.ofDual x).property.2 (OrderDual.ofDual y).property.2)
          ((m ba).trans fb.le)
      exact .inl ⟨OrderDual.toDual (⟨_,l,u⟩ : Set.Icc d 0),rfl⟩
    · exact fun x y _ _ => le_total x y
    · exact fun x y _ _ _ _ => le_total x y
    · exact fun x y _ => le_total x y
    · exact fun _ _ _ _ _ _ _ _ z _ => le_total z a₀
  let r : EReal → J := fun v => OrderDual.toDual
    (⟨max d (min v 0),le_max_left _ _,max_le hd (min_le_right _ _)⟩ : Set.Icc d 0)
  have hi : downInv g r := by
    constructor
    · intro x
      exact gi ((congrArg (max d) (min_eq_left (OrderDual.ofDual x).property.2)).trans
        (max_eq_right (OrderDual.ofDual x).property.1))
    · intro v hv
      rcases lt_or_ge v d with e|e
      · have eq : {x : J | v < g x} = Set.univ :=
          Set.eq_univ_of_forall fun x => e.trans_le (OrderDual.ofDual x).property.1
        have re : r v = ⊤ := gi ((max_eq_left ((min_le_left v 0).trans e.le)).trans
          (Set.Icc.coe_bot d 0).symm)
        rw [eq,re]; exact isLUB_univ
      · have dv : 0 < v := lt_of_not_ge fun q => hv
          ⟨OrderDual.toDual (⟨v,e,q⟩ : Set.Icc d 0),rfl⟩
        have eq : {x : J | v < g x} = ∅ := Set.eq_empty_of_forall_notMem
          (fun x t => (dv.not_ge (le_trans (le_of_lt t) (OrderDual.ofDual x).property.2)))
        have re : r v = ⊥ := gi (((congrArg (max d) (min_eq_right dv.le)).trans
            (max_eq_right hd)).trans (Set.Icc.coe_top 0 d).symm)
        rw [eq,re]; exact isLUB_empty
  have proj : b₀ = a₀ ∧ ∀ X Y, lowPair (g a₀) (g c₀) (g X) (g Y) → X = Y := by
    cases subsingleton_or_nontrivial J with
    | inl ht => exact ⟨ht.elim _ _,fun _ _ _ => ht.elim _ _⟩
    | inr ht =>
      obtain ⟨w,_,hw⟩ := h J b₀ a₀ c₀ g r hJ hi b₀ a₀
      have eq := oldAt hJ hw
      refine ⟨eq,?_⟩
      intro X Y hp
      obtain ⟨u,hu,hw'⟩ := h J b₀ a₀ c₀ g r hJ hi X Y
      rw [eq] at hw'
      exact oldNegative (congrArg g eq.symm) hp hi hu hw'
  refine ⟨i (fb.trans (congrArg g proj.1)),?_⟩
  intro x y l
  let X : J := OrderDual.toDual (⟨f x,m le_top,l.1.le.trans ((m ba).trans fb.le)⟩ : Set.Icc d 0)
  let Y : J := OrderDual.toDual (⟨f y,m le_top,l.2.1.le.trans ((m ba).trans fb.le)⟩ : Set.Icc d 0)
  exact i (congrArg g (proj.2 X Y l))


omit [BoundedOrder L] in
private theorem invIn (v : EReal) (hv : v ∈ Set.range f) (z : L) :
    invValue f v z ↔ f z = v := by
  exact ⟨fun t => t.elim id fun a => (a.1 hv).elim,Or.inl⟩

private theorem invOver (m : Antitone f) (i : Function.Injective f) {v : EReal}
    (hv : f ⊥ < v) (z : L) : invValue f v z ↔ f z = f ⊥ := by
  have lt' (x : L) : f x < v := (m bot_le).trans_lt hv
  have ne : v ∉ Set.range f := by rintro ⟨x,g⟩; exact (lt' x).ne g
  have eq : {x | v < f x} = ∅ := Set.eq_empty_of_forall_notMem (fun x => (lt' x).not_gt)
  rw [invValue,eq]
  constructor
  · rintro (e|⟨_,u⟩)
    · exact (ne ⟨z,e⟩).elim
    · exact congrArg f (u.unique isLUB_empty)
  · intro t
    exact .inr ⟨ne,by rw [i t];exact isLUB_empty⟩

private theorem altNonneg (p : downAssumptions f a a c) {x y : L}
    (h : 0 ≤ f x ∧ 0 ≤ f y) (z : L) :
    altRow f a a c x y z ↔ f z = min (f x + f y) (f ⊥) := by
  obtain ⟨_,ac,i,m,e,_⟩ := p
  have c0 : f c ≤ 0 := (m ac).trans e.le
  have zx : f x ≤ 0 → f x = 0 := fun t => le_antisymm t h.1
  have zy : f y ≤ 0 → f y = 0 := fun t => le_antisymm t h.2
  have small (t : f z = f x + f y) : f z = min (f x+f y) (f ⊥) :=
    t.trans (min_eq_left (t ▸ (m (bot_le : (⊥:L) ≤ z)))).symm
  constructor
  · rintro (⟨_,g⟩|⟨_,_,l,_,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩)
    · exact small g
    · exact (min_eq_right l).symm
    · apply small
      have zero : f x ≤ 0 ∧ f y ≤ 0 := by
        rcases u with ⟨l,r⟩|⟨l,r⟩|⟨g,_⟩|⟨_,r⟩|⟨l,_⟩
        · exact ⟨l.2.trans e.le,r.trans e.le⟩
        · exact ⟨l.trans e.le,r.2.trans e.le⟩
        · exact ⟨g.1.2.trans e.le,g.2.2.trans e.le⟩
        · exact (r.1.not_ge (r.2.1.le.trans e.le)).elim
        · exact (l.1.not_ge (l.2.1.le.trans e.le)).elim
      rw [zx zero.1,zy zero.2,e,zero_add]
    · apply small
      have yy : f y ≤ 0 := by
        rcases u with ⟨_,r⟩|⟨_,r⟩|⟨g,_⟩|⟨_,r,_⟩
        · exact r
        · exact r.trans c0
        · exact g.2.2.trans e.le
        · exact r.trans c0
      rw [zy yy,add_zero]
    · apply small
      have xx : f x ≤ 0 := by
        rcases u with ⟨l,_⟩|⟨l,_⟩|⟨g,_⟩|⟨l,_,_⟩
        · exact l
        · exact l.trans c0
        · exact g.1.2.trans e.le
        · exact l.trans c0
      rw [zx xx,zero_add]
  · intro l
    rcases le_or_gt (f x + f y) (f ⊥) with sm|big
    · exact .inl ⟨.inl h,l.trans (min_eq_left sm)⟩
    · have nb : f ⊥ < ⊤ := big.trans_le le_top
      have nt (w : L) := ((m (bot_le : (⊥ : L) ≤ w)).trans_lt nb).ne
      exact .inr (.inl ⟨h.1,h.2,big.le,EReal.add_lt_top (nt x) (nt y),
          i (l.trans (min_eq_right big.le))⟩)

private theorem upwards (p : downAssumptions f a a c) {x y : L}
    (h : 0 ≤ f x ∧ 0 ≤ f y) :
    ∃ w, (∀ z, sourceRow f a c x y z ↔ z = w) ∧
          (∀ z, altRow f a a c x y z ↔ z = w) := by
  have alt := altNonneg p h
  obtain ⟨_,_,i,m,e,cl,_⟩ := p
  have sr (z : L) : sourceRow f a c x y z ↔ invValue f (f x+f y) z := by
    simp only [sourceRow,ite_eq_left h]
  have v := cl x y (.inr h)
  rw [max_eq_left (e.le.trans (add_nonneg h.1 h.2))] at v
  rcases v with ⟨w,hw⟩|big
  · have l := min_eq_left ((hw ▸ m (bot_le : (⊥ : L) ≤ w)) : f x+f y ≤ f ⊥)
    refine ⟨w,fun z => ?_,fun z => ?_⟩
    · rw [sr,invIn _ (show f x+f y ∈ Set.range f from ⟨w,hw⟩),← hw,i.eq_iff]
    · rw [alt,l,← hw,i.eq_iff]
  · refine ⟨⊥,fun z => ?_,fun z => ?_⟩
    · rw [sr,invOver m i big,i.eq_iff]
    · rw [alt,min_eq_right big.le,i.eq_iff]


private theorem altElse (e : f a = 0) (i : Function.Injective f) {x y : L}
    (h : ¬ (0 ≤ f x ∧ 0 ≤ f y)) (z : L) :
    altRow f a a c x y z ↔ f z = max (f x) (f y) := by
  constructor
  · rintro (⟨g,_⟩|⟨u,v,_⟩|⟨g,rfl⟩|⟨g,rfl⟩|⟨g,rfl⟩)
    · rcases g with g|⟨g,_⟩
      · exact (h g).elim
      · exact (h ⟨e.ge.trans g.1.1,e.ge.trans g.2.1⟩).elim
    · exact (h ⟨u,v⟩).elim
    · rcases g with ⟨p,q⟩|⟨p,q⟩|⟨p,_⟩|⟨_,q⟩|⟨p,_⟩
      · exact (le_antisymm (le_max_of_le_left p.1) (max_le p.2 q))
      · exact (le_antisymm (le_max_of_le_right q.1) (max_le p q.2))
      · exact (h ⟨p.1.1,p.2.1⟩).elim
      · exact (q.1.not_ge (q.2.1.le.trans e.le)).elim
      · exact (p.1.not_ge (p.2.1.le.trans e.le)).elim
    · apply Eq.symm
      apply max_eq_left
      rcases g with ⟨p,q⟩|⟨p,q⟩|⟨_,q⟩|⟨_,_,q⟩
      · exact q.trans p
      · exact q.trans p.1
      · exact q
      · exact q
    · apply Eq.symm
      apply max_eq_right
      rcases g with ⟨p,q⟩|⟨p,q⟩|⟨_,q⟩|⟨_,_,q⟩
      · exact p.trans q
      · exact p.trans q.1
      · exact q
      · exact q
  · intro l
    rcases le_total (f y) (f x) with yx|xy
    · have zx := i (l.trans (max_eq_left yx))
      refine .inr (.inr (.inr (.inl ⟨?_,zx⟩)))
      rw [e]
      rcases le_total 0 (f x) with u|u
      · exact .inl ⟨u,le_of_not_ge (fun v => h ⟨u,v⟩)⟩
      · exact pickHi (t:=f c) u yx
    · have zy := i (l.trans (max_eq_right xy))
      refine .inr (.inr (.inr (.inr ⟨?_,zy⟩)))
      rw [e]
      rcases le_total 0 (f y) with u|u
      · exact .inl ⟨le_of_not_ge (fun v => h ⟨v,u⟩),u⟩
      · rcases pickHi (t:=f c) u xy with ⟨aa,bb⟩|⟨aa,bb⟩|⟨⟨aa,bb⟩,cc⟩|⟨aa,bb,cc⟩
        · exact .inl ⟨bb,aa⟩
        · exact .inr (.inl ⟨bb,aa⟩)
        · exact .inr (.inr (.inl ⟨⟨bb,aa⟩,cc⟩))
        · exact .inr (.inr (.inr ⟨bb,aa,cc⟩))

omit [Lattice L] [BoundedOrder L] in
private theorem haveLow (ca : f c ≤ f a) (x y : L) :
    ((f x < f c ∧ f y < f c) ∨ (f x < f c ∧ f c ≤ f y ∧ f y < f a) ∨
      (f c ≤ f x ∧ f x < f a ∧ f y < f c)) ↔ lowPair (f a) (f c) (f x) (f y) := by
  constructor
  · rintro (⟨l,r⟩|⟨l,_,r⟩|⟨_,l,r⟩)
    · exact ⟨l.trans_le ca,r.trans_le ca,.inl l⟩
    · exact ⟨l.trans_le ca,r,.inl l⟩
    · exact ⟨l,r.trans_le ca,.inr r⟩
  · rintro ⟨xa,ya,h⟩
    rcases lt_or_ge (f x) (f c) with l|l
    · rcases lt_or_ge (f y) (f c) with r|r
      · exact .inl ⟨l,r⟩
      · exact .inr (.inl ⟨l,r,ya⟩)
    · exact .inr (.inr ⟨l,xa,h.resolve_left l.not_gt⟩)

omit [BoundedOrder L] in
private theorem mixVal (e : f a = 0) {x y : L} (g : mixDown f a x y) :
    max (f x) (f y) = f a := by
  rcases g with ⟨p,q⟩|⟨p,q⟩|⟨_,z,_,l,r,_⟩|⟨⟨z,_,l,r,_⟩,_⟩
  · exact le_antisymm (max_le p.le (q.2.trans e.ge)) (le_max_of_le_right q.1)
  · exact le_antisymm (max_le (p.2.trans e.ge) q.le) (le_max_of_le_left p.1)
  · exact (r.not_ge (e.ge.trans l.le)).elim
  · exact (r.not_ge (e.ge.trans l.le)).elim


private theorem remaining (p : downAssumptions f a a c)
    (ag : ∀ x y, lowPair (f a) (f c) (f x) (f y) → x = y)
    {x y : L} (h : ¬ (0 ≤ f x ∧ 0 ≤ f y)) :
    ∃ w, (∀ z, sourceRow f a c x y z ↔ z = w) ∧
      (∀ z, altRow f a a c x y z ↔ z = w) := by
  obtain ⟨_,ac,i,m,e,_⟩ := p
  have mbr : max (f x) (f y) ∈ Set.range f := by
    rcases le_total (f x) (f y) with l|l
    · exact ⟨y,(max_eq_right l).symm⟩
    · exact ⟨x,(max_eq_left l).symm⟩
  obtain ⟨w,hw⟩ := mbr
  have noBox : ¬(box (f a) 0 (f x) (f y) ∧ cmp x a ∧ cmp y a) :=
    fun t => h ⟨e.ge.trans t.1.1.1,e.ge.trans t.1.2.1⟩
  refine ⟨w,fun z => ?_,fun z => by rw [altElse e i h,←hw,i.eq_iff]⟩
  simp only [sourceRow,ite_eq_right h,ite_eq_right noBox]
  split
  next g =>
    have wa : w = a := by
      apply i
      rw [hw]
      rcases g with v|v|⟨_,v⟩|⟨v,_⟩
      · exact mixVal e (.inl v)
      · exact mixVal e (.inr (.inl v))
      · exact (v.2.1.not_ge (e.ge.trans v.1.le)).elim
      · exact (v.2.1.not_ge (e.ge.trans v.1.le)).elim
    rw [wa]
  next =>
    split
    next g =>
      have mm : min (f x) (f y) = max (f x) (f y) := by rw [ag x y ((haveLow (m ac) x y).mp g),min_self,max_self]
      rw [mm,invIn _ ⟨w,hw⟩,←hw,i.eq_iff]
    next =>
      rw [invIn _ ⟨w,hw⟩,←hw,i.eq_iff]


private theorem oldSrc (p : downAssumptions f a a c) {r : EReal → L}
    (iv : downInv f r) {x y w : L}
    (sr : ∀ z, sourceRow f a c x y z ↔ z = w)
    (ar : ∀ z, altRow f a a c x y z ↔ z = w) :
    downOriginal f r a c x y w := by
  have mt (v : EReal) (g : invValue f v w) : w = r v := by
    rcases g with e|⟨n,u⟩
    · exact (iv.1 w).symm.trans (congrArg r e)
    · exact u.unique (iv.2 v n)
  obtain ⟨_,ac,i,m,e,_⟩ := p
  have sw := (sr w).mpr rfl
  have ph (hp : 0 ≤ f x ∧ 0 ≤ f y) : w = r (f x + f y) := by
    simp only [sourceRow,ite_eq_left hp] at sw
    exact mt _ sw
  have ga0 (v : EReal) (g : ga f a v) : False := g.2.1.not_ge (e.ge.trans g.1.le)
  refine ⟨?_,ph,?_,?_,?_,?_⟩
  · by_cases hp : (0 ≤ f x ∧ 0 ≤ f y) ∨
        (inDown (f a) (f x) ∧ inDown (f a) (f y) ∧ related x a ∧ related y a) ∨
        mixDown f a x y ∨ lowPair (f a) (f c) (f x) (f y)
    · rcases hp with g|g|g|g
      · exact .inl g
      · exact .inr (.inl g)
      · exact .inr (.inr (.inl g))
      · exact .inr (.inr (.inr (.inl g)))
    · exact .inr (.inr (.inr (.inr hp)))
  · rintro ⟨u,v,_⟩
    have l := e.ge.trans u.1
    have k := e.ge.trans v.1
    rw [max_eq_left (e.le.trans (add_nonneg l k))]
    exact ph ⟨l,k⟩
  · intro g
    have no : ¬(0 ≤ f x ∧ 0 ≤ f y) := by
      intro t
      rcases g with ⟨l,_⟩|⟨_,l⟩|⟨_,z,_,l,s,_⟩|⟨⟨z,_,l,s,_⟩,_⟩
      · exact l.not_ge (e.le.trans t.1)
      · exact l.not_ge (e.le.trans t.2)
      · exact s.not_ge (e.ge.trans l.le)
      · exact s.not_ge (e.ge.trans l.le)
    exact i (((altElse e i no w).mp ((ar w).mpr rfl)).trans (mixVal e g))
  · intro g
    have l := g.1
    have t := g.2.1
    simp only [sourceRow] at sw
    split at sw
    next u => exact (l.not_ge (e.le.trans u.1)).elim
    next =>
      split at sw
      next u => exact (l.not_ge u.1.1.1).elim
      next =>
        split at sw
        next q =>
          rcases q with ⟨_,r⟩|⟨r,_⟩|⟨r,_⟩|⟨_,r⟩
          · exact (t.not_ge r.1).elim
          · exact (l.not_ge r.1).elim
          · exact (l.not_ge r.1).elim
          · exact (t.not_ge r.1).elim
        next =>
          split at sw
          next => exact mt _ sw
          next u => exact (u ((haveLow (m ac) x y).mpr g)).elim
  · intro h
    simp only [sourceRow] at sw
    split at sw
    next u => exact (h (.inl u)).elim
    next =>
      split at sw
      next u => exact (h (.inl ⟨e.ge.trans u.1.1.1,e.ge.trans u.1.2.1⟩)).elim
      next =>
        split at sw
        next q =>
          rcases q with g|g|⟨_,v⟩|⟨v,_⟩
          · exact (h (.inr (.inr (.inl (.inl g))))).elim
          · exact (h (.inr (.inr (.inl (.inr (.inl g)))))).elim
          · exact (ga0 _ v).elim
          · exact (ga0 _ v).elim
        next =>
          split at sw
          next u => exact (h (.inr (.inr (.inr ((haveLow (m ac) x y).mp u))))).elim
          next => exact mt _ sw


private theorem oldOther (p : downAssumptions f a a c) {r : EReal → L}
    (iv : downInv f r) {x y w : L}
    (ar : ∀ z, altRow f a a c x y z ↔ z = w) :
    downOther f r a a c x y w := by
  have faIff (v : EReal) : v ∈ faSet f a ↔ fa f a v := by
    constructor
    · rintro ⟨k,rfl,l,h,s⟩
      exact ⟨l,h,k,rfl,s⟩
    · rintro ⟨l,h,k,rfl,s⟩
      exact ⟨k,rfl,l,h,s⟩
  have E := (ar w).mpr rfl
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rcases E with ⟨v,hw⟩|⟨u,v,l,g,_⟩|⟨q,_⟩|⟨xx,_⟩|⟨yy,_⟩
    · exact .inl ⟨by simpa only [inDown,box,inBand,Audit.A9817s2.cmp,related,and_assoc] using v,w,hw⟩
    · exact .inr (.inl ⟨u,v,l,g⟩)
    · exact .inr (.inr (.inl (by simpa only [inDown,inUp,box,inBand,Set.mem_Icc,
        Audit.A9817s2.cmp,related,faIff,and_assoc] using q)))
    · exact .inr (.inr (.inr (.inl (by simpa only [box,inBand,Set.mem_Icc,and_assoc] using xx))))
    · exact .inr (.inr (.inr (.inr (by simpa only [box,inBand,Set.mem_Icc,and_assoc] using yy))))
  · rintro ⟨u,v,hv⟩
    have t : v = w := (ar v).mp (.inl ⟨by simpa only [inDown,box,inBand,Audit.A9817s2.cmp,related,and_assoc] using u,hv⟩)
    exact t.symm.trans ((iv.1 v).symm.trans (congrArg r hv))
  · rintro ⟨l,u,lo,hi⟩
    exact ((ar ⊥).mp (.inr (.inl ⟨l,u,lo,hi,rfl⟩))).symm
  · intro q
    exact ((ar a).mp (.inr (.inr (.inl ⟨by simpa only [inDown,inUp,box,inBand,Set.mem_Icc,
        Audit.A9817s2.cmp,related,faIff,and_assoc] using q,rfl⟩)))).symm
  · intro q
    exact ((ar x).mp (.inr (.inr (.inr (.inl ⟨by simpa only [box,inBand,Set.mem_Icc,and_assoc] using q,rfl⟩))))).symm
  · intro q
    exact ((ar y).mp (.inr (.inr (.inr (.inr ⟨by simpa only [box,inBand,Set.mem_Icc,and_assoc] using q,rfl⟩))))).symm


theorem solution : Audit.A9817.claim_2 ↔ Audit.A9817s2.claim_1 := by
  constructor
  · intro h K l o g e u v p x y
    obtain ⟨ea,ag⟩ := liftParts h p
    subst e
    by_cases r : 0 ≤ g x ∧ 0 ≤ g y
    · exact upwards (agreeHyp.mpr p) r
    · exact remaining (agreeHyp.mpr p) ag r
  · intro h K l o nt e u v g r p iv x y
    have p' := agreeHyp.mp p
    obtain ⟨w,_,cw⟩ := h K g e u v p' e u
    have eu := newAt p' cw
    subst e
    obtain ⟨z,sz,az⟩ := h K g u u v p' x y
    exact ⟨z,oldSrc p iv sz az,oldOther p iv az⟩

end Sub.S10846
