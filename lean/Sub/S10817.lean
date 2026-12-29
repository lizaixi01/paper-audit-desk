import Audit.A9817
import Audit.A9817s1
import Mathlib.Data.EReal.Operations
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.LatticeIntervals
import Mathlib.Order.Interval.Set.OrderEmbedding
import Mathlib.Order.CompleteLatticeIntervals

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10817

open Audit.A9817 Audit.A9817s1 Set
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
    upAssumptions f b a c ↔ hypotheses f b a c := by
  constructor
  · rintro ⟨p,q,i,m,e,cl,ct,cr,co,s⟩
    refine ⟨p,q,i,m,e,fun x y => ⟨cl x y,?_,cr x y,co x y,s x y⟩⟩
    rintro reg ⟨z,l,r⟩
    exact ct _ _ reg ⟨z,(agreeSumm _ _).mpr l,(agreeSumm _ _).mpr r⟩
  · rintro ⟨p,q,i,m,e,h⟩
    refine ⟨p,q,i,m,e,fun x y => (h x y).1,?_,fun x y => (h x y).2.2.1,
        fun x y => (h x y).2.2.2.1,fun x y => (h x y).2.2.2.2⟩
    rintro x y reg ⟨z,l,r⟩
    exact (h x y).2.1 reg ⟨z,(agreeSumm _ _).mp l,(agreeSumm _ _).mp r⟩

private theorem oldEnd {r : EReal → L}
    (p : upAssumptions f b a c) {w : L} (t : upOther f r a c b ⊤ w) : b = ⊤ := by
  obtain ⟨ba,ac,i,m,fb,_⟩ := p
  have ta : f a ≤ f ⊤ := m le_top
  have ab : inUp (f a) (f b) := ⟨fb.ge,m ba⟩
  have wx : w = b := t.2.2.2.2.1 (Or.inl ⟨fb.le,fb.ge.trans (m le_top)⟩)
  have wa : w = a := t.2.2.2.1 (Or.inr (Or.inr (Or.inl ⟨ab,ta⟩)))
  have ba' : b = a := wx.symm.trans wa
  exact wx.symm.trans (t.2.2.2.2.2 (Or.inr (Or.inl
    ⟨⟨(congrArg f ba').ge, m (ba.trans ac)⟩,m le_top⟩)))

private theorem newEnd (p : hypotheses f b a c) {w : L}
    (t : ∀ z, altRow f a c b ⊤ z ↔ z = w) : b = ⊤ := by
  obtain ⟨ba,ac,i,m,fb,_⟩ := p
  have ta : f a ≤ f ⊤ := m le_top
  have ab : inBand 0 (f a) (f b) := ⟨fb.ge,m ba⟩
  have bw : b = w := (t b).mp (.inr (.inr (.inr (.inl
    ⟨.inl ⟨fb.le,fb.ge.trans (m le_top)⟩,rfl⟩))))
  have aw : a = w := (t a).mp (.inr (.inr (.inl
    ⟨.inr (.inr (.inl ⟨ab,ta⟩)),rfl⟩)))
  have ba' : b = a := bw.trans aw.symm
  have tw : (⊤:L) = w := (t ⊤).mp (.inr (.inr (.inr (.inr
    ⟨.inr (.inl ⟨⟨(congrArg f ba').ge,m (ba.trans ac)⟩,m le_top⟩),rfl⟩))))
  exact bw.trans tw.symm


private theorem liftEnd (h : Audit.A9817.claim_1) (p : hypotheses f b a c) :
    b = ⊤ := by
  obtain ⟨ba,ac,i,m,fb,_⟩ := p
  let d := f ⊤
  have hd : 0 ≤ d := fb.ge.trans (m le_top)
  let _ : Fact ((0:EReal) ≤ d) := ⟨hd⟩
  let J := Set.Icc (0:EReal) d
  let l : J := ⟨0,le_rfl,hd⟩
  let u : J := ⟨d,hd,le_rfl⟩
  let A : J := ⟨f a,fb.ge.trans (m ba),m le_top⟩
  let C : J := ⟨f c,fb.ge.trans (m (ba.trans ac)),m le_top⟩
  let g : J → EReal := Subtype.val
  have gm : Monotone g := fun _ _ h => h
  have hJ : upAssumptions g l A C := by
    refine ⟨A.property.1,m ac,Subtype.val_injective,gm,rfl,?_,?_,?_,?_,?_⟩
    · intro x y _
      exact .inl ⟨⟨_,le_min (add_nonneg x.property.1 y.property.1) A.property.1,
        (min_le_right _ _).trans A.property.2⟩,rfl⟩
    · exact fun x y _ _ => le_total x y
    · exact fun x y _ _ _ _ => le_total x y
    · exact fun x y _ => le_total x y
    · exact fun _ _ _ _ _ _ _ _ z _ => le_total z A
  let r : EReal → J := fun v => ⟨max 0 (min v d),le_max_left _ _,
    max_le hd (min_le_right _ _)⟩
  have hi : upInv g r := by
    constructor
    · intro x
      exact Subtype.ext ((congrArg (max 0) (min_eq_left x.property.2)).trans
        (max_eq_right x.property.1))
    · intro v hv
      rcases lt_or_ge v 0 with e|e
      · have eq : {x : J | v < g x} = Set.univ :=
          Set.eq_univ_of_forall fun x => e.trans_le x.property.1
        have re : r v = ⊥ := by
          apply Subtype.ext
          exact (max_eq_left ((min_le_left v d).trans e.le)).trans (Set.Icc.coe_bot _ _).symm
        rw [eq,re]; exact isGLB_univ
      · have dv : d < v := lt_of_not_ge fun q => hv ⟨⟨v,e,q⟩,rfl⟩
        have eq : {x : J | v < g x} = ∅ := Set.eq_empty_of_forall_notMem
          (fun x h => (dv.not_ge (le_trans (le_of_lt h) x.property.2)))
        have re : r v = ⊤ := by
          apply Subtype.ext
          exact ((congrArg (max 0) (min_eq_right dv.le)).trans
            (max_eq_right hd)).trans (Set.Icc.coe_top _ _).symm
        rw [eq,re]; exact isGLB_empty
  have eq : l = (⊤ : J) := by
    cases subsingleton_or_nontrivial J with
    | inl ht => exact ht.elim _ _
    | inr ht =>
      obtain ⟨w,_,hw⟩ := h J l A C g r hJ hi l ⊤
      exact oldEnd hJ hw
  exact i (fb.trans ((congrArg g eq).trans (Set.Icc.coe_top _ _)))


private theorem reducedRow (m : Monotone f) (e : f ⊤ = 0)
    (x y z : L) :
    altRow f ⊤ ⊤ x y z ↔ f z = f x + f y ∨ (f x + f y < f ⊥ ∧ z = ⊥) := by
  have n (w : L) : f w ≤ 0 := (m le_top).trans e.le
  have nz (w : L) : 0 ≤ f w → f w = 0 := fun h => le_antisymm (n w) h
  constructor
  · rintro (⟨_,g⟩|⟨_,_,h,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩)
    · exact .inl g
    · exact .inr ⟨h,rfl⟩
    · have q : 0 ≤ f x ∧ 0 ≤ f y := by
        rcases u with ⟨⟨a,b⟩,_⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
        · exact ⟨a.1,b.1⟩
        · exact ⟨e.ge.trans a,b.1⟩
        · exact ⟨a.1,e.ge.trans b⟩
        · exact ⟨a.1,b.1.le⟩
        · exact ⟨a.1.le,b.1⟩
      exact .inl (by rw [nz x q.1,nz y q.2,e,zero_add])
    · have g : 0 ≤ f y := by
        rcases u with ⟨_,b⟩|⟨_,b⟩|⟨a,_⟩|⟨_,b,_⟩
        · exact b
        · exact e.ge.trans b.1
        · exact e.ge.trans a.2.1
        · exact e.ge.trans b
      exact .inl (by rw [nz y g,add_zero])
    · have g : 0 ≤ f x := by
        rcases u with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩|⟨a,_,_⟩
        · exact a
        · exact e.ge.trans a.1
        · exact e.ge.trans a.1.1
        · exact e.ge.trans a
      exact .inl (by rw [nz x g,zero_add])
  · rintro (h|⟨h,q⟩)
    · exact .inl ⟨.inl ⟨n x,n y⟩,h⟩
    · exact .inr (.inl ⟨n x,n y,h,q⟩)

private theorem reducedExists (h : upAssumptions f ⊤ ⊤ ⊤) (x y : L) :
    ∃ w : L, (∀ z, sourceRow f ⊤ ⊤ x y z ↔ z = w) ∧
      (∀ z, altRow f ⊤ ⊤ x y z ↔ z = w) := by
  obtain ⟨_,_,i,m,e,cl,_⟩ := h
  have n (w : L) : f w ≤ 0 := (m le_top).trans e.le
  have ns : f x + f y ≤ f ⊤ := (add_nonpos (n x) (n y)).trans e.ge
  have cl' := cl x y (.inr ⟨n x,n y⟩)
  rw [min_eq_left ns] at cl'
  have sr (z : L) : sourceRow f ⊤ ⊤ x y z ↔ invValue f (f x+f y) z := by
    simp only [sourceRow,ite_eq_left (And.intro (n x) (n y))]
  rcases cl' with ⟨w,hw⟩|lt
  · have nl : ¬ (f x + f y < f ⊥) := not_lt.mpr (hw ▸ m (bot_le : (⊥ : L) ≤ w))
    refine ⟨w,fun z => ?_,fun z => ?_⟩
    · rw [sr,invValue]
      exact ⟨fun g => g.elim (fun u => i (u.trans hw.symm))
        (fun u => (u.1 ⟨w,hw⟩).elim), by rintro rfl; exact .inl hw⟩
    · rw [reducedRow m e]
      exact ⟨fun g => g.elim (fun u => i (u.trans hw.symm))
        (fun u => (nl u.1).elim), by rintro rfl; exact .inl hw⟩
  · have lt' (z : L) := lt.trans_le (m (bot_le : (⊥ : L) ≤ z))
    have no : f x + f y ∉ Set.range f := by rintro ⟨w,hw⟩; exact (lt' w).ne' hw
    have all' : {w | f x + f y < f w} = Set.univ := Set.eq_univ_of_forall lt'
    refine ⟨⊥,fun z => ?_,fun z => ?_⟩
    · rw [sr,invValue,all']
      exact ⟨fun g => g.elim (fun u => (no ⟨z,u⟩).elim)
        (fun u => u.2.unique isGLB_univ), by rintro rfl; exact .inr ⟨no,isGLB_univ⟩⟩
    · rw [reducedRow m e]
      exact ⟨fun g => g.elim (fun u => (no ⟨z,u⟩).elim)
        (fun u => u.2), fun u => .inr ⟨lt,u⟩⟩


private theorem oldViaLocal (p : upAssumptions f ⊤ ⊤ ⊤) {r : EReal → L}
    (i : upInv f r) (x y w : L)
    (sr : ∀ z, sourceRow f ⊤ ⊤ x y z ↔ z = w)
    (ar : ∀ z, altRow f ⊤ ⊤ x y z ↔ z = w) :
    upOriginal f r ⊤ ⊤ x y w ∧ upOther f r ⊤ ⊤ x y w := by
  obtain ⟨_,_,inj,m,e,_⟩ := p
  have n (z : L) : f z ≤ 0 := (m le_top).trans e.le
  have ns : f x + f y ≤ f ⊤ := (add_nonpos (n x) (n y)).trans e.ge
  have g := (sr w).mpr rfl
  simp only [sourceRow,ite_eq_left (And.intro (n x) (n y))] at g
  have val : w = r (f x + f y) := by
    change invValue f (f x+f y) w at g
    rcases g with eq|⟨out,glb⟩
    · exact (i.1 w).symm.trans (congrArg r eq)
    · exact glb.unique (i.2 _ out)
  constructor
  · refine ⟨.inl ⟨n x,n y⟩,fun _ => val,fun _ => ?_,?_,?_,?_⟩
    · rw [min_eq_left ns]; exact val
    · rintro (⟨g,_⟩|⟨_,g⟩|⟨_,z,hz,pz,_⟩|⟨⟨z,hz,pz,_⟩,_⟩)
      · exact ((m le_top).not_gt g).elim
      · exact ((m le_top).not_gt g).elim
      · exact ((n z).not_gt pz).elim
      · exact ((n z).not_gt pz).elim
    · exact fun g => ((m le_top).not_gt g.1).elim
    · exact fun g => (g (.inl ⟨n x,n y⟩)).elim
  · refine ⟨?_,fun _ => val,?_,?_,?_,?_⟩
    · have hw := (reducedRow m e x y w).mp ((ar w).mpr rfl)
      rcases hw with hw|hw
      · exact .inl ⟨.inl ⟨n x,n y⟩,w,hw⟩
      · exact .inr (.inl ⟨n x,n y,hw.1⟩)
    · intro hb
      exact ((ar ⊥).mp (.inr (.inl ⟨hb.1,hb.2.1,hb.2.2,rfl⟩))).symm
    · intro ha
      have no (t : EReal) (h : t ∈ faSet f ⊤) : False := by
        obtain ⟨z,_,pos,_⟩ := h
        exact (n z).not_gt pos
      apply Eq.symm
      apply (ar ⊤).mp
      refine .inr (.inr (.inl ⟨?_,rfl⟩))
      rcases ha with h|h|h|h|h
      · exact .inl ⟨⟨h.1,h.2.1⟩,h.2.2⟩
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact (no _ h.2).elim
      · exact (no _ h.1).elim
    · exact fun hx => ((ar x).mp (.inr (.inr (.inr (.inl ⟨by simpa only [box,inBand,Set.mem_Icc,and_assoc] using hx,rfl⟩))))).symm
    · exact fun hy => ((ar y).mp (.inr (.inr (.inr (.inr ⟨by simpa only [box,inBand,Set.mem_Icc,and_assoc] using hy,rfl⟩))))).symm

theorem solution : Audit.A9817.claim_1 ↔ Audit.A9817s1.claim_1 := by
  constructor
  · intro h K l o g e u v p x y
    have e1 := liftEnd h p
    have eu : u = ⊤ := top_unique (e1 ▸ p.1)
    have ev : v = ⊤ := top_unique (eu ▸ p.2.1)
    subst e u v
    exact reducedExists (agreeHyp.mpr p) x y
  · intro h K l o nt e u v g r p i x y
    have p' := agreeHyp.mp p
    obtain ⟨w,_,cw⟩ := h K g e u v p' e ⊤
    have e1 := newEnd p' cw
    have eu : u = ⊤ := top_unique (e1 ▸ p.1)
    have ev : v = ⊤ := top_unique (eu ▸ p.2.1)
    obtain ⟨z,sz,az⟩ := h K g e u v p' x y
    subst e u v
    exact ⟨z,oldViaLocal p i x y z sz az⟩

end Sub.S10817
