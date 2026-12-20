import Mathlib
import Audit.A5075
import Audit.A5075s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5075s15

-- Revalidation of the structural proof in Sub.S8034 originally submitted by ysuny1172.
open Audit.A5075
open Audit.A5075s15 hiding Op
open Set
variable {F U : Audit.A5075.Op} {a b k e : Pt}

theorem bothInc : inc2 F ↔ orderPreserving F := by
  constructor
  · intro p
    exact ⟨fun _ _ _ h => p le_rfl h, fun _ _ _ h => p h le_rfl⟩
  rintro ⟨p,q⟩ x y z w i j
  exact (q z i).trans (p y j)

theorem bothUnit : Uni U e ↔ unitOp U e := by
  constructor
  · intro p
    exact ⟨bothInc.mp p.inc,p.comm,p.assoc,p.unit⟩
  rintro ⟨inc,c,d,u⟩
  exact ⟨⟨c,d,bothInc.mpr inc⟩,u⟩

theorem bothRelax : Zed F k ↔ relaxed F k := by
  constructor
  · intro p
    refine ⟨bothInc.mp p.inc,p.atBot,p.atTop,fun x => ⟨p.absorb x,?_⟩⟩
    exact le_antisymm ((p.inc le_top le_rfl).trans (p.atTop _ le_rfl).le)
      ((p.atBot _ le_rfl).ge.trans (p.inc bot_le le_rfl))
  rintro ⟨inc,lo,hi,absorb⟩
  exact ⟨bothInc.mpr inc,lo,hi,fun x => (absorb x).1⟩

theorem flatZ (p : Zed F k) : separate F k := by
  intro x y l u
  have right := (bothRelax.mp p).2.2.2
  exact ⟨le_antisymm ((p.inc l le_rfl).trans (p.absorb y).le)
       ((right x).2.ge.trans (p.inc le_rfl u)),
    le_antisymm ((p.inc le_rfl l).trans (right y).2.le)
       ((p.absorb x).ge.trans (p.inc u le_rfl))⟩

theorem outsideZ (p : Zed F k) : ∀ x y, cross k x y → F x y = k := by
  rintro x y (⟨l,u⟩|⟨l,u⟩)
  · exact (flatZ p x y l.le u.le).1
  exact (flatZ p y x l.le u.le).2

theorem regularZ (p : Zed F k) (c : cOp F) (a b u v : Pt) : regularOn F a b u v :=
  ⟨c.continuousOn,fun _ _ _ _ _ _ _ _ i j => p.inc i j⟩

theorem lowBlock (p : Zed F k) (c : cOp F)
    (h : ∀ x, x ≤ a → F ⊥ x = x ∧ F x ⊥ = x) (eq : F a a = a) :
    neutralBlock F ⊥ a ⊥ := by
  refine ⟨regularZ p c _ _ _ _,?_,fun x i => h x i.2⟩
  exact fun _ _ i j => ⟨bot_le,(p.inc i.2 j.2).trans eq.le⟩

theorem highBlock (p : Zed F k) (c : cOp F)
    (h : ∀ x, a ≤ x → F ⊤ x = x ∧ F x ⊤ = x) (eq : F a a = a) :
    neutralBlock F a ⊤ ⊤ := by
  refine ⟨regularZ p c _ _ _ _,?_,fun x i => h x i.1⟩
  exact fun _ _ i j => ⟨eq.ge.trans (p.inc i.1 j.1),le_top⟩

theorem sameTail : rawTop F a ↔ productTail F a := by
  constructor
  · intro p x y l u
    obtain ⟨hx,q⟩ := p x y l u
    exact ⟨hx.1,congrArg Subtype.val q⟩
  intro p x y l u
  obtain ⟨hx,q⟩ := p x y l u
  exact ⟨⟨hx,le_top⟩,Subtype.ext q⟩

theorem onlyExcl (A B : Prop) : exclusive A B ↔ onlyOne A B := by
  unfold exclusive onlyOne
  tauto

theorem restriction44 (p : Zed F k) (c : cOp F) (i : k < e) :
    pattern44 F k e ↔ pieces44 F k e := by
  constructor
  · rintro ⟨l,_,_,unit,band,h,_⟩
    exact ⟨fun x hx => l.2.2 x ⟨bot_le,hx⟩,fun x hx => h.2.2 x ⟨hx,le_top⟩,
      fun x u v => (unit x ⟨u,v⟩).1,fun x u v => (unit x ⟨u,v⟩).2,
      fun x y u v w => band x y ⟨u,v⟩ w,flatZ p⟩
  rintro ⟨l,h,t,r,band,_⟩
  exact ⟨lowBlock p c l (p.absorb k),regularZ p c _ _ _ _,regularZ p c _ _ _ _,
    fun x hx => ⟨t x hx.1 hx.2,r x hx.1 hx.2⟩,
    fun x y hx hy => band x y hx.1 hx.2 hy,highBlock p c h (r _ i.le le_rfl),outsideZ p⟩

theorem isMinOne (u : Uni U e) : isMin U e ↔
    (∀ x y, x < e → e < y → U x y = min x y) := by
  constructor
  · exact fun h x y l r => h x y (Or.inl ⟨l,r⟩)
  rintro h x y (⟨l,r⟩|⟨l,r⟩)
  · exact h x y l r
  rw [u.comm,inf_comm]
  exact h y x l r

theorem lowerPoint : U = lower e ↔
    (∀ x y, U x y = if e ≤ x ∧ e ≤ y then max x y else min x y) := by
  simp only [funext_iff,lower,minSide]

theorem secondPoint (S : Audit.A5075.Op) : U = formula316 e a S ↔
    ∀ x y, (U x y).val =
      if x ≤ e ∨ y ≤ e then (min x y).val else highValue a S x y := by
  have pos (x : Pt) : position a x = coord a ⊤ x := by
    apply Subtype.ext
    rfl
  have eq (x y : Pt) : (formula316 e a S x y).val =
      if x ≤ e ∨ y ≤ e then (min x y).val else highValue a S x y := by
    simp only [formula316,topFormula,scaled,highValue,pos]
    split_ifs <;> rfl
  constructor
  · rintro rfl
    exact eq
  intro h
  funext x y
  exact Subtype.ext ((h x y).trans (eq _ _).symm)

-- On the boundary e the closed lower strip in (3.16) is incompatible with neutrality.
theorem stripAtUnit (u : Uni U e) (ie : inner e) (a : Pt) (S : Audit.A5075.Op) :
    U ≠ formula316 e a S := by
  intro z
  have q := u.left ⊤
  rw [z,formula316,ite_eq_left (Or.inl le_rfl),inf_top_eq] at q
  exact ie.2.ne q

theorem minShape (p : Zed F k) (c : cOp F) (u : Uni U e) (ie : inner e) :
    minCases F U k e ↔ k < e ∧ onlyOne
        (pieces44 F k e ∧ ∀ x y, U x y = if e ≤ x ∧ e ≤ y then max x y else min x y)
        (∃ (a : Truth) (S : Audit.A5075.Op), e ≤ a ∧ a < ⊤ ∧ nilSum S ∧
          (∀ x y, (U x y).val =
            if x ≤ e ∨ y ≤ e then (min x y).val else highValue a S x y) ∧
          pieces44 F k e ∧ productTail F a) := by
  have old : ¬(∃ a S T, e ≤ a ∧ a < ⊤ ∧ U = formula316 e a S ∧ jointGenerator S T ∧
      pattern44 F k e ∧ rawTop F a) := by
    rintro ⟨a,S,_,_,_,h,_⟩
    exact stripAtUnit u ie a S h
  have fresh : ¬(∃ (a : Truth) (S : Audit.A5075.Op), e ≤ a ∧ a < ⊤ ∧ nilSum S ∧
      (∀ x y, (U x y).val =
        if x ≤ e ∨ y ≤ e then (min x y).val else highValue a S x y) ∧
      pieces44 F k e ∧ productTail F a) := by
    rintro ⟨a,S,_,_,_,h,_⟩
    exact stripAtUnit u ie a S ((secondPoint S).mpr h)
  rw [minCases,onlyExcl]
  simp only [onlyOne,old,fresh,or_false,and_false,not_false_eq_true,and_true]
  exact and_congr_right fun i =>
    (and_congr lowerPoint (restriction44 p c i)).trans and_comm

-- We can replace the distributivity predicate with an arbitrary P
-- and transport the two conditional classifications for the same F,U,k,e.
theorem transport15 (F U : Audit.A5075.Op) (k e : Pt) (P : Prop) :
    (Zed F k → cOp F → Uni U e → inner e → isMin U e → weakC U e →
      (P ↔ minCases F U k e)) ↔
    (relaxed F k → Continuous (Function.uncurry F) → ⊥ < e → e < ⊤ →
      unitOp U e → weakCont U e → (∀ x y, x < e → e < y → U x y = min x y) →
      (P ↔ k < e ∧ onlyOne
          (pieces44 F k e ∧ ∀ x y, U x y = if e ≤ x ∧ e ≤ y then max x y else min x y)
          (∃ (a : Truth) (S : Audit.A5075.Op), e ≤ a ∧ a < ⊤ ∧ nilSum S ∧
            (∀ x y, (U x y).val =
              if x ≤ e ∨ y ≤ e then (min x y).val else highValue a S x y) ∧
            pieces44 F k e ∧ productTail F a))) := by
  apply imp_congr_ctx bothRelax
  intro relaxedF
  apply imp_congr_ctx Iff.rfl
  intro c
  have p := bothRelax.mpr relaxedF
  constructor
  · intro h l r v w
    have t := bothUnit.mpr v
    exact (imp_congr (isMinOne t) (iff_congr Iff.rfl (minShape p c t ⟨l,r⟩))).mp
      (fun minU => h t ⟨l,r⟩ minU w)
  intro h t ie m w
  exact (imp_congr (isMinOne t) (iff_congr Iff.rfl (minShape p c t ie))).mpr
    (h ie.1 ie.2 (bothUnit.mp t) w) m

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5075.claim_15 ↔ Audit.A5075s15.claim_1 := by
  unfold Audit.A5075.claim_15 Audit.A5075s15.claim_1
  apply forall_congr'
  intro F
  conv_rhs => rw [forall_comm]
  exact forall_congr' fun k => forall_congr' fun U => forall_congr' fun e =>
    transport15 F U k e (CDl F U)

end Sub.S5075s15
