import Mathlib
import Audit.A5075
import Audit.A5075s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5075s12

-- Revalidation of the structural proof in Sub.S8032 originally submitted by ysuny1172.
open Audit.A5075
open Audit.A5075s12 hiding Op

variable {F U D : Audit.A5075.Op} {a b k e x y : Pt}

theorem orderBoth : inc2 F ↔ orderPreserving F := by
  constructor
  · intro p
    exact ⟨fun _ _ _ h => p le_rfl h, fun _ _ _ h => p h le_rfl⟩
  rintro ⟨p,q⟩ x y z w i j
  exact (q z i).trans (p y j)

theorem sameUnit : Uni U e ↔ unitOp U e := by
  constructor
  · intro p
    exact ⟨orderBoth.mp p.inc,p.comm,p.assoc,p.unit⟩
  rintro ⟨inc,c,d,u⟩
  exact ⟨⟨c,d,orderBoth.mpr inc⟩,u⟩

theorem sameNorm : cNorm D ↔ normC D :=
  and_congr sameUnit Iff.rfl

theorem sameConorm : cConorm D ↔ conormC D :=
  and_congr sameUnit Iff.rfl

theorem sameNull : Null F k ↔ relaxed F k ∧ (∀ x y, F x y = F y x) ∧
    (∀ x y z, F (F x y) z = F x (F y z)) := by
  constructor
  · intro p
    exact ⟨⟨orderBoth.mp p.inc,p.atBot,p.atTop,fun x => ⟨p.absorb x,p.rightAbsorb x⟩⟩,
      p.comm,p.assoc⟩
  rintro ⟨⟨inc,lo,hi,_⟩,c,d⟩
  exact ⟨⟨c,d,orderBoth.mpr inc⟩,lo,hi⟩

theorem sameScale (a b : Pt) (D : Audit.A5075.Op) (x y : Pt) :
    stretch a b D x y =
      (grid a b (D (coord a b x) (coord a b y)) : ℝ) := by
  have h (z : Pt) : localArg a b z = coord a b z := by
    apply Subtype.ext
    simp only [localArg,coord,clip,Set.projIcc]
  rw [stretch,h,h,coe_grid]

theorem agreeBlock (i : a < b) : block F a b D ↔
    ∀ x y : Pt, a ≤ min x y → max x y ≤ b → (F x y : ℝ) = stretch a b D x y := by
  constructor
  · intro h x y l r
    rw [sameScale,h.value (le_min_iff.mp l).1 (max_le_iff.mp r).1
      (le_min_iff.mp l).2 (max_le_iff.mp r).2]
  intro h x y
  obtain ⟨l,r⟩ := grid_mem i.le x
  obtain ⟨s,t⟩ := grid_mem i.le y
  apply Subtype.ext
  have v := h _ _ (le_min l s) (max_le r t)
  rwa [sameScale,coord_grid i,coord_grid i] at v

theorem sortedVal (p : Null F k) (x y : Pt) :
    F x y = F (min x y) (max x y) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,max_eq_right h]
  rw [min_eq_right h,max_eq_left h,p.comm]

theorem flatEvery (p : Null F k) : flatCross F k := by
  intro x y l r
  rw [sortedVal p]
  exact le_antisymm ((p.inc l le_rfl).trans (p.absorb _).le)
    ((p.rightAbsorb _).ge.trans (p.inc le_rfl r))

theorem lowEvery (p : Null F k) (u : cConorm D)
    (bl : block F e k D) : lowCross F e k := by
  intro x y l r s
  have a : F e (max x y) = max x y := by
    obtain ⟨v,hv⟩ := grid_surj r s
    rw [← hv]
    have q := bl ⊥ v
    rwa [grid_left,u.1.left] at q
  rw [sortedVal p]
  exact le_antisymm ((p.inc l le_rfl).trans a.le)
    ((p.atBot _ s).ge.trans (p.inc bot_le le_rfl))

theorem leftFixed (h : cNorm D) : D ⊥ ⊥ = ⊥ :=
  bot_unique ((h.1.inc le_rfl le_top).trans (h.1.unit _).le)

theorem rightFixed (h : cConorm D) : D ⊤ ⊤ = ⊤ :=
  top_unique ((h.1.unit _).ge.trans (h.1.inc le_rfl bot_le))

theorem endBlock (h : block F a b D) (d : D ⊤ ⊤ = ⊤) : F b b = b := by
  have z := h ⊤ ⊤
  rwa [d,grid_right] at z

theorem buildBlock (i : a < b) (p : F a a = a) (d : D ⊥ ⊥ = ⊥)
    (h : ∀ x y : Pt, a ≤ min x y → max x y ≤ b → a < max x y →
      (F x y : ℝ) = stretch a b D x y) : block F a b D := by
  apply (agreeBlock i).mpr
  intro x y l r
  rcases lt_or_ge a (max x y) with z|z
  · exact h x y l r z
  have hx := ((le_min_iff.mp l).1).antisymm (max_le_iff.mp z).1
  have hy := ((le_min_iff.mp l).2).antisymm (max_le_iff.mp z).2
  subst x y
  have ha := coord_grid i ⊥
  rw [grid_left] at ha
  rw [sameScale,p,ha,d,grid_left]

theorem isLowerShape : U = lower e ↔
    (∀ x y, U x y = if e ≤ min x y then max x y else min x y) := by
  rw [funext_iff]
  simp only [funext_iff,lower,minSide,le_min_iff]

theorem isUpperShape : U = formula318 e ↔
    (∀ x y, U x y =
      if max x y ≤ e then min x y
      else if e ≤ min x y then max x y
      else if (x = ⊤ ∧ y ≠ ⊥) ∨ (x ≠ ⊥ ∧ y = ⊤) then ⊤ else min x y) := by
  simp only [funext_iff,formula318,max_le_iff,le_min_iff]

theorem lowerTranslation (p : Null F k) (ik : inner k) (ie : inner e) :
    (k < e ∧ U = lower e ∧ threeHigh F k e) ↔ lowerForm F U k e := by
  constructor
  · rintro ⟨i,h,S,T,R,s,t,r,bl,bm,bu,flat,mid⟩
    refine ⟨i,S,T,R,sameConorm.mp s,sameNorm.mp t,sameNorm.mp r,
      isLowerShape.mp h,?_⟩
    intro x y
    split_ifs with a b c d
    · exact (agreeBlock ik.1).mp bl _ _ bot_le a
    · exact (agreeBlock i).mp bm _ _ b.1 b.2
    · exact (agreeBlock ie.2).mp bu _ _ c le_top
    · exact congrArg Subtype.val (flat _ _ d.1 d.2)
    · have l : k ≤ min x y := le_of_not_ge fun z => d ⟨z,(not_le.mp a).le⟩
      have u : e < max x y := not_le.mp fun z => b ⟨l,z⟩
      exact congrArg Subtype.val (mid _ _ l (not_le.mp c) u)
  rintro ⟨i,S,T,R,s,t,r,h,w⟩
  have st := sameNorm.mpr t
  have sr := sameNorm.mpr r
  have bl : block F ⊥ k S := by
    apply (agreeBlock ik.1).mpr
    intro x y _ a
    rw [w,ite_eq_left a]
  have bm : block F k e T := by
    apply buildBlock i (p.absorb k) (leftFixed st)
    intro x y l u j
    rw [w,ite_eq_right j.not_ge,ite_eq_left (And.intro l u)]
  have bu : block F e ⊤ R := by
    apply buildBlock ie.2 (endBlock bm (st.1.unit _)) (leftFixed sr)
    intro x y l _ j
    rw [w,ite_eq_right (i.trans j).not_ge,ite_eq_right (fun b => j.not_ge b.2),ite_eq_left l]
  refine ⟨i,isLowerShape.mpr h,S,T,R,sameConorm.mpr s,st,sr,bl,bm,bu,flatEvery p,?_⟩
  intro x y l m u
  change k ≤ min x y at l
  change min x y < e at m
  change e < max x y at u
  apply Subtype.ext
  rw [w,ite_eq_right (i.trans u).not_ge,ite_eq_right (fun b => u.not_ge b.2),ite_eq_right m.not_ge]
  split_ifs with d
  · exact congrArg Subtype.val (le_antisymm l d.1)
  · rfl

theorem upperTranslation (p : Null F k) (ik : inner k) (ie : inner e) :
    (e < k ∧ U = formula318 e ∧ threeLow F e k) ↔ upperForm F U k e := by
  constructor
  · rintro ⟨i,h,S,T,R,s,t,r,bl,bm,bu,low,flat⟩
    refine ⟨i,S,T,R,sameConorm.mp s,sameConorm.mp t,sameNorm.mp r,
      isUpperShape.mp h,?_⟩
    intro x y
    split_ifs with a b c d
    · exact (agreeBlock ie.1).mp bl _ _ bot_le a
    · exact (agreeBlock i).mp bm _ _ b.1 b.2
    · exact (agreeBlock ik.2).mp bu _ _ c le_top
    · exact congrArg Subtype.val (low _ _ d.1 d.2.1 d.2.2)
    · have u : k ≤ max x y := by
        by_contra! r
        exact d ⟨le_of_not_ge (fun z => b ⟨z,r.le⟩),(not_le.mp a).le,r.le⟩
      exact congrArg Subtype.val (flat _ _ (not_le.mp c).le u)
  rintro ⟨i,S,T,R,s,t,r,h,w⟩
  have ss := sameConorm.mpr s
  have st := sameConorm.mpr t
  have sr := sameNorm.mpr r
  have bl : block F ⊥ e S := by
    apply (agreeBlock ie.1).mpr
    intro x y _ a
    rw [w,ite_eq_left a]
  have bm : block F e k T := by
    apply buildBlock i (endBlock bl (rightFixed ss)) (st.1.unit _)
    intro x y l u j
    rw [w,ite_eq_right j.not_ge,ite_eq_left (And.intro l u)]
  have bu : block F k ⊤ R := by
    apply buildBlock ik.2 (p.absorb k) (leftFixed sr)
    intro x y l _ j
    rw [w,ite_eq_right (i.trans j).not_ge,ite_eq_right (fun b => j.not_ge b.2),ite_eq_left l]
  exact ⟨i,isUpperShape.mpr h,S,T,R,ss,st,sr,bl,bm,bu,lowEvery p st bm,flatEvery p⟩

-- The second case uses the same closed lower strip in both readings.
theorem shape316 (S : Audit.A5075.Op) : U = formula316 e a S ↔
    ∀ x y, (U x y).val =
      if min x y ≤ e then (min x y).val
      else if a ≤ min x y then stretch a ⊤ S x y
      else (max x y).val := by
  have form (x y : Pt) : (formula316 e a S x y).val =
      if min x y ≤ e then (min x y).val
      else if a ≤ min x y then stretch a ⊤ S x y
      else (max x y).val := by
    simp only [min_le_iff,le_min_iff,sameScale,formula316,topFormula,scaled]
    split_ifs <;> rfl
  constructor
  · rintro rfl
    exact form
  intro h
  funext x y
  exact Subtype.ext ((h x y).trans (form _ _).symm)

-- At (e,1) the first piece returns e, whereas neutrality requires 1.
-- This excludes exactly the same case under the shared premises.
theorem neutralStrip (u : Uni U e) (ie : inner e) (a : Pt) (S : Audit.A5075.Op) :
    U ≠ formula316 e a S := by
  intro h
  have q := u.left ⊤
  rw [h,formula316,ite_eq_left (Or.inl le_rfl),inf_top_eq] at q
  exact ie.2.ne q

theorem translateCases (p : Null F k) (u : Uni U e) (ik : inner k) (ie : inner e) :
    conjCases F U k e ↔ lowerForm F U k e ∨ splitForm F U k e ∨ upperForm F U k e := by
  unfold conjCases
  apply or_congr (lowerTranslation p ik ie)
  rw [or_iff_right (show ¬(k < e ∧ ∃ a S T, e ≤ a ∧ a < ⊤ ∧ U = formula316 e a S ∧
    fourHigh F k e a T ∧ jointGenerator S T) from by
      rintro ⟨_,a,S,_,_,_,h,_⟩
      exact neutralStrip u ie a S h)]
  rw [or_iff_right (show ¬ splitForm F U k e from by
    rintro ⟨_,a,_,_,_,S,_,_,_,_,_,_,h,_⟩
    exact neutralStrip u ie a S ((shape316 S).mpr h))]
  exact upperTranslation p ik ie

-- Local transport before quantifying the operation. The left side P
-- may be any property; the argument does not use a truth value for it.
theorem transport12 (F U : Audit.A5075.Op) (k e : Pt) (P : Prop) :
    (Null F k → cOp F → inner k → Uni U e → inner e → weakC U e →
      U ⊤ ⊥ = ⊥ → (P ↔ conjCases F U k e)) ↔
    (⊥ < k → k < ⊤ → ⊥ < e → e < ⊤ →
      relaxed F k → (∀ x y, F x y = F y x) → (∀ x y z, F (F x y) z = F x (F y z)) →
      Continuous (Function.uncurry F) → unitOp U e → weakCont U e → U ⊤ ⊥ = ⊥ →
      (P ↔ lowerForm F U k e ∨ splitForm F U k e ∨ upperForm F U k e)) := by
  constructor
  · intro old lk hk le he r c d cf t
    have p := sameNull.mpr ⟨r,c,d⟩
    have u := sameUnit.mpr t
    refine (imp_congr Iff.rfl (imp_congr Iff.rfl (iff_congr Iff.rfl
      (translateCases p u ⟨lk,hk⟩ ⟨le,he⟩)))).mp ?_
    exact old p cf ⟨lk,hk⟩ u ⟨le,he⟩
  intro other p cf ik u ie
  obtain ⟨r,c,d⟩ := sameNull.mp p
  refine (imp_congr Iff.rfl (imp_congr Iff.rfl (iff_congr Iff.rfl
    (translateCases p u ik ie)))).mpr ?_
  exact other ik.1 ik.2 ie.1 ie.2 r c d cf (sameUnit.mp u)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5075.claim_12 ↔ Audit.A5075s12.claim_1 := by
  unfold Audit.A5075.claim_12 Audit.A5075s12.claim_1
  apply forall_congr'
  intro F
  conv_rhs => rw [forall_comm]
  exact forall_congr' fun k => forall_congr' fun U => forall_congr' fun e =>
    transport12 F U k e (CDl F U)

end Sub.S5075s12
