import Mathlib
import Audit.A5075
import Audit.A5075s28

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5075s28

-- Revalidation of the structural proof in Sub.S8103 originally submitted by ysuny1172.
open Audit.A5075
open Audit.A5075s28 hiding Op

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

theorem sumClip (x y : Pt) : (plusCut x y : ℝ) = min 1 ((x:ℝ)+y) := by
  change max 0 (min 1 ((x:ℝ)+y)) = _
  exact max_eq_right (le_min zero_le_one (add_nonneg x.property.1 y.property.1))

variable {S T : Audit.A5075.Op}

theorem generators : paired S T ↔ jointGenerator S T := by
  constructor
  · rintro ⟨hs,ht,f,ct,strict,p,q,add,mul⟩
    have bp (z : Pt) : 0 ≤ f z := p.ge.trans (strict.monotone bot_le)
    have tp (z : Pt) : f z ≤ 1 := (strict.monotone le_top).trans q.le
    let g : Fz := fun z => ⟨f z,bp z,tp z⟩
    refine ⟨⟨sameConorm.mpr hs,?_⟩,⟨sameNorm.mpr ht,?_⟩,g,
      (fun {_ _} u => strict u),ct.subtype_mk _,Subtype.ext p,Subtype.ext q,?_,?_⟩
    · intro x hx
      have pos : 0 < f x := p.ge.trans_lt (strict hx.1)
      obtain ⟨n,hn⟩ := exists_nat_gt (1/f x)
      have fit := (div_lt_iff₀ pos).mp hn
      have it (j : ℕ) : f ((S x)^[j] ⊥) = min 1 ((j:ℝ) * f x) := by
        induction j with
        | zero => simp [p]
        | succ j ih =>
          rw [Function.iterate_succ_apply',add,ih,Nat.cast_succ,add_mul,one_mul]
          simp only [min_def]
          split_ifs <;> linarith
      refine ⟨n,?_,strict.injective ?_⟩
      · by_contra! bad
        rw [show n = 0 by omega] at fit
        norm_num at fit
      rw [it,q,min_eq_left fit.le]
    · intro x px y z yz
      apply strict.lt_iff_lt.mp
      rw [mul,mul]
      exact mul_lt_mul_of_pos_left (strict yz) (p.ge.trans_lt (strict px))
    · intro x y
      apply Subtype.ext
      rw [sumClip]
      exact add x y
    · exact fun x y => Subtype.ext (mul x y)
  rintro ⟨⟨h,_⟩,⟨v,_⟩,g,st,ct,p,q,add,mul⟩
  refine ⟨sameConorm.mp h,sameNorm.mp v,fun x => (g x:ℝ),
    continuous_subtype_val.comp ct,(fun {_ _} e => st e),?_,?_,?_,?_⟩
  · exact congrArg Subtype.val p
  · exact congrArg Subtype.val q
  · intro x y
    change (g (S x y):ℝ) = _
    rw [add,sumClip]
  intro x y
  exact congrArg Subtype.val (mul x y)

theorem unitShape37 : U = formula37 e a S ↔
    ∀ x y, (U x y).val =
      if max x y ≤ e then (min x y).val
      else if a ≤ min x y then stretch a ⊤ S x y
      else (max x y).val := by
  have eq (x y : Pt) : (formula37 e a S x y).val =
      if max x y ≤ e then (min x y).val
      else if a ≤ min x y then stretch a ⊤ S x y
      else (max x y).val := by
    simp only [formula37,topFormula,scaled,max_le_iff,le_min_iff,sameScale]
    split_ifs <;> rfl
  constructor
  · rintro rfl
    exact eq
  intro h
  funext x y
  exact Subtype.ext ((h x y).trans (eq x y).symm)

theorem asPieces (low : e < k) (ord : k ≤ a) (v : a < ⊤) (hi : inner e)
    (fu : U = formula37 e a S) (ff : fourLow F e k a T) (gen : jointGenerator S T) :
    caseA F U k e a := by
  obtain ⟨R,W,Q,r,w,q,bl,bm,bn,bu,hcross,gcross,flat⟩ := ff
  refine ⟨low,ord,v,R,W,Q,S,T,sameConorm.mp r,sameConorm.mp w,sameNorm.mp q,
    generators.mpr gen,unitShape37.mp fu,?_⟩
  intro x y
  split_ifs with l m j t b h
  · exact (agreeBlock hi.1).mp bl _ _ bot_le l
  · exact (agreeBlock low).mp bm _ _ m.1 m.2
  · rw [sameScale,bn.value (le_min_iff.mp j.1).1 (max_le_iff.mp j.2).1
       (le_min_iff.mp j.1).2 (max_le_iff.mp j.2).2]
  · exact (agreeBlock v).mp bu _ _ t le_top
  · exact congrArg Subtype.val (hcross _ _ b.1 b.2.1 b.2.2)
  · exact congrArg Subtype.val (gcross _ _ h.1 h.2.1 h.2.2)
  · have km : k ≤ max x y := by
      by_contra! lt
      have le : min x y ≤ e := le_of_not_ge fun u => m ⟨u,lt.le⟩
      exact b ⟨le,(not_le.mp l).le,lt.le⟩
    have mk : min x y ≤ k := by
      by_contra! gt
      have big := not_le.mp (show ¬max x y ≤ a from fun u => j ⟨gt.le,u⟩)
      exact h ⟨gt.le,(not_le.mp t).le,big.le⟩
    exact congrArg Subtype.val (flat _ _ mk km)

theorem cornerLaw (p : Null F k)
    {Q : Audit.A5075.Op} (norm : cNorm Q) (bq : block F k a Q)
    (x y : Pt)
    (l : k ≤ min x y) (m : min x y ≤ a) (r : a ≤ max x y) :
    F x y = min x y := by
  have atRight : F (min x y) a = min x y := by
    obtain ⟨w,hw⟩ := grid_surj l m
    have h := bq w ⊤
    rw [grid_right,norm.1.unit,hw] at h
    exact h
  rw [sortedVal p]
  exact le_antisymm ((p.inc le_rfl le_top).trans ((p.comm _ _).le.trans (p.atTop _ l).le))
    (atRight.ge.trans (p.inc le_rfl r))

theorem asBlocks (p : Null F k) (ie : inner e) (caseA0 : caseA F U k e a) :
    e < k ∧ k ≤ a ∧ a < ⊤ ∧
      ∃ S T, U = formula37 e a S ∧ fourLow F e k a T ∧ jointGenerator S T := by
  obtain ⟨ek,ka,ha,R,W,Q,S,T,r,w,q,gen,u,z⟩ := caseA0
  have sr := sameConorm.mpr r
  have sw := sameConorm.mpr w
  have tq := sameNorm.mpr q
  have tt := sameNorm.mpr gen.2.1
  have bl : block F ⊥ e R := by
    apply (agreeBlock ie.1).mpr
    intro x y _ l
    rw [z,ite_eq_left l]
  have bm : block F e k W := by
    apply buildBlock ek (endBlock bl (rightFixed sr)) (sw.1.unit _)
    intro x y l r b
    rw [z,ite_eq_right b.not_ge,ite_eq_left (And.intro l r)]
  have bn : block F k a Q := by
    rcases ka.eq_or_lt with h|h
    · subst a
      intro x y
      rw [grid_same,grid_same,grid_same,p.absorb]
    apply buildBlock h (p.absorb k) (leftFixed tq)
    intro x y l r b
    rw [z,ite_eq_right (ek.trans b).not_ge,ite_eq_right (fun q => b.not_ge q.2),
      ite_eq_left (And.intro l r)]
  have bu : block F a ⊤ T := by
    apply buildBlock ha (endBlock bn (tq.1.unit _)) (leftFixed tt)
    intro x y l _ b
    have j := ka.trans_lt b
    rw [z,ite_eq_right (ek.trans j).not_ge,ite_eq_right (fun q => j.not_ge q.2),
      ite_eq_right (fun q => b.not_ge q.2),ite_eq_left l]
  exact ⟨ek,ka,ha,S,T,unitShape37.mpr u,
    ⟨R,W,Q,sr,sw,tq,bl,bm,bn,bu,lowEvery p sw bm,
      cornerLaw p tq bn,flatEvery p⟩,generators.mp gen⟩

-- Compare the universal statements about witnesses separately from the
-- min-inequality. No truth value for the final inequality is needed.
theorem allWitnesses (p : Null F k) (ie : Audit.A5075.inner e) (P : Prop) :
    (∀ S T, e < k → k ≤ a → a < ⊤ → U = formula37 e a S →
      fourLow F e k a T → jointGenerator S T → P) ↔ (caseA F U k e a → P) := by
  constructor
  · intro h l
    obtain ⟨ek,ka,ha,S,T,us,fs,gen⟩ := asBlocks p ie l
    exact h S T ek ka ha us fs gen
  intro h S T ek ka ha us fs gen
  exact h (asPieces ek ka ha ie us fs gen)

theorem testPoint (F U : Audit.A5075.Op) (a : Pt) :
    proofComparison F U (Set.Icc a ⊤) (Set.Ico a ⊤) ↔
    ∀ f g h, convTruth f → ∀ p q s t y z,
      a ≤ p → a ≤ q → a ≤ s → a ≤ t → a ≤ y → a ≤ z → z < ⊤ → U q t < ⊤ →
      U (F p q) (F s t) = z → U (F y q) (F y t) = z → comparison f g h p q s t y := by
  constructor
  · intro h f g j cv x q s y w z hx hq hs hy hw hz zu below l u
    exact h f g j cv x q s y w z ⟨hx,le_top⟩ ⟨hq,le_top⟩ ⟨hs,le_top⟩
      ⟨hy,le_top⟩ ⟨hw,le_top⟩ ⟨hz,zu⟩ l u below
  intro h f g j cv x q s y w z hx hq hs hy hw hz l t below
  exact h f g j cv x q s y w z hx.1 hq.1 hs.1 hy.1 hw.1 hz.1 hz.2 below l t

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5075.claim_28 ↔ Audit.A5075s28.claim_1 := by
  constructor
  · intro old F U k e a lk hk le he r c b ct t wc top cd shape
    have p := sameNull.mpr ⟨r,c,b⟩
    apply (testPoint F U a).mp
    refine (allWitnesses p ⟨le,he⟩ _).mp ?_ shape
    exact fun S T => old F k U e a S T p ct ⟨lk,hk⟩ (sameUnit.mpr t) ⟨le,he⟩ wc top cd
  intro other F k U e a S T p ct ik u ie wc top cd
  obtain ⟨r,c,b⟩ := sameNull.mp p
  refine (allWitnesses (U:=U) (a:=a) p ie (proofComparison F U (Set.Icc a ⊤) (Set.Ico a ⊤))).mpr ?_ S T
  exact fun shape => (testPoint F U a).mpr
    (other F U k e a ik.1 ik.2 ie.1 ie.2 r c b ct (sameUnit.mp u) wc top cd shape)

end Sub.S5075s28
