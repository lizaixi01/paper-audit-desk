import Mathlib
import Audit.A5075
import Audit.A5075s29

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5075s29

-- Revalidation of the structural proof in Sub.S8104 originally submitted by ysuny1172.
open Audit.A5075
open Audit.A5075s29 hiding Op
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

theorem restriction42 (p : Zed F k) (c : cOp F) :
    pattern42 F k ↔ restrictedUnits F k := by
  constructor
  · rintro ⟨l,h,_⟩
    exact ⟨fun x hx => l.2.2 x ⟨bot_le,hx⟩,fun x hx => h.2.2 x ⟨hx,le_top⟩,flatZ p⟩
  rintro ⟨l,h,_⟩
  exact ⟨lowBlock p c l (p.absorb k),highBlock p c h (p.absorb k),outsideZ p⟩

theorem unitCut (x y : Pt) : (plusCut x y : ℝ) = min 1 ((x:ℝ)+y) := by
  change max 0 (min 1 ((x:ℝ)+y)) = _
  exact max_eq_right (le_min zero_le_one (add_nonneg x.property.1 y.property.1))

theorem sumOnSquare (ha : a < ⊤) {x y : Pt} (hx : a ≤ x) (hy : a ≤ y) :
    (scaled a plusCut x y:ℝ) = min 1 ((x:ℝ) + y - a) := by
  have pos : 0 < 1 - (a:ℝ) := sub_pos.mpr ha
  rw [scaled,coe_grid,unitCut,coord_val ha hx le_top,coord_val ha hy le_top]
  change (a:ℝ) + (1 - (a:ℝ)) * min 1
    (((x:ℝ)-a)/(1-(a:ℝ)) + ((y:ℝ)-a)/(1-(a:ℝ))) = _
  rw [mul_min_of_nonneg _ _ pos.le,← min_add_add_left]
  congr 1
  · ring
  field_simp
  ring

theorem onConorm (ha : a < ⊤) : U = topFormula a plusCut ↔ cutSum U a := by
  have z : cutSum (topFormula a plusCut) a := by
    intro x y
    by_cases h : a ≤ x ∧ a ≤ y
    · rw [topFormula,ite_eq_left h,ite_eq_left h]
      exact sumOnSquare ha h.1 h.2
    rw [topFormula,ite_eq_right h,ite_eq_right h]
  constructor
  · rintro rfl
    exact z
  intro h
  funext x y
  exact Subtype.ext ((h x y).trans (z x y).symm)

theorem intervalTest (F S : Audit.A5075.Op) (a : Pt) :
    proofComparison F S (Ico a ⊤) (Ico a ⊤) ↔
    ∀ f g h, convTruth f → ∀ p q s t y z,
      p ∈ Ico a ⊤ → q ∈ Ico a ⊤ → s ∈ Ico a ⊤ → t ∈ Ico a ⊤ →
      y ∈ Ico a ⊤ → z ∈ Ico a ⊤ → S q t < ⊤ →
      S (F p q) (F s t) = z → S (F y q) (F y t) = z → comparison f g h p q s t y := by
  constructor
  · intro h f g z convex x y s t w v hx hy hs ht hw hv below left right
    exact h f g z convex x y s t w v hx hy hs ht hw hv left right below
  intro h f g z convex x y s t w v hx hy hs ht hw hv left right below
  exact h f g z convex x y s t w v hx hy hs ht hw hv below left right

-- Once k and the threshold a are fixed, the parameterizations agree
-- for any comparison test on them.
theorem samePremises (p : Zed F k) (ct : cOp F) (ha : a < ⊤) (P : Prop) :
    (U = topFormula a plusCut → pattern42 F k → rawTop F a → P) ↔
    (cutSum U a → restrictedUnits F k → productTail F a → P) :=
  imp_congr (onConorm ha) (imp_congr (restriction42 p ct) (imp_congr sameTail Iff.rfl))

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5075.claim_29 ↔ Audit.A5075s29.claim_1 := by
  constructor
  · intro orig F S k a r cf u cs cd l h sum bands tail
    have p := bothRelax.mpr r
    exact (intervalTest F S a).mp ((samePremises p cf h _).mp
      (orig F k S a p cf (bothUnit.mpr u) cs cd l h) sum bands tail)
  intro other F k S a p cf u cs cd l h
  refine (samePremises (U:=S) p cf h (proofComparison F S (Ico a ⊤) (Ico a ⊤))).mpr ?_
  intro sum bands tail
  exact (intervalTest F S a).mpr
    (other F S k a (bothRelax.mp p) cf (bothUnit.mp u) cs cd l h sum bands tail)

end Sub.S5075s29
