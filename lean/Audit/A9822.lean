import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9822

open Set
open scoped Classical

variable {L : Type} [Lattice L]

def J (q : L) := ∀ x y, x ⊔ y = q → x = q ∨ y = q

def M (q : L) := ∀ x y, x ⊓ y = q → x = q ∨ y = q

structure Positions (L : Type) where
  hor : L → ℝ
  ht : L → ℝ

def segment (p : Positions L) (a b : L) (t u : ℝ) :=
  (a = b ∨ a ⋖ b) ∧ ∃ r : ℝ, r ∈ Icc (0 : ℝ) 1 ∧
    t = p.ht a + r * (p.ht b - p.ht a) ∧ u = p.hor a + r * (p.hor b - p.hor a)

def straight (p : Positions L) :=
  StrictMono p.ht ∧ ∀ a b c d t u, segment p a b t u → segment p c d t u →
    a = c ∨ a = d ∨ b = c ∨ b = d

def planar (L : Type) [Lattice L] := ∃ p : Positions L, straight p

def doubleIrr (a : L) := J a ∧ M a

variable {u v w : L}

theorem belowCover (e : u ⋖ v) (j : J v) (l : w < v) : w ≤ u := by
  rcases e.eq_or_eq (le_sup_left (b:=w)) (sup_le e.le l.le) with eq|eq
  · exact le_sup_right.trans eq.le
  · exact False.elim ((j u w eq).elim e.1.ne l.ne)

theorem aboveCover (e : u ⋖ v) (j : M u) (l : u < w) : v ≤ w :=
  belowCover (L:=Lᵒᵈ) (v:=OrderDual.toDual u) (u:=OrderDual.toDual v)
    (w:=OrderDual.toDual w) ⟨e.1,fun _ i k => e.2 k i⟩ j l

theorem subDrawing {K : Type} [Lattice K] (f : K → L) (i : Function.Injective f)
    (m : StrictMono f) (l : ∀ x y, x ⋖ y → f x ⋖ f y) (h : planar L) : planar K := by
  obtain ⟨p,d⟩ := h
  let q : Positions K := ⟨fun x => p.hor (f x),fun x => p.ht (f x)⟩
  have lift {a b : K} {t z : ℝ} (e : segment q a b t z) : segment p (f a) (f b) t z :=
    ⟨e.1.imp (congrArg f) (l _ _),e.2⟩
  refine ⟨q,d.1.comp m,fun a b c z _ _ s g => ?_⟩
  rcases d.2 _ _ _ _ _ _ (lift s) (lift g) with e|e|e|e
  · exact Or.inl (i e)
  · exact Or.inr (Or.inl (i e))
  · exact Or.inr (Or.inr (Or.inl (i e)))
  · exact Or.inr (Or.inr (Or.inr (i e)))

theorem upperPlanar (a : L) (h : planar L) : planar (Ici a) := by
  apply subDrawing Subtype.val Subtype.val_injective (fun _ _ e => e) _ h
  intro x y e
  exact ⟨e.1,fun z l u => e.2 (c:=⟨z,x.property.trans l.le⟩) l u⟩

theorem lowerPlanar (a : L) (h : planar L) : planar (Iic a) := by
  apply subDrawing Subtype.val Subtype.val_injective (fun _ _ e => e) _ h
  intro x y e
  exact ⟨e.1,fun z l u => e.2 (c:=⟨z,u.le.trans y.property⟩) l u⟩

def splittingPoint : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L], planar L →
    (doubleIrr (⊥ : L) → ∃ a : L, ⊥ ⋖ a ∧ planar (Ici a) ∧ (∀ x, x = ⊥ ∨ a ≤ x) ∧
      (∀ x ≤ a, x = ⊥ ∨ x = a)) ∧
    (doubleIrr (⊤ : L) → ∃ a : L, a ⋖ ⊤ ∧ planar (Iic a) ∧ (∀ x, x ≤ a ∨ x = ⊤) ∧
      (∀ x ≥ a, x = a ∨ x = ⊤))

theorem splittingPoint_ok : splittingPoint := by
  intro L _ _ _ _ h
  constructor
  · intro b
    obtain ⟨a,ha,u⟩ := (toFinite (Ioi (⊥:L))).exists_minimal ⟨⊤,bot_lt_top⟩
    have e : ⊥ ⋖ a := ⟨ha,fun _ l r => r.not_ge (u l r.le)⟩
    refine ⟨a,e,upperPlanar _ h,fun x => ?_,fun _ k => e.eq_or_eq bot_le k⟩
    by_cases n : x = ⊥
    · exact Or.inl n
    exact Or.inr (aboveCover e b.2 (bot_lt_iff_ne_bot.mpr n))
  · intro b
    obtain ⟨a,ha,u⟩ := (toFinite (Iio (⊤:L))).exists_maximal ⟨⊥,bot_lt_top⟩
    have e : a ⋖ ⊤ := ⟨ha,fun _ l r => l.not_ge (u r l.le)⟩
    refine ⟨a,e,lowerPlanar _ h,fun x => ?_,fun _ k => e.eq_or_eq k le_top⟩
    by_cases n : x = ⊤
    · exact Or.inr n
    exact Or.inl (belowCover e b.1 (lt_top_iff_ne_top.mpr n))

-- The images of Iic a and Ici a retain their own order. Every point of
-- the first is below every point of the second, their intersection is
-- exactly a, and they jointly exhaust the lattice.
def gluedAt (a : L) : Prop :=
  (∀ z, z ≤ a ∨ a ≤ z) ∧ (∀ x ≤ a, ∀ y ≥ a, x ≤ y) ∧
    (∀ x, x ≤ a ∧ a ≤ x ↔ x = a)

lemma glue_of_cut {a : L} (h : ∀ x, x ≤ a ∨ a ≤ x) : gluedAt a :=
  ⟨h,fun _ hx _ hy => hx.trans hy, fun _ =>
    ⟨fun g => le_antisymm g.1 g.2,by rintro rfl; exact ⟨le_rfl,le_rfl⟩⟩⟩

def decompositionDetails : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L], planar L →
    let interior := ∃ x : L, ⊥ < x ∧ x < ⊤
    (doubleIrr (⊥ : L) → ∃ a : L, ⊥ ⋖ a ∧ gluedAt a ∧
      (∀ x ≤ a, x = ⊥ ∨ x = a) ∧ (∀ x, x ≠ ⊥ ↔ a ≤ x) ∧
      planar (Ici a) ∧ (interior ↔ a < ⊤) ∧
      (interior → Nontrivial (Ici a)) ∧
      (¬interior → (∀ x : L, x = ⊥ ∨ x = ⊤) ∧ Subsingleton (Ici a))) ∧
    (doubleIrr (⊤ : L) → ∃ a : L, a ⋖ ⊤ ∧ gluedAt a ∧
      (∀ x ≥ a, x = a ∨ x = ⊤) ∧ (∀ x, x ≠ ⊤ ↔ x ≤ a) ∧
      planar (Iic a) ∧ (interior ↔ ⊥ < a) ∧
      (interior → Nontrivial (Iic a)) ∧
      (¬interior → (∀ x : L, x = ⊥ ∨ x = ⊤) ∧ Subsingleton (Iic a)))

theorem decompositionDetails_ok : decompositionDetails := by
  intro L _ _ _ _ h
  have two (n : ¬∃ x : L, ⊥ < x ∧ x < ⊤) (x : L) : x = ⊥ ∨ x = ⊤ := by
    by_contra! e
    exact n ⟨x,bot_lt_iff_ne_bot.mpr e.1,lt_top_iff_ne_top.mpr e.2⟩
  obtain ⟨p,q⟩ := splittingPoint_ok L h
  constructor
  · intro b
    obtain ⟨a,e,hp,hx,hd⟩ := p b
    have hi : (∃ x : L, ⊥ < x ∧ x < ⊤) ↔ a < ⊤ :=
      ⟨fun ⟨x,l,r⟩ => ((hx x).resolve_left l.ne').trans_lt r,fun t => ⟨a,e.1,t⟩⟩
    refine ⟨a,e,glue_of_cut (fun x => (hx x).imp (fun k => k.le.trans bot_le) id),
      hd,fun x => ⟨(hx x).resolve_left, fun k => (e.1.trans_le k).ne'⟩,hp,hi,?_,?_⟩
    · intro i
      exact ⟨⟨⟨a,le_rfl⟩,⟨⊤,le_top⟩,fun g => (hi.mp i).ne (congrArg Subtype.val g)⟩⟩
    intro n
    have ha := (two n a).resolve_left e.1.ne'
    subst a
    exact ⟨two n,⟨fun x y => Subtype.ext ((top_unique x.property).trans (top_unique y.property).symm)⟩⟩
  intro b
  obtain ⟨a,e,hp,hx,hd⟩ := q b
  have hi : (∃ x : L, ⊥ < x ∧ x < ⊤) ↔ ⊥ < a :=
    ⟨fun ⟨x,l,r⟩ => l.trans_le ((hx x).resolve_right r.ne),fun t => ⟨a,t,e.1⟩⟩
  refine ⟨a,e,glue_of_cut (fun x => (hx x).imp id (fun k => le_top.trans k.ge)),
    hd,fun x => ⟨(hx x).resolve_right, fun k => (k.trans_lt e.1).ne⟩,hp,hi,?_,?_⟩
  · intro i
    exact ⟨⟨⟨⊥,bot_le⟩,⟨a,le_rfl⟩,fun g => (hi.mp i).ne (congrArg Subtype.val g)⟩⟩
  intro n
  have ha := (two n a).resolve_right e.1.ne
  subst a
  exact ⟨two n,⟨fun x y => Subtype.ext ((bot_unique x.property).trans (bot_unique y.property).symm)⟩⟩

def intervalCopy {P : Type} [Lattice P] (f : P → L) : Prop :=
  (∀ x y, f x ≤ f y ↔ x ≤ y) ∧
  (∀ x y, f (x ⊔ y) = f x ⊔ f y) ∧ (∀ x y, f (x ⊓ y) = f x ⊓ f y)

-- The one possible common point is the top of P and the bottom of Q.
-- Strict inequality at the seam is the disjoint ordinal sum.
def joinedCopies {P Q : Type} [Lattice P] [Lattice Q] [BoundedOrder P] [BoundedOrder Q]
    (i : P → L) (j : Q → L) : Prop :=
  intervalCopy i ∧ intervalCopy j ∧ (∀ x y, i x ≤ j y) ∧
    (i ⊤ < j ⊥ ∨ i ⊤ = j ⊥) ∧ (∀ z, z ∈ range i ∨ z ∈ range j)

-- [REPAIR] L748 leaves 'sum' unqualified. Allow both L162 and L169, and both orders of the chain and planar summand.
-- [REPAIR] Apply L104 to both factors. The singleton residual is treated separately, never accepted as a nontrivial factor.
def isPaperSum (L : Type) [Lattice L] : Prop :=
  ∃ (P Q : Type) (_ : Lattice P) (_ : Lattice Q) (_ : BoundedOrder P) (_ : BoundedOrder Q)
    (_ : Finite P) (_ : Finite Q) (_ : Nontrivial P) (_ : Nontrivial Q)
    (i : P → L) (j : Q → L),
    joinedCopies i j ∧
    (((∀ x y : P, x ≤ y ∨ y ≤ x) ∧ planar Q) ∨ (planar P ∧ (∀ x y : Q, x ≤ y ∨ y ≤ x)))

lemma middle_needed [BoundedOrder L] (s : isPaperSum L) : ∃ x : L, ⊥ < x ∧ x < ⊤ := by
  obtain ⟨P,Q,lp,lq,bp,bq,_,_,_,_,i,j,⟨hi,hj,hij,_⟩,_⟩ := s
  have a : i ⊥ < i ⊤ := lt_of_le_not_ge ((hi.1 _ _).mpr bot_le)
    (fun k => not_le_of_gt bot_lt_top ((hi.1 _ _).mp k))
  have b : j ⊥ < j ⊤ := lt_of_le_not_ge ((hj.1 _ _).mpr bot_le)
    (fun k => not_le_of_gt bot_lt_top ((hj.1 _ _).mp k))
  exact ⟨i ⊤,bot_le.trans_lt a,((hij _ _).trans_lt b).trans_le le_top⟩

lemma cuts_join [BoundedOrder L] (a : L) (h : gluedAt a) :
    joinedCopies (Subtype.val : Iic a → L) (Subtype.val : Ici a → L) := by
  refine ⟨⟨fun _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl⟩,
    ⟨fun _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl⟩,
    fun x y => x.property.trans y.property,.inr rfl,?_⟩
  intro z
  exact (h.1 z).imp (fun u => ⟨⟨z,u⟩,rfl⟩) (fun u => ⟨⟨z,u⟩,rfl⟩)

lemma endpoint_iff [BoundedOrder L] [Finite L] [Nontrivial L]
    (hp : planar L) (h : doubleIrr (⊥ : L) ∨ doubleIrr (⊤ : L)) :
    isPaperSum L ↔ ∃ x : L, ⊥ < x ∧ x < ⊤ := by
  refine ⟨middle_needed,?_⟩
  intro hn
  obtain ⟨p,q⟩ := decompositionDetails_ok L hp
  rcases h with h|h
  · obtain ⟨a,e,g,d,_,t,_,n,_⟩ := p h
    let _ : Nontrivial (Iic a) :=
      ⟨⟨⟨⊥,bot_le⟩,⟨a,le_rfl⟩,fun k => e.1.ne (congrArg Subtype.val k)⟩⟩
    refine ⟨Iic a,Ici a,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,inferInstance,n hn,_,_,cuts_join a g,.inl ⟨?_,t⟩⟩
    intro x y
    rcases d x x.property with hx|hx
    · exact .inl (show x.val ≤ y.val from hx.le.trans bot_le)
    exact .inr (show y.val ≤ x.val from y.property.trans hx.ge)
  obtain ⟨a,e,g,d,_,t,_,n,_⟩ := q h
  let _ : Nontrivial (Ici a) :=
    ⟨⟨⟨a,le_rfl⟩,⟨⊤,le_top⟩,fun k => e.1.ne (congrArg Subtype.val k)⟩⟩
  refine ⟨Iic a,Ici a,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,n hn,inferInstance,_,_,cuts_join a g,.inr ⟨t,?_⟩⟩
  intro x y
  rcases d x x.property with hx|hx
  · exact .inl (show x.val ≤ y.val from hx.le.trans y.property)
  exact .inr (show y.val ≤ x.val from le_top.trans hx.ge)

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L], planar L →
    (doubleIrr (⊥ : L) → isPaperSum L) ∧ (doubleIrr (⊤ : L) → isPaperSum L)

lemma twoPlanar : planar Bool := by
  let p : Positions Bool := ⟨fun _ => 0,fun b => if b then 1 else 0⟩
  refine ⟨p,?_,?_⟩
  · intro a b h
    cases a <;> cases b <;> first | exact False.elim ((by decide : ¬ true < false) h) | simp_all [p]
  intro a b c d t u h g
  cases a <;> cases b <;> cases c <;> cases d <;> simp
  all_goals
    obtain ⟨_,r,_,hr,_⟩ := h
    obtain ⟨_,s,_,hs,_⟩ := g
    simp [p] at hr hs
    linarith

theorem refute_claim_1 : ¬claim_1 := by
  intro h
  have b : doubleIrr (⊥ : Bool) := by unfold doubleIrr J M; decide
  have t : doubleIrr (⊤ : Bool) := by unfold doubleIrr J M; decide
  have none : ¬∃ x : Bool, ⊥ < x ∧ x < ⊤ := by decide
  exact none ((endpoint_iff twoPlanar (.inl b)).mp ((h Bool twoPlanar).2 t))

end Audit.A9822
