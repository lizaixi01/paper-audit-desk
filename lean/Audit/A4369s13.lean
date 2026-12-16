import Mathlib.Order.Atoms
import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.Data.Set.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4369s13

open Set
open scoped Classical

def IsTNorm {L : Type*} [LE L] (top : L) (T : L → L → L) : Prop :=
  (∀ a b c : L, a ≤ b → T c a ≤ T c b) ∧
  (∀ a b : L, T a b = T b a) ∧
  (∀ a b c : L, T a (T b c) = T (T a b) c) ∧
  (∀ a : L, T a top = a)

def JoinIrred {L : Type*} [Lattice L] [OrderBot L] (p : L) : Prop :=
  p ≠ ⊥ ∧ ∀ x y : L, p = x ⊔ y → p = x ∨ p = y

structure LatExt (L : Type) [Fintype L] [Lattice L] [BoundedOrder L] where
  carrier : Type
  [fintype : Fintype carrier]
  [lattice : Lattice carrier]
  [bounded : BoundedOrder carrier]
  emb : L → carrier
  emb_inj : Function.Injective emb
  emb_bot : emb ⊥ = ⊥
  emb_top : emb ⊤ = ⊤
  emb_sup : ∀ x y : L, emb (x ⊔ y) = emb x ⊔ emb y
  emb_inf : ∀ x y : L, emb (x ⊓ y) = emb x ⊓ emb y
  cover_pres : ∀ x y : L, x ⋖ y ↔ emb x ⋖ emb y
  new : {p : L // JoinIrred p ∧ ¬ IsAtom p} → carrier
  new_inj : Function.Injective new
  new_atom : ∀ p, IsAtom (new p)
  new_cover : ∀ p, new p ⋖ emb p.1
  exhaust : ∀ z : carrier, (∃ x : L, z = emb x) ∨ (∃ p, z = new p)

instance LatExt.instFintype {L : Type} [Fintype L] [Lattice L] [BoundedOrder L]
    (E : LatExt L) : Fintype E.carrier := E.fintype

instance LatExt.instLattice {L : Type} [Fintype L] [Lattice L] [BoundedOrder L]
    (E : LatExt L) : Lattice E.carrier := E.lattice

instance LatExt.instBounded {L : Type} [Fintype L] [Lattice L] [BoundedOrder L]
    (E : LatExt L) : BoundedOrder E.carrier := E.bounded

abbrev CLF (X : Type*) [Lattice X] [BoundedOrder X] :=
  {z : X // z = ⊥ ∨ z = ⊤ ∨ IsAtom z}

def topF (X : Type*) [Lattice X] [BoundedOrder X] : CLF X :=
  ⟨⊤, Or.inr (Or.inl rfl)⟩

def botF (X : Type*) [Lattice X] [BoundedOrder X] : CLF X :=
  ⟨⊥, Or.inl rfl⟩

noncomputable def TalphaF (X : Type*) [Lattice X] [BoundedOrder X]
    (α : Set X) (x y : CLF X) : CLF X := by
  classical
  exact if h : x.1 = ⊤ ∨ y.1 = ⊤ then
    ⟨x.1 ⊓ y.1, by
      rcases h with hx | hy
      · rw [hx, top_inf_eq]; exact y.2
      · rw [hy, inf_top_eq]; exact x.2⟩
  else if x.1 = y.1 ∧ x.1 ∈ α then x
  else ⟨⊥, Or.inl rfl⟩

abbrev CLE {L : Type} [Fintype L] [Lattice L] [BoundedOrder L] (E : LatExt L) :=
  CLF E.carrier

def topCE {L : Type} [Fintype L] [Lattice L] [BoundedOrder L] (E : LatExt L) : CLE E :=
  topF E.carrier

def botCE {L : Type} [Fintype L] [Lattice L] [BoundedOrder L] (E : LatExt L) : CLE E :=
  botF E.carrier

noncomputable def kappaE {L : Type} [Fintype L] [Lattice L] [BoundedOrder L]
    (E : LatExt L) (x : E.carrier) : Finset (CLE E) := by
  classical
  exact Finset.univ.filter (fun u : CLE E => u.1 ≠ ⊥ ∧ u.1 ≤ x)

noncomputable def overlineE {L : Type} [Fintype L] [Lattice L] [BoundedOrder L]
    (E : LatExt L) (T : CLE E → CLE E → CLE E) (x y : E.carrier) : E.carrier :=
  (kappaE E x).sup (fun u => (kappaE E y).sup (fun v => (T u v).1))

def RestrictNorm {L : Type} [Fintype L] [Lattice L] [BoundedOrder L]
    (E : LatExt L) (F : E.carrier → E.carrier → E.carrier) : Prop :=
  ∃ R : L → L → L, IsTNorm (⊤ : L) R ∧
    ∀ x y : L, F (E.emb x) (E.emb y) = E.emb (R x y)

noncomputable def supSetF (X : Type*) [Fintype X] [Lattice X] [BoundedOrder X]
    (S : Set X) : X :=
  S.toFinset.sup id

def LeftSemicont (X : Type*) [Fintype X] [Lattice X] [BoundedOrder X]
    (T : X → X → X) : Prop :=
  ∀ (a : X) (S : Set X), supSetF X S ≠ ⊤ →
    T a (supSetF X S) = supSetF X ((fun s => T a s) '' S)

def LeftCont (X : Type*) [Fintype X] [Lattice X] [BoundedOrder X]
    (T : X → X → X) : Prop :=
  ∀ (a : X) (S : Set X),
    T a (supSetF X S) = supSetF X ((fun s => T a s) '' S)

def newE {L : Type} [Fintype L] [Lattice L] [BoundedOrder L]
    (E : LatExt L) (p : L) (hp : JoinIrred p) (hn : ¬ IsAtom p) : CLE E :=
  ⟨E.new ⟨p, hp, hn⟩, Or.inr (Or.inr (E.new_atom ⟨p, hp, hn⟩))⟩

def CondC {L : Type} [Fintype L] [Lattice L] [BoundedOrder L]
    (E : LatExt L) (T : CLE E → CLE E → CLE E) : Prop :=
  ∀ (p : L) (hp : JoinIrred p) (hn : ¬ IsAtom p), p ≠ ⊤ →
    (T (newE E p hp hn) (newE E p hp hn)).1 ≠ ⊥ →
    ∃ u : CLE E, IsAtom u.1 ∧ u.1 ≤ E.emb p ∧
      u.1 ≠ E.new ⟨p, hp, hn⟩ ∧ (T u u).1 ≠ ⊥

def InS {L : Type} [Fintype L] [Lattice L] [BoundedOrder L]
    (E : LatExt L) (R : L → L → L) : Prop :=
  ∃ T : CLE E → CLE E → CLE E,
    IsTNorm (topCE E) T ∧ CondC E T ∧
    ∀ x y : L, overlineE E T (E.emb x) (E.emb y) = E.emb (R x y)

abbrev Stype {L : Type} [Fintype L] [Lattice L] [BoundedOrder L] (E : LatExt L) :=
  {R : L → L → L // InS E R}

def IsLatticePoset (X : Type*) [PartialOrder X] : Prop :=
  (∀ x y : X, ∃ z : X, IsLUB {w : X | w = x ∨ w = y} z) ∧
  (∀ x y : X, ∃ z : X, IsGLB {w : X | w = x ∨ w = y} z)

def claim_1 : Prop :=
  ∀ (L : Type) [Fintype L] [Lattice L] [BoundedOrder L] (E : LatExt L)
    (α β : Set E.carrier),
    (∀ a ∈ α, IsAtom a) → (∀ a ∈ β, IsAtom a) → α ⊆ β →
    ∀ (hJ : JoinIrred (⊤ : L)) (hNA : ¬ IsAtom (⊤ : L)),
      β \ α = {E.new ⟨⊤, hJ, hNA⟩} →
      CondC E (TalphaF E.carrier α) →
      ∀ x y : L, overlineE E (TalphaF E.carrier α) (E.emb x) (E.emb y) =
        overlineE E (TalphaF E.carrier β) (E.emb x) (E.emb y)

end Audit.A4369s13
