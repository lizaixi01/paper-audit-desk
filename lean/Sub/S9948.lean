import Audit.A9812
import Audit.A9812s2
import Mathlib.Order.Irreducible

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9948

open Set
open Audit.A9812s2

theorem irreducible {L : Type*} [Lattice L] [OrderBot L] (a : L) :
    SupIrred a ↔ a ≠ ⊥ ∧ ∀ x y : L, a = x ⊔ y → a = x ∨ a = y := by
  rw [SupIrred,isMin_iff_eq_bot]
  constructor
  · rintro ⟨ne,h⟩
    exact ⟨ne,fun x y e => (h e.symm).imp Eq.symm Eq.symm⟩
  · rintro ⟨ne,h⟩
    exact ⟨ne,fun {x y} e => (h x y e.symm).imp Eq.symm Eq.symm⟩

theorem representation (L : Type*) [Lattice L] [OrderBot L] :
    IsAtomistic L ↔ ∀ x : L, ∃ A : Set L, (∀ p ∈ A, IsAtom p) ∧ IsLUB A x := by
  constructor
  · intro h x
    obtain ⟨A,hA,ha⟩ := h.isLUB_atoms x
    exact ⟨A,ha,hA⟩
  · intro h
    constructor
    intro x
    obtain ⟨A,ha,hA⟩ := h x
    exact ⟨A,hA,ha⟩

universe u

theorem upAtom {L : Type} [Lattice L] [OrderBot L] {a : L} :
    IsAtom (ULift.up.{u} a) ↔ IsAtom a := by
  constructor
  · intro h
    exact ⟨fun e => h.1 (congrArg ULift.up e),fun b hb => congrArg ULift.down (h.2 (ULift.up b) hb)⟩
  · intro h
    exact ⟨fun e => h.1 (congrArg ULift.down e),fun b hb => congrArg ULift.up (h.2 b.down hb)⟩

theorem upGen {L : Type} [Lattice L] [OrderBot L] (h : IsAtomistic L) :
    IsAtomistic (ULift.{u} L) := by
  apply (representation _).mpr
  intro a
  obtain ⟨s,sa,sl⟩ := (representation L).mp h a.down
  refine ⟨ULift.up '' s,?_,?_,?_⟩
  · rintro _ ⟨b,hb,rfl⟩
    exact upAtom.mpr (sa b hb)
  · rintro _ ⟨b,hb,rfl⟩
    exact sl.1 hb
  · intro b hb
    exact sl.2 (show b.down ∈ upperBounds s from fun x hx => hb (show ULift.up.{u} x ∈ ULift.up '' s from ⟨x,hx,rfl⟩))

-- A principal ideal below an atom has a two-point model in every universe.
theorem fromTwo (h : ∀ x : Set Unit, IsAtom x → SupIrred x)
    {L : Type*} [Lattice L] [OrderBot L] (a : L) (ha : IsAtom a) : SupIrred a := by
  let code : L → Set Unit := fun x => { _p : Unit | x ≠ ⊥ }
  have top : code a = ({()} : Set Unit) := by ext i; simp [code,ha.1]
  have atomCode : IsAtom (code a) := top.symm ▸ Set.isAtom_singleton ()
  have reflect (x : L) (hx : x ≤ a) (e : code x = code a) : x = a := by
    refine hx.eq_or_lt.resolve_right ?_
    intro xl
    have mem : () ∈ code x := e.symm ▸ (show () ∈ code a from ha.1)
    exact (show x ≠ ⊥ from mem) (ha.2 x xl)
  refine ⟨fun e => ha.1 (isMin_iff_eq_bot.mp e),?_⟩
  intro x y he
  have sup : code x ⊔ code y = code a := by
    rw [← he]
    ext u
    simp [code,sup_eq_bot_iff,or_iff_not_imp_left]
  exact ((h _ atomCode).2 sup).imp (reflect x (he ▸ le_sup_left)) (reflect y (he ▸ le_sup_right))

theorem solution : Audit.A9812.claim_2.{u} ↔ Audit.A9812s2.claim_1 := by
  constructor
  · intro h L il ib
    obtain ⟨hi,hl⟩ := h (ULift.{u} L)
    constructor
    · intro a ha
      have hs := (irreducible _).mp (hi (ULift.up a) (upAtom.mpr ha))
      exact ⟨ha.1,fun x y e => (hs.2 (ULift.up x) (ULift.up y) (congrArg ULift.up e)).imp
        (congrArg ULift.down) (congrArg ULift.down)⟩
    · intro hv x
      have e := hl (upGen ((representation L).mpr hv)) (ULift.up x)
      refine ⟨fun _ ha => ha.2,?_⟩
      intro b hb
      suffices ub : ULift.up.{u} b ∈ upperBounds {p : ULift.{u} L | IsAtom p ∧ p ≤ ULift.up x} from e.2 ub
      intro p hp
      exact hb (show p.down ∈ {a : L | atom a ∧ a ≤ x} from ⟨upAtom.mp hp.1,hp.2⟩)
  · intro h L il ib
    have hs := (h (Set Unit)).1
    constructor
    · exact fromTwo (fun x hx => (irreducible x).mpr (hs x hx))
    · intro hv x
      obtain ⟨A,ha,he⟩ := (representation L).mp hv x
      exact ⟨fun _ h => h.2,fun _ hy => he.2 fun a h => hy (show a ∈ {p | IsAtom p ∧ p ≤ x}
        from ⟨ha a h, he.1 h⟩)⟩

end Sub.S9948
