import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s52

structure SigGraph (V : Type) where
  edge : V → V → Prop
  sign : ∀ {u v : V}, edge u v → ℤ

def NepsCoord {ν : ℕ} {V : Fin ν → Type}
    (G : ∀ i : Fin ν, V i → V i → Prop)
    (β : Fin ν → Bool) (u v : ∀ i : Fin ν, V i) : Prop :=
  ∀ i : Fin ν,
    (β i = true → G i (u i) (v i)) ∧
    (β i = false → u i = v i)

noncomputable def signedNepsSign {ν : ℕ} {V : Fin ν → Type}
    (s : ∀ i : Fin ν, SigGraph (V i))
    (β : Fin ν → Bool) (u v : ∀ i : Fin ν, V i)
    (h : NepsCoord (fun i : Fin ν => (s i).edge) β u v) : ℤ :=
  Finset.prod (Finset.univ : Finset {i : Fin ν // β i = true})
    (fun i : {i : Fin ν // β i = true} =>
      (s i.1).sign (u := u i.1) (v := v i.1) ((h i.1).1 i.2))

structure SignedNepsEdge {ν : ℕ} {V : Fin ν → Type}
    (s : ∀ i : Fin ν, SigGraph (V i))
    (B : Finset (Fin ν → Bool))
    (u v : ∀ i : Fin ν, V i) where
  β : Fin ν → Bool
  memB : β ∈ B
  ne : u ≠ v
  coord : NepsCoord (fun i : Fin ν => (s i).edge) β u v
  edgeSign : ℤ
  edgeSign_eq : edgeSign = @signedNepsSign ν V s β u v coord

def underlyingSignedNepsAdj {ν : ℕ} {V : Fin ν → Type}
    (s : ∀ i : Fin ν, SigGraph (V i))
    (B : Finset (Fin ν → Bool))
    (u v : ∀ i : Fin ν, V i) : Prop :=
  Nonempty (@SignedNepsEdge ν V s B u v)

noncomputable def signedNepsGraph {ν : ℕ} {V : Fin ν → Type}
    (s : ∀ i : Fin ν, SigGraph (V i))
    (B : Finset (Fin ν → Bool)) :
    SigGraph (∀ i : Fin ν, V i) where
  edge := fun u v => @underlyingSignedNepsAdj ν V s B u v
  sign := fun {u v : ∀ i : Fin ν, V i}
    (h : @underlyingSignedNepsAdj ν V s B u v) =>
      (Classical.choice h).edgeSign

def ordinaryNepsAdj {ν : ℕ} {V : Fin ν → Type}
    (G : ∀ i : Fin ν, V i → V i → Prop)
    (B : Finset (Fin ν → Bool))
    (u v : ∀ i : Fin ν, V i) : Prop :=
  u ≠ v ∧ ∃ β : Fin ν → Bool, β ∈ B ∧ @NepsCoord ν V G β u v

def claim_1 : Prop :=
  ∀ (ν : ℕ), 0 < ν →
  ∀ (V : Fin ν → Type),
    (∀ i : Fin ν, Fintype (V i)) →
    (∀ i : Fin ν, Nonempty (V i)) →
  ∀ (s : ∀ i : Fin ν, SigGraph (V i)),
    (∀ i : Fin ν, ∀ {u v : V i}, (s i).edge u v → (s i).edge v u) →
    (∀ i : Fin ν, ∀ u : V i, ¬ (s i).edge u u) →
    (∀ i : Fin ν, ∀ {u v : V i} (h : (s i).edge u v) (h' : (s i).edge v u),
      (s i).sign h = (s i).sign h') →
    (∀ i : Fin ν, ∀ {u v : V i} (h : (s i).edge u v),
      (s i).sign h = (1 : ℤ) ∨ (s i).sign h = (-1 : ℤ)) →
  ∀ (B : Finset (Fin ν → Bool)),
    (∀ β : Fin ν → Bool, β ∈ B → β ≠ (fun _ : Fin ν => false)) →
    (∀ i : Fin ν, ∃ β : Fin ν → Bool, β ∈ B ∧ β i = true) →
  ∀ (u v : ∀ i : Fin ν, V i),
    (@signedNepsGraph ν V s B).edge u v ↔
      @ordinaryNepsAdj ν V (fun i : Fin ν => (s i).edge) B u v

end Audit.A3636s52
