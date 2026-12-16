import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s17

def IsAutRel {D : Type} (Rels : ∀ n : ℕ, Set (Set (Fin n → D))) (e : D → D) : Prop :=
  Function.Bijective e ∧
    ∀ (n : ℕ) (S : Set (Fin n → D)), S ∈ Rels n → ∀ a : Fin n → D,
      (a ∈ S ↔ (fun i => e (a i)) ∈ S)

def SameType {D : Type} (Rels : ∀ n : ℕ, Set (Set (Fin n → D))) {n : ℕ}
    (a b : Fin n → D) : Prop :=
  ∃ e : D → D, IsAutRel Rels e ∧ ∀ i, e (a i) = b i

def IsCanonical {D E : Type}
    (Xi : ∀ n : ℕ, Set (Set (Fin n → D)))
    (Omega : ∀ n : ℕ, Set (Set (Fin n → E)))
    (f : D → E) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ a b : Fin n → D,
    SameType Xi a b →
      SameType Omega (fun i => f (a i)) (fun i => f (b i))

inductive InGenMonoid {D : Type} (S : Set (D → D)) : (D → D) → Prop
  | ofMem {g : D → D} : g ∈ S → InGenMonoid S g
  | idMem : InGenMonoid S (fun x => x)
  | compMem {g h : D → D} :
      InGenMonoid S g → InGenMonoid S h → InGenMonoid S (fun x => g (h x))

def GeneratesOver {D : Type}
    (Delta : ∀ n : ℕ, Set (Set (Fin n → D))) (f g : D → D) : Prop :=
  InGenMonoid ({f} ∪ {e | IsAutRel Delta e}) g

def claim_1 : Prop :=
  ∀ (D : Type) (Delta : ∀ n : ℕ, Set (Set (Fin n → D))) (f : D → D),
    GeneratesOver Delta f (fun x => x) ∧ IsCanonical Delta Delta (fun x => x)

end Audit.A3422s17
