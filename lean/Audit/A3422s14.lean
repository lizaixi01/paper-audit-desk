import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s14

def TypeSet {A : Type} {Form : Nat -> Type} (Sat : ∀ n : Nat, (Fin n -> A) -> Form n -> Prop) (n : Nat) : Type :=
  { s : Set (Form n) // ∃ a : Fin n -> A, s = { φ | Sat n a φ } }

def typOf {A : Type} {Form : Nat -> Type} (Sat : ∀ n : Nat, (Fin n -> A) -> Form n -> Prop) (n : Nat) (a : Fin n -> A) : TypeSet Sat n :=
  ⟨{ φ | Sat n a φ }, a, rfl⟩

def HasBehavior {Xi Omega : Type} {FormXi FormOmega : Nat -> Type} (SatXi : ∀ n : Nat, (Fin n -> Xi) -> FormXi n -> Prop) (SatOmega : ∀ n : Nat, (Fin n -> Omega) -> FormOmega n -> Prop) (f : Xi -> Omega) (B : ∀ n : Nat, Set (TypeSet SatXi n × TypeSet SatOmega n)) : Prop :=
  ∀ n : Nat, 1 ≤ n -> ∀ p : TypeSet SatXi n × TypeSet SatOmega n, p ∈ B n -> ∀ a : Fin n -> Xi, typOf SatXi n a = p.1 -> typOf SatOmega n (fun i => f (a i)) = p.2

def CompleteBehavior {Xi Omega : Type} {FormXi FormOmega : Nat -> Type} (SatXi : ∀ n : Nat, (Fin n -> Xi) -> FormXi n -> Prop) (SatOmega : ∀ n : Nat, (Fin n -> Omega) -> FormOmega n -> Prop) (B : ∀ n : Nat, Set (TypeSet SatXi n × TypeSet SatOmega n)) : Prop :=
  ∀ n : Nat, 1 ≤ n -> ∀ s : TypeSet SatXi n, ∃ t : TypeSet SatOmega n, (s, t) ∈ B n

def IsCanonical {Xi Omega : Type} {FormXi FormOmega : Nat -> Type} (SatXi : ∀ n : Nat, (Fin n -> Xi) -> FormXi n -> Prop) (SatOmega : ∀ n : Nat, (Fin n -> Omega) -> FormOmega n -> Prop) (f : Xi -> Omega) : Prop :=
  ∃ B : ∀ n : Nat, Set (TypeSet SatXi n × TypeSet SatOmega n), HasBehavior SatXi SatOmega f B ∧ CompleteBehavior SatXi SatOmega B

def claim_1 : Prop :=
  ∀ (Xi Omega : Type) (FormXi FormOmega : Nat -> Type)
    (SatXi : ∀ n : Nat, (Fin n -> Xi) -> FormXi n -> Prop)
    (SatOmega : ∀ n : Nat, (Fin n -> Omega) -> FormOmega n -> Prop)
    (f : Xi -> Omega),
    IsCanonical SatXi SatOmega f ->
    ∃ F : ∀ n : { n : Nat // 1 ≤ n }, TypeSet SatXi n.1 -> TypeSet SatOmega n.1,
      ∀ (n : { n : Nat // 1 ≤ n }) (a : Fin n.1 -> Xi),
        F n (typOf SatXi n.1 a) = typOf SatOmega n.1 (fun i => f (a i))

end Audit.A3422s14
