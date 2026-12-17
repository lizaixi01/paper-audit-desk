import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3858s24

open Finset
open scoped Classical

def labels {n : ℕ} (S : Finset (Fin n)) : Set ℕ :=
  {a | ∃ i ∈ S, i.val = a}

def printedPosition {F : Type} [Field F] {k h : ℕ} (C : Fin h → Fin k → F) : Prop :=
  ∀ (I : Finset (Fin h)) (J : Finset (Fin k)) (e : I ≃ J),
    (∀ j : I, C j.val (e j).val ≠ 0) →
    ∃ (R : Finset (Fin k)) (T : Finset (Fin h)),
      labels R = labels I ∧ labels T = labels J ∧
        Function.Bijective (fun a : T → F => fun i : R => ∑ j : T, C j.val i.val * a j)

def erasureObservations {F : Type} [Field F] {k h : ℕ} (C : Fin h → Fin k → F)
    (missing : Finset (Fin k)) (surviving : Finset (Fin h)) (x : Fin k → F) :
    ({i : Fin k // i ∉ missing} → F) × (surviving → F) :=
  (fun i => x i.val, fun j => ∑ i, C j.val i * x i)

def decodesHallPatterns {F : Type} [Field F] {k h : ℕ} (C : Fin h → Fin k → F) : Prop :=
  ∀ (missing : Finset (Fin k)) (surviving : Finset (Fin h)),
    (∀ A ⊆ missing, A.card ≤ (surviving.filter fun j => ∃ i ∈ A, C j i ≠ 0).card) →
      Function.Injective (erasureObservations C missing surviving)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (k h : ℕ) (F : Type) [Field F] [Fintype F] (C : Fin h → Fin k → F),
    printedPosition C ↔ decodesHallPatterns C

end Audit.A3858s24
