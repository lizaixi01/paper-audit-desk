import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5121s25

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

private noncomputable def support {F X : Type} [Field F] [Fintype X] (v : X → F) : Finset X :=
  univ.filter fun i => v i ≠ 0

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (k h : ℕ) (F : Type) [Field F] [Fintype F] (C : Fin h → Fin k → F),
    printedPosition C →
    ∀ (B : Finset (Fin h)) (μ : Fin h → F) (I : Finset (Fin k)),
      (∀ j, j ∈ B ↔ μ j ≠ 0) →
      I = (B.biUnion fun j => support (C j)) \ support (∑ j, μ j • C j) →
      ∀ A ⊆ I, A.card < (B.filter fun j => ∃ i ∈ A, C j i ≠ 0).card

end Audit.A5121s25
