import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3886s1

structure PaperMultiset (α : Type) [DecidableEq α] where
  underlying : Finset α
  multiplicity : α → Nat
  mem_iff : ∀ a, a ∈ underlying ↔ 0 < multiplicity a

def multisetSum {α β : Type} [DecidableEq α] [AddCommMonoid β]
    (f : α → β) (X : PaperMultiset α) : β :=
  X.underlying.sum (fun a => X.multiplicity a • f a)

def relu {n : Nat} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => max (x i) 0

def claim_1 : Prop :=
  ∃ d : Nat,
    letI : DecidableEq (Fin d → ℝ) := Classical.decEq _
    ∃ e : Nat,
      ∃ X1 X2 : PaperMultiset (Fin d → ℝ),
        X1 ≠ X2 ∧
        ∀ W : (Fin d → ℝ) →ₗ[ℝ] (Fin e → ℝ),
          multisetSum (fun x => relu (W x)) X1 =
            multisetSum (fun x => relu (W x)) X2

end Audit.A3886s1
