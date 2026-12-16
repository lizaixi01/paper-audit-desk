import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3277s1

noncomputable def iterCard (n : ℕ) (X : Type) (A : ℕ → Type) (f : ∀ i, X → A i) : ℕ :=
  Nat.card { x : Fin (n + 1) → X // ∀ i : Fin (n + 1), f i.val (x ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩) = f i.val (x i) }

def claim_1 : Prop :=
  ∀ (n : ℕ) (X : Type) (A : ℕ → Type) [Fintype X] [∀ i, Fintype (A i)] (f : ∀ i, X → A i) (M : ℤ),
    ((iterCard n X A f : ℝ) ^ M ≤
      (2 : ℝ) ^ (-(n : ℤ)) *
        (((Nat.card X : ℝ) ^ (n + 1) /
          ∏ i ∈ Finset.Icc 1 n, (Nat.card (A i) : ℝ)) ^ M))

end Audit.A3277s1
