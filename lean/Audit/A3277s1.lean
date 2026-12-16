import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3277s1

noncomputable def iterSet (n : ℕ) (X : Type) [Fintype X]
    (A : ℕ → Type) [∀ i, Fintype (A i)] (f : ∀ i, X → A i) :
    Set (Fin (n + 1) → X) :=
  {x | ∀ i : Fin n, f (i.val + 1) (x (Fin.castSucc i)) = f (i.val + 1) (x (Fin.succ i))}

noncomputable def iterCard (n : ℕ) (X : Type) [Fintype X]
    (A : ℕ → Type) [∀ i, Fintype (A i)] (f : ∀ i, X → A i) : ℕ :=
  (iterSet n X A f).ncard

def claim_1 : Prop :=
  ∀ (n : ℕ) (X : Type) [Fintype X] (A : ℕ → Type) [∀ i, Fintype (A i)]
    (f : ∀ i, X → A i) (M : ℕ), 1 ≤ M →
      ((iterCard n X A f : ℚ) ^ M
        ≤ (2 : ℚ) ^ (-(n : ℤ))
            * (((Fintype.card X : ℚ) ^ (n + 1))
                / ∏ i : Fin n, ((Fintype.card (A (i.val + 1)) : ℚ))) ^ M)

end Audit.A3277s1
