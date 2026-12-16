import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Fin.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5082s1

noncomputable def faceSum {V : Type} {m : ℕ}
    (f : (Fin m → V) → ℝ) (v : Fin (m+1) → V) : ℝ :=
  ∑ j : Fin (m+1), (-1 : ℝ) ^ j.val * f (v ∘ j.succAbove)

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (K : Set (Set V)),
    (∀ x : V, {x} ∈ K) →
    (∀ s ∈ K, ∀ t : Set V, t.Nonempty → t ⊆ s → t ∈ K) →
    ∀ (k : ℕ) (f : (Fin (k+1) → V) → ℝ),
    (∀ v, (¬Function.Injective v ∨ Set.range v ∉ K) → f v = 0) →
    (∀ v (σ : Equiv.Perm (Fin (k+1))),
      f (v ∘ σ) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • f v) →
    ∀ w : Fin (k+3) → V, Function.Injective w → Set.range w ∈ K →
      faceSum (faceSum f) w = 0

end Audit.A5082s1
