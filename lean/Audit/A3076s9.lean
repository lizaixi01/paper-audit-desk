import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s9

open Classical

noncomputable def setIndicator {V : Type*} [DecidableEq V] (S : Finset V) :
    Finset V → ℝ := fun T => if T = S then 1 else 0

noncomputable def tPair {V : Type*} [DecidableEq V] (A B : Finset V) :
    Finset V → ℝ :=
  setIndicator (A ∪ B) - setIndicator A - setIndicator B + setIndicator (A ∩ B)

noncomputable def hSetFun {V : Type*} [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)) (X : Finset V) : Finset V → ℝ :=
  - setIndicator X
    + ∑ e ∈ H.filter (fun e => e ⊆ X), setIndicator e
    - ∑ v ∈ X,
        (((H.filter (fun e => e ⊆ X ∧ v ∈ e)).card : ℝ) - 1) • setIndicator {v}

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)), (∀ e ∈ H, e.card = 2) →
    ∀ A1 A2 : Finset V,
      hSetFun H (A1 ∪ A2)
        = hSetFun H A1 + hSetFun H A2 - hSetFun H (A1 ∩ A2) - tPair A1 A2

end Audit.A3076s9
