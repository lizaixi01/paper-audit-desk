import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s28

open scoped Classical

noncomputable def tSubsetMean (α : Type) [Fintype α] [DecidableEq α] (t : ℕ)
    (F : {A : Finset α // A.card = t} → ℝ) : ℝ :=
  (∑ S : {A : Finset α // A.card = t}, F S) /
    (Fintype.card ({A : Finset α // A.card = t}) : ℝ)

noncomputable def tSubsetTail (α : Type) [Fintype α] [DecidableEq α] (t : ℕ)
    (F : {A : Finset α // A.card = t} → ℝ) (lam : ℝ) : ℝ :=
  (((Finset.univ : Finset ({A : Finset α // A.card = t})).filter
      (fun S => lam ≤ |F S - tSubsetMean α t F|)).card : ℝ) /
    (Fintype.card ({A : Finset α // A.card = t}) : ℝ)

def claim_1 : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (t : ℕ) (c lam : ℝ),
    0 < c → 0 < lam → 0 < t → t ≤ Fintype.card α →
    ∀ F : {A : Finset α // A.card = t} → ℝ,
      (∀ U V : {A : Finset α // A.card = t},
        (U.1 ∩ V.1).card = t - 1 → |F U - F V| ≤ c) →
      tSubsetTail α t F lam ≤
        2 * Real.exp (-(lam ^ 2) / (2 * c ^ 2 * (t : ℝ)))

end Audit.A3450s28
