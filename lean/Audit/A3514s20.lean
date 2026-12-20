import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3514s20

open scoped BigOperators

open Classical
noncomputable def counted {m : ℕ} (ω : {p : Fin m × Fin m // p.1 < p.2} → Bool) : Finset (Finset (Fin m)) :=
  Finset.univ.filter (fun s : Finset (Fin m) =>
    s.card = 3 ∧ ∀ i ∈ s, ∀ j ∈ s, ∀ h : i < j, ω ⟨(i,j),h⟩ = true)
def claim_1 : Prop :=
  ∀ (m : ℕ) (p : ℝ) (ω : {p : Fin m × Fin m // p.1 < p.2} → Bool),
    (m.choose 3 : ℝ) ≤ 2*(m.choose 3 : ℝ)*p^3 →
    ((counted ω).card : ℝ) ≤ 2*(m.choose 3 : ℝ)*p^3

end Audit.A3514s20
