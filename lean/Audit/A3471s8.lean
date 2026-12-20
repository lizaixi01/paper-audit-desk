import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3471s8

open scoped BigOperators ENNReal
noncomputable def lp {d : ℕ} (v : Fin d → ℝ) (p : ℝ) : ℝ := (∑ i,|v i|^p)^(1/p)
def samples (d n : ℕ) (q a : ℝ) (X : Fin n → Fin d → ℝ) : Set (Fin n → ℝ) :=
  {u | ∃ w : Fin d → ℝ,lp w q≤a ∧ ∀ i,u i=∑ j,w j*X i j}
def claim_1 : Prop :=
  ∀ d n : ℕ,∀ (p q a b γ : ℝ) (hγ : 0<γ),
    0<d → 0<n → 2≤p → 1/p+1/q=1 → 0<a → 0<b →
    ∀ X : Fin n → Fin d → ℝ,(∀ i,lp (X i) p≤b) →
      Metric.coveringNumber ⟨γ,le_of_lt hγ⟩ (samples d n q a X)≠⊤ ∧
      Real.logb 2 ((Metric.coveringNumber ⟨γ,le_of_lt hγ⟩ (samples d n q a X)).toNat:ℝ)≤
        36*(p-1)*(a^2*b^2/γ^2)*Real.logb 2 (2*(Int.ceil (4*a*b/γ+2):ℝ)+1)

end Audit.A3471s8
