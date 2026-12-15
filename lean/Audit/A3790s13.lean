import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3790s13

open scoped BigOperators

/-- Sampling probabilities p'_e = p'_(u,v) from Section 5 of the paper, where
`z e` denotes ‖Z b_eᵀ‖² (the approximate effective resistance of edge `e`). -/
noncomputable def pprime {V E : Type} [Fintype E] (w z : E → ℝ) (n : ℕ)
    (src tgt : E → V) (deg : V → ℕ) (e : E) : ℝ :=
  (1 / 2 : ℝ) * ((z e * w e) / (∑ e', z e' * w e')
    + 1 / ((n : ℝ) * (min (deg (src e)) (deg (tgt e)) : ℝ)))

/-- Section 5, final paragraph: sampling with probabilities
p'_(u,v) = (1/2)(‖Zb_eᵀ‖² w_e / Σ_e ‖Zb_eᵀ‖² w_e + 1/(n min(deg u, deg v)))
satisfies the requirements of Corollary approxok (with α = 2) and of
Lemma mindeg (with β = 1/2). -/
def claim_1 : Prop := ∀ (V E : Type) [Fintype V] [Fintype E] [Nonempty E],
  ∀ (w R z : E → ℝ) (src tgt : E → V) (deg : V → ℕ),
  (Fintype.card V > 0) →
  (∀ e, w e > 0) →
  (∀ e, R e > 0) →
  (∀ e, z e ≥ R e) →
  ((∃ Z : E → ℝ,
      (∀ e, Z e ≥ R e / 2) ∧
      (∑ e, w e * Z e ≤ 2 * ∑ e, w e * R e) ∧
      (∀ e, pprime w z (Fintype.card V) src tgt deg e
        = w e * Z e / ∑ e', w e' * Z e')) ∧
    (∀ e, pprime w z (Fintype.card V) src tgt deg e
      ≥ (1 / 2 : ℝ) / ((Fintype.card V : ℝ) * (min (deg (src e)) (deg (tgt e)) : ℝ))))

end Audit.A3790s13
