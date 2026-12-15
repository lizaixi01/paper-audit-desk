import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3800s13

/-- Squared norm of Z applied to b_e, times w_e, i.e. ‖Z b_eᵀ‖² w_e. -/
noncomputable def zw {V : Type} {E : Type} [Fintype V] [Fintype E] {r : ℕ} [Fintype (Fin r)]
    (Z : Fin r → V → ℝ) (b : E → V → ℝ) (w : E → ℝ) (e : E) : ℝ :=
  (∑ i, (∑ v, Z i v * b e v) ^ 2) * w e

/-- The denominator Σ_e ‖Z b_eᵀ‖² w_e. -/
noncomputable def zwTotal {V : Type} {E : Type} [Fintype V] [Fintype E] {r : ℕ} [Fintype (Fin r)]
    (Z : Fin r → V → ℝ) (b : E → V → ℝ) (w : E → ℝ) : ℝ :=
  ∑ e, zw Z b w e

/-- The sampling probability
p'_e = p'_{(u,v)} = (1/2)(‖Z b_eᵀ‖² w_e / Σ_e ‖Z b_eᵀ‖² w_e + 1/(n min(deg u, deg v))). -/
noncomputable def pprime {V : Type} {E : Type} [Fintype V] [Fintype E] {r : ℕ} [Fintype (Fin r)]
    (endp : E → V × V) (w : E → ℝ) (b : E → V → ℝ)
    (Z : Fin r → V → ℝ) (deg : V → ℝ) (n : ℕ) (e : E) : ℝ :=
  1 / 2 * (zw Z b w e / zwTotal Z b w
    + 1 / (n * min (deg (endp e).1) (deg (endp e).2)))

/-- Section 5: sampling with probabilities p' satisfies the requirements of both
Corollary 3.5 (with α = 2) and Lemma 5.2 (with β = 1/2). -/
def claim_1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (r : ℕ) [Fintype (Fin r)]
    (endp : E → V × V) (w : E → ℝ) (b : E → V → ℝ)
    (Z : Fin r → V → ℝ) (deg : V → ℝ) (n : ℕ),
    ∀ e : E,
      -- requirement of Lemma 5.2 with β = 1/2:
      -- p'_{(u,v)} ≥ (1/2) / (n * min(deg u, deg v))
      pprime endp w b Z deg n e
        ≥ (1 / 2) / (n * min (deg (endp e).1) (deg (endp e).2))
      ∧
      -- requirement of Corollary 3.5 with α = 2 (taking Z_e = ‖Z b_eᵀ‖²):
      -- p'_e ≥ (1/2) * (w_e Z_e / Σ_e w_e Z_e)
      pprime endp w b Z deg n e
        ≥ (1 / 2) * (zw Z b w e / zwTotal Z b w)

end Audit.A3800s13
