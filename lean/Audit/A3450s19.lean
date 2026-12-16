import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s19

noncomputable def avgFun (X : Type) [Fintype X] (f : X → ℝ) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ * ∑ x : X, f x

noncomputable def innerFun (X : Type) [Fintype X] (f g : X → ℝ) : ℝ :=
  avgFun X (fun x => f x * g x)

noncomputable def l1Fun (X : Type) [Fintype X] (f : X → ℝ) : ℝ :=
  avgFun X (fun x => |f x|)

noncomputable def lInfFun (X : Type) [Fintype X] (f : X → ℝ) : ℝ :=
  ⨆ x : X, |f x|

noncomputable def assocMeas (X : Type) (p : ℝ) (U : Set X) : X → ℝ :=
  Set.indicator U (fun _ => p⁻¹)

noncomputable def configWeight (X : Type) [Fintype X] (p : ℝ) (ω : X → Bool) : ℝ :=
  ∏ x : X, if ω x then p else 1 - p

noncomputable def probEvent (X : Type) [Fintype X] (p : ℝ) (E : Set (X → Bool)) : ℝ :=
  letI : DecidableEq X := Classical.decEq X
  ∑ ω : X → Bool, Set.indicator E (configWeight X p) ω

def claim_1 : Prop :=
  ∀ (X : Type) [Fintype X] [Nonempty X] (ε R p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    (H : X → ℝ) (hH : ∀ x, 0 ≤ H x) (hH1 : l1Fun X H ≤ ε) (hHinf : lInfFun X H ≤ R)
    (Γ Δ : Set (X → ℝ))
    (hΓΔ : ∀ φ ∈ Γ, ∃ ψ ∈ convexHull ℝ Δ, ∀ x, |φ x - ψ x| ≤ H x),
    1 - 2 * Real.exp (-(ε ^ 2 * p * (Fintype.card X : ℝ) / (3 * R ^ 2))) ≤
      probEvent X p
        {ω : X → Bool |
          (⨆ φ ∈ Γ, |innerFun X (assocMeas X p {x : X | ω x = true} - 1) φ|) ≤
            (⨆ ψ' ∈ Δ, |innerFun X (assocMeas X p {x : X | ω x = true} - 1) ψ'|) + 3 * ε}

end Audit.A3450s19
