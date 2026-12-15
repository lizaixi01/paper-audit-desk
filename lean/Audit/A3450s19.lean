import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s19

noncomputable def avgR {X : Type} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x : X, f x) / (Fintype.card X : ℝ)

noncomputable def ipR {X : Type} [Fintype X] (f g : X → ℝ) : ℝ :=
  avgR (fun x => f x * g x)

noncomputable def l1R {X : Type} [Fintype X] (f : X → ℝ) : ℝ :=
  avgR (fun x => |f x|)

noncomputable def linfR {X : Type} [Fintype X] (f : X → ℝ) : ℝ :=
  sSup (Set.range (fun x => |f x|))

noncomputable def assocMeas {X : Type} (p : ℝ) (ω : X → Bool) : X → ℝ :=
  fun x => if ω x = true then p⁻¹ else 0

noncomputable def supAbsIP {X : Type} [Fintype X] (p : ℝ) (ω : X → Bool)
    (S : Set (X → ℝ)) : ℝ :=
  sSup ((fun φ => |ipR (fun x => assocMeas p ω x - 1) φ|) '' S)

noncomputable def wgtR {X : Type} [Fintype X] (p : ℝ) (ω : X → Bool) : ℝ :=
  ∏ x : X, (if ω x = true then p else 1 - p)

noncomputable def probEventR {X : Type} [Fintype X] [DecidableEq X]
    (ε p : ℝ) (Γ Δ : Set (X → ℝ)) : ℝ := by
  classical
  exact ∑ ω ∈ Finset.univ.filter
    (fun ω : X → Bool => supAbsIP p ω Γ ≤ supAbsIP p ω Δ + 3 * ε),
    wgtR p ω

def claim_1 : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (ε R p : ℝ) (H : X → ℝ)
    (Γ Δ : Set (X → ℝ)),
    0 ≤ p → p ≤ 1 →
    (∀ x, 0 ≤ H x) → l1R H ≤ ε → linfR H ≤ R →
    (∀ φ ∈ Γ, ∃ ψ ∈ convexHull ℝ Δ, ∀ x, |φ x - ψ x| ≤ H x) →
    probEventR ε p Γ Δ ≥
      1 - 2 * Real.exp (-(ε ^ 2 * p * (Fintype.card X : ℝ)) / (3 * R ^ 2))

end Audit.A3450s19
