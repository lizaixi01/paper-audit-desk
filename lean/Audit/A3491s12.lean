import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s12

open Finset

open Classical in
noncomputable def energyE (H : Type) [AddCommGroup H] [Fintype H] (m : ℕ)
    (ω : H → ℝ) (Γ : Finset H) : ℝ :=
  ∑ γ : Fin m → H, ∑ γ' : Fin m → H,
    (∏ i, ω (γ i)) * (∏ j, ω (γ' j)) *
      (if ((∑ i, γ i) - (∑ j, γ' j)) ∈ Γ then 1 else 0)

open Classical in
noncomputable def energySharp (H : Type) [AddCommGroup H] [Fintype H] (t1 t2 : ℕ)
    (ω : H → ℝ) (Γ : Finset H) : ℝ :=
  if t1 = 0 ∧ t2 = 0 then 1 else
  ∑ Δ1 ∈ (univ : Finset H).powersetCard t1,
    ∑ Δ2 ∈ (univ : Finset H).powersetCard t2,
      if Disjoint Δ1 Δ2 then
        (∏ γ ∈ (Δ1 ∪ Δ2), ω γ) *
          (if ((∑ γ ∈ Δ1, γ) - (∑ γ' ∈ Δ2, γ')) ∈ Γ then 1 else 0)
      else 0

noncomputable def l2norm (H : Type) [Fintype H] (ω : H → ℝ) : ℝ :=
  Real.sqrt (∑ γ, (ω γ) ^ 2)

open Classical in
noncomputable def claim_1 : Prop :=
  ∀ (H : Type) [AddCommGroup H] [Fintype H],
    ∀ (Γ : Finset H) (ω : H → ℝ), (∀ γ, 0 ≤ ω γ) →
    ∀ m : ℕ, 2 ≤ m →
      energyE H m ω Γ ≤
        (2 : ℝ) ^ (4 * m) * ((m.factorial : ℝ)) ^ 2 * (l2norm H ω) ^ (2 * m) *
          ∑ t1 ∈ range (m + 1), ∑ t2 ∈ range (m + 1),
            (l2norm H ω) ^ (-(t1 : ℝ) - (t2 : ℝ)) /
              Real.sqrt (((m - t1).factorial : ℝ) * ((m - t2).factorial : ℝ)) *
              (⨆ l : H, energySharp H t1 t2 ω (Γ.image (· + l)))

end Audit.A3491s12
