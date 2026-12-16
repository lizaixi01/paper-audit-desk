import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s9

noncomputable def isFullRankLattice (d : ℕ) (Γ : AddSubgroup (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∃ ε > (0 : ℝ), ∀ v ∈ Γ, ‖v‖ < ε → v = 0) ∧
  (∃ (B : Fin d → EuclideanSpace ℝ (Fin d)),
    (∀ i, B i ∈ Γ) ∧ LinearIndependent ℝ B ∧ Submodule.span ℝ (Set.range B) = ⊤)

noncomputable def generatesOverZ (d : ℕ) (Γ : AddSubgroup (EuclideanSpace ℝ (Fin d)))
    (w : Fin d → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ v ∈ Γ, ∃ a : Fin d → ℤ, v = ∑ i, (a i : ℝ) • w i

noncomputable def covolume (d : ℕ) (Γ : AddSubgroup (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf {x : ℝ | ∃ (B : Fin d → EuclideanSpace ℝ (Fin d)),
    (∀ i, B i ∈ Γ) ∧ LinearIndependent ℝ B ∧
    Submodule.span ℤ (Set.range B) = Submodule.span ℤ ↑Γ ∧
    x = |Matrix.det (Matrix.of (fun i j => (B i) j))|}

noncomputable def claim_1 : Prop :=
  ∃ (C : ℝ), C > 0 ∧
    ∀ (d : ℕ) (Γ : AddSubgroup (EuclideanSpace ℝ (Fin d))),
      isFullRankLattice d Γ →
      ∃ (w : Fin d → EuclideanSpace ℝ (Fin d)),
        (∀ i, w i ∈ Γ) ∧
        LinearIndependent ℝ w ∧
        generatesOverZ d Γ w ∧
        (∏ i, ‖w i‖) ≤ (C * (d : ℝ)) ^ (C * (d : ℝ)) * covolume d Γ

end Audit.A3562s9
