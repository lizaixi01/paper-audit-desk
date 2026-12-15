import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s22

noncomputable def k3 : SimpleGraph (Fin 3) :=
  SimpleGraph.completeGraph (Fin 3)

noncomputable def twoK3 : SimpleGraph (Fin 3 ⊕ Fin 3) :=
  k3.sum k3

noncomputable def k3TimesK2 : SimpleGraph (Fin 3 × Bool) where
  Adj x y := x.2 ≠ y.2 ∧ x.1 ≠ y.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable def homWeight {V W : Type*} [Fintype V]
    (activity : W → MvPolynomial W ℝ)
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) : MvPolynomial W ℝ :=
  ∏ v, activity (f v)

noncomputable def weightedHomCount {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (activity : W → MvPolynomial W ℝ)
    (target : W → ℕ) : ℕ := by
  classical
  exact Fintype.card
    {f : G →g H // (homWeight activity f).coeff (Finsupp.equivFunOnFinite.symm target) = 1}

noncomputable def claim_1 : Prop :=
  let activity : Fin 3 → MvPolynomial (Fin 3) ℝ := fun i => MvPolynomial.X i
  weightedHomCount twoK3 k3 activity (fun _ => 2) = 36 ∧
    weightedHomCount k3TimesK2 k3 activity (fun _ => 2) = 24

end Audit.A3613s22
