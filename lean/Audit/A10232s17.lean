import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s17

noncomputable def l2sq {α : Type*} [Fintype α] (v : α → ℝ) : ℝ :=
  ∑ a : α, (v a) ^ 2

noncomputable def l1norm {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  ∑ i : Fin p, |v i|

def sparse {p : ℕ} (S : ℕ) (v : Fin p → ℝ) : Prop :=
  ∃ T : Finset (Fin p), T.card ≤ S ∧ ∀ i : Fin p, i ∉ T → v i = 0

noncomputable def restrictedVector {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (T : Finset (Fin p))
    (c : {j : Fin p // j ∈ T} → ℝ) : Fin n → ℝ :=
  fun i : Fin n => ∑ j : {j : Fin p // j ∈ T}, X i j.1 * c j

noncomputable def IsRestrictedIsometry {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (S : ℕ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧
    ∀ T : Finset (Fin p), T.card ≤ S →
      ∀ c : {j : Fin p // j ∈ T} → ℝ,
        (1 - δ) * l2sq c ≤ l2sq (restrictedVector X T c) ∧
        l2sq (restrictedVector X T c) ≤ (1 + δ) * l2sq c

noncomputable def restrictedIsometryConstant {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (S : ℕ) : ℝ :=
  sInf {δ : ℝ | IsRestrictedIsometry X S δ}

noncomputable def IsRestrictedOrthogonality {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (S S' : ℕ) (θ : ℝ) : Prop :=
  0 ≤ θ ∧
    ∀ (T U : Finset (Fin p)), Disjoint T U →
      T.card ≤ S → U.card ≤ S' →
        ∀ (c : {j : Fin p // j ∈ T} → ℝ) (d : {j : Fin p // j ∈ U} → ℝ),
          |∑ i : Fin n,
              restrictedVector X T c i * restrictedVector X U d i| ≤
            θ * Real.sqrt (l2sq c) * Real.sqrt (l2sq d)

noncomputable def restrictedOrthogonalityConstant {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (S S' : ℕ) : ℝ :=
  sInf {θ : ℝ | IsRestrictedOrthogonality X S S' θ}

noncomputable def NoiselessFeasible {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (β γ : Fin p → ℝ) : Prop :=
  ∀ j : Fin p,
    ∑ i : Fin n,
      X i j * (∑ k : Fin p, X i k * (β k - γ k)) = 0

noncomputable def IsNoiselessSelector {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (β γ : Fin p → ℝ) : Prop :=
  NoiselessFeasible X β γ ∧
    ∀ η : Fin p → ℝ,
      NoiselessFeasible X β η → l1norm γ ≤ l1norm η

noncomputable def NoiselessExact {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ) : Prop :=
  ∀ γ : Fin p → ℝ, IsNoiselessSelector X β γ → γ = β

noncomputable def mainCondition {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (S : ℕ) : Prop :=
  restrictedIsometryConstant X (2 * S) +
      restrictedOrthogonalityConstant X S (2 * S) < 1

noncomputable def priorCondition {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (S : ℕ) : Prop :=
  restrictedIsometryConstant X S +
      restrictedOrthogonalityConstant X S S +
      restrictedOrthogonalityConstant X S (2 * S) < 1

noncomputable def claim_1 : Prop :=
  ∀ (n p S : ℕ) (X : Matrix (Fin n) (Fin p) ℝ),
    (∀ j : Fin p, ∑ i : Fin n, (X i j) ^ 2 = 1) →
    3 * S ≤ p →
    ((∀ β : Fin p → ℝ,
        sparse S β → mainCondition X S → NoiselessExact X β) ∧
      (priorCondition X S → mainCondition X S))

end Audit.A10232s17
