import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2710s18

open scoped BigOperators

noncomputable def klDiv {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i * Real.log (x i / y i) - x i + y i)

noncomputable def rowSum {n : ℕ} (X : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, (X i j)

noncomputable def colSum {n : ℕ} (X : Fin n → Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i : Fin n, (X i j)

noncomputable def costInner {n : ℕ} (C X : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (∑ j : Fin n, (C i j * X i j))

noncomputable def entropyH {n : ℕ} (X : Fin n → Fin n → ℝ) : ℝ :=
  -(∑ i : Fin n, (∑ j : Fin n, (X i j * (Real.log (X i j) - 1))))

noncomputable def totalMass {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (a i)

noncomputable def uotF {n : ℕ} (a b : Fin n → ℝ) (C : Fin n → Fin n → ℝ) (τ : ℝ)
    (X : Fin n → Fin n → ℝ) : ℝ :=
  costInner C X + τ * klDiv (rowSum X) a + τ * klDiv (colSum X) b

noncomputable def uotG {n : ℕ} (a b : Fin n → ℝ) (C : Fin n → Fin n → ℝ) (τ η : ℝ)
    (X : Fin n → Fin n → ℝ) : ℝ :=
  costInner C X - η * entropyH X + τ * klDiv (rowSum X) a +
    τ * klDiv (colSum X) b

noncomputable def sinkhornPlan {n : ℕ} (C : Fin n → Fin n → ℝ) (η : ℝ)
    (u v : Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => Real.exp (u i / η) * Real.exp (-(C i j / η)) * Real.exp (v j / η)

def nonnegMatrix {n : ℕ} (X : Fin n → Fin n → ℝ) : Prop :=
  ∀ (i j : Fin n), 0 ≤ X i j

noncomputable def quantityS {n : ℕ} (a b : Fin n → ℝ) : ℝ :=
  (totalMass a + totalMass b) / 2 + (1 : ℝ) / 2 +
    (1 : ℝ) / (4 * Real.log (n : ℝ))

noncomputable def quantityT {n : ℕ} (a b : Fin n → ℝ) : ℝ :=
  ((totalMass a + totalMass b) / 2) *
      (Real.log ((totalMass a + totalMass b) / 2) + 2 * Real.log (n : ℝ) - 1) +
    Real.log (n : ℝ) + (5 : ℝ) / 2

noncomputable def quantityU {n : ℕ} (a b : Fin n → ℝ) (τ eps : ℝ) : ℝ :=
  max (quantityS a b + quantityT a b)
    (max (2 * eps)
      (max (4 * eps * Real.log (n : ℝ) / τ)
        (4 * eps * (totalMass a + totalMass b) * Real.log (n : ℝ) / τ)))

noncomputable def sinkhornState {n : ℕ} (a b : Fin n → ℝ) (C : Fin n → Fin n → ℝ)
    (τ η : ℝ) : ℕ → (Fin n → ℝ) × (Fin n → ℝ)
  | 0 => (fun _ => (0 : ℝ), fun _ => (0 : ℝ))
  | k + 1 =>
      let p := sinkhornState a b C τ η k
      let X := sinkhornPlan C η p.1 p.2
      if k % 2 = 0 then
        ((fun i : Fin n => (p.1 i / η + Real.log (a i) - Real.log (rowSum X i)) *
          (η * τ / (η + τ))), p.2)
      else
        (p.1, (fun j : Fin n => (p.2 j / η + Real.log (b j) - Real.log (colSum X j)) *
          (η * τ / (η + τ))))

noncomputable def sinkhornPlanAt {n : ℕ} (a b : Fin n → ℝ) (C : Fin n → Fin n → ℝ)
    (τ η : ℝ) (k : ℕ) : Fin n → Fin n → ℝ :=
  let p := sinkhornState a b C τ η k
  sinkhornPlan C η p.1 p.2

def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  ∀ (a b : Fin n → ℝ) (C : Fin n → Fin n → ℝ) (τ eps eta : ℝ) (k : ℕ)
    (Xstar Xhat : Fin n → Fin n → ℝ),
    (∀ i : Fin n, 0 < a i) →
    (∀ i : Fin n, 0 < b i) →
    0 < totalMass a →
    0 < totalMass b →
    0 < τ →
    (∀ (i j : Fin n), 0 ≤ C i j) →
    0 < eps →
    0 < eta →
    nonnegMatrix Xstar →
    nonnegMatrix Xhat →
    (∀ Y : Fin n → Fin n → ℝ,
      nonnegMatrix Y →
      uotG a b C τ eta Xstar ≤ uotG a b C τ eta Y) →
    (∀ Y : Fin n → Fin n → ℝ,
      nonnegMatrix Y →
      uotF a b C τ Xhat ≤ uotF a b C τ Y) →
    eta = eps / quantityU a b τ eps →
    eta ≤ eps / (quantityS a b + quantityT a b) →
    uotF a b C τ (sinkhornPlanAt a b C τ eta k) - uotF a b C τ Xhat ≤
      (uotG a b C τ eta (sinkhornPlanAt a b C τ eta k) -
          uotG a b C τ eta Xstar) +
        eta * (entropyH (sinkhornPlanAt a b C τ eta k) - entropyH Xhat) →
    entropyH (sinkhornPlanAt a b C τ eta k) - entropyH Xhat ≤ quantityT a b →
    uotG a b C τ eta (sinkhornPlanAt a b C τ eta k) -
        uotG a b C τ eta Xstar ≤ eta * quantityS a b →
    (uotF a b C τ (sinkhornPlanAt a b C τ eta k) - uotF a b C τ Xhat ≤
        eta * quantityS a b + eta * quantityT a b) ∧
      (eta * quantityS a b + eta * quantityT a b ≤ eps)

end Audit.A2710s18
