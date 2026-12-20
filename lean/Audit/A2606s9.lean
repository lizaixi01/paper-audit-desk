import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2606s9

open scoped BigOperators Classical
abbrev IMat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
def weighing {n : ℕ} (k : ℕ) (M : IMat n) : Prop :=
  (∀ i j,M i j= -1 ∨ M i j=0 ∨ M i j=1) ∧ M*M.transpose=(k:ℤ) • 1
def unbiased {n : ℕ} (k : ℕ) (M N : IMat n) : Prop :=
  ∃ m : ℕ,∃ L : IMat n,k=m*m ∧ weighing k L ∧ M*N.transpose=(m:ℤ) • L
def matFamily (f n k : ℕ) : Prop :=
  ∃ S : Finset (IMat n),S.card=f ∧
    ((∀ M∈S,weighing k M) ∧ ∀ M∈S,∀ N∈S,M≠N → unbiased k M N)
def dot {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ i,u i*v i
def angles {n : ℕ} (X : Finset (Fin n → ℝ)) : Set ℝ :=
  {r | ∃ x∈X,∃ y∈X,x≠y ∧ r=dot x y}
def sphereFamily (f n k : ℕ) : Prop :=
  ∃ X : Finset (Fin n → ℝ),
    (∀ x∈X,∑ i,(x i)^2=1) ∧
    angles X={(Real.sqrt (k:ℝ))⁻¹,-((Real.sqrt (k:ℝ))⁻¹),0} ∧
    ∃ B : Fin (f+1) → Finset (Fin n → ℝ),
      (∀ x∈X,∃! i,x∈B i) ∧ (∀ i,∀ x∈B i,x∈X) ∧
      ∀ i,(B i).card=n ∧ (∀ x∈B i,∑ j,(x j)^2=1) ∧
        ∀ x∈B i,∀ y∈B i,x≠y → dot x y=0
def claim_1 : Prop :=
  ∀ f n k : ℕ,2≤f → 0<n → 0<k → (matFamily f n k ↔ sphereFamily f n k)

end Audit.A2606s9
