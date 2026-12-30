import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s14

noncomputable def l1Norm (p : ℕ) (βt : Fin p → ℝ) : ℝ :=
  ∑ i : Fin p, |βt i|

noncomputable def l2Norm (n : ℕ) (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (v i) ^ 2)

noncomputable def lInfNorm (p : ℕ) (v : Fin p → ℝ) : ℝ :=
  ⨆ i : Fin p, |v i|

noncomputable def residual {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (βt : Fin p → ℝ) : Fin n → ℝ :=
  y - Matrix.mulVec X βt

def dsFeasible {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam_p σ : ℝ) : Set (Fin p → ℝ) :=
  {βt : Fin p → ℝ | lInfNorm p (Matrix.mulVec (Matrix.transpose X) (residual X y βt)) ≤ lam_p * σ}

noncomputable def onesVec (p : ℕ) : Fin p → ℝ :=
  fun _ => 1

noncomputable def lpObjective (p : ℕ) (v : (Fin p → ℝ) × (Fin p → ℝ)) : ℝ :=
  ∑ i : Fin p, v.1 i

def lpFeasible {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam_p σ : ℝ) : Set ((Fin p → ℝ) × (Fin p → ℝ)) :=
  {v : (Fin p → ℝ) × (Fin p → ℝ) |
    -v.1 ≤ v.2 ∧ v.2 ≤ v.1 ∧
    -((lam_p * σ) • onesVec p) ≤ Matrix.mulVec (Matrix.transpose X) (y - Matrix.mulVec X v.2) ∧
    Matrix.mulVec (Matrix.transpose X) (y - Matrix.mulVec X v.2) ≤ (lam_p * σ) • onesVec p}

def isMinimizer {α : Type} (f : α → ℝ) (S : Set α) (x : α) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, f x ≤ f y

def claim_1 : Prop :=
  ∀ (n p : ℕ), 0 < n → 0 < p →
    ∀ (X : Matrix (Fin n) (Fin p) ℝ), (∀ j : Fin p, l2Norm n (fun i => X i j) = 1) →
    ∀ (y : Fin n → ℝ) (lam_p σ : ℝ), 0 < lam_p → 0 ≤ σ →
      Convex ℝ (dsFeasible X y lam_p σ) ∧
      ConvexOn ℝ (Set.univ : Set (Fin p → ℝ)) (l1Norm p) ∧
      IsLinearMap ℝ (lpObjective p) ∧
      (∃ (m : ℕ) (F : ((Fin p → ℝ) × (Fin p → ℝ)) → (Fin m → ℝ)) (b : Fin m → ℝ),
        IsLinearMap ℝ F ∧ lpFeasible X y lam_p σ = {v | F v ≤ b}) ∧
      (∀ βt : Fin p → ℝ, βt ∈ dsFeasible X y lam_p σ ↔ ∃ u : Fin p → ℝ, (u, βt) ∈ lpFeasible X y lam_p σ) ∧
      sInf (l1Norm p '' dsFeasible X y lam_p σ) =
        sInf (lpObjective p '' lpFeasible X y lam_p σ) ∧
      (∀ β_hat : Fin p → ℝ,
        isMinimizer (l1Norm p) (dsFeasible X y lam_p σ) β_hat ↔
          ∃ u_hat : Fin p → ℝ, isMinimizer (lpObjective p) (lpFeasible X y lam_p σ) (u_hat, β_hat)) ∧
      (∀ u_hat β_hat : Fin p → ℝ,
        isMinimizer (lpObjective p) (lpFeasible X y lam_p σ) (u_hat, β_hat) ↔
          isMinimizer (l1Norm p) (dsFeasible X y lam_p σ) β_hat ∧ u_hat = fun i => |β_hat i|)

end Audit.A10232s14
