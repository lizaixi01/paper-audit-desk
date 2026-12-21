import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9032

open scoped Classical BigOperators

noncomputable def sumset {F : Type} [Add F] (A B : Finset F) : Finset F :=
  (A.product B).image (fun p : F × F => p.1 + p.2)

noncomputable def diffset {F : Type} [Sub F] (A B : Finset F) : Finset F :=
  (A.product B).image (fun p : F × F => p.1 - p.2)

noncomputable def prodset {F : Type} [Mul F] (A B : Finset F) : Finset F :=
  (A.product B).image (fun p : F × F => p.1 * p.2)

noncomputable def sumDiff {F : Type} [Add F] [Sub F] (A B : Finset F) : Finset F :=
  sumset A B ∪ diffset A B

noncomputable def sumDiff3 {F : Type} [Add F] [Sub F] (A B C : Finset F) : Finset F :=
  (sumset (sumset A B) C ∪ diffset (sumset A B) C) ∪
    (sumset (diffset A B) C ∪ diffset (diffset A B) C)

noncomputable def smulSet {F : Type} [Mul F] (a : F) (A : Finset F) : Finset F :=
  A.image (fun x : F => a * x)

def claim_1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (p : ℕ) [Fact (Nat.Prime p)]
      [CharP F p], p ≠ 2 → ∀ (A : Finset F) (a : F), a ≠ 0 →
      c * min (Real.rpow (A.card : ℝ) (3 / 2)) (p : ℝ) ≤
        ((sumDiff (smulSet a A) (prodset A A)).card : ℝ)) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (p : ℕ) [Fact (Nat.Prime p)]
      [CharP F p], p ≠ 2 → ∀ (A : Finset F),
      c * min (Real.rpow (A.card : ℝ) (7 / 4)) (p : ℝ) ≤
        ((sumDiff3 A (prodset A A) (prodset A A)).card : ℝ)) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (p : ℕ) [Fact (Nat.Prime p)]
      [CharP F p], p ≠ 2 → ∀ (A : Finset F) (K : ℝ), 1 ≤ K →
      ((prodset A A).card : ℝ) = K * (A.card : ℝ) →
      c * min (Real.rpow K (1 / 2) * Real.rpow (A.card : ℝ) (3 / 2)) (p : ℝ) ≤
        ((sumDiff (prodset A A) (prodset A A)).card : ℝ)) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (p : ℕ) [Fact (Nat.Prime p)]
      [CharP F p], p ≠ 2 → ∀ (A : Finset F) (K : ℝ), 1 ≤ K →
      ((prodset A A).card : ℝ) = K * (A.card : ℝ) →
      c * min (Real.rpow K (1 / 4) * Real.rpow (A.card : ℝ) (7 / 4)) (p : ℝ) ≤
        ((sumDiff (sumset (prodset A A) (prodset A A)) (prodset A A)).card : ℝ))

end Audit.A9032
