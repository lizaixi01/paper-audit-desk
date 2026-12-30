import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10338s3

def slice (n k : ℕ) : Set (Fin n → ℝ) :=
  { x | (∀ i : Fin n, x i = 0 ∨ x i = 1) ∧ ∑ i : Fin n, x i = (k : ℝ) }

def definesOn (n k : ℕ) (P : MvPolynomial (Fin n) ℝ) (f : slice n k → ℝ) : Prop :=
  ∀ x : slice n k, MvPolynomial.eval x.1 P = f x

def hasDegree (n k : ℕ) (f : slice n k → ℝ) (d : ℕ) : Prop :=
  (∃ P : MvPolynomial (Fin n) ℝ, definesOn n k P f ∧ MvPolynomial.totalDegree P = d) ∧
    (∀ Q : MvPolynomial (Fin n) ℝ, definesOn n k Q f → d ≤ MvPolynomial.totalDegree Q)

noncomputable def evalMon (n : ℕ) (a b : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, x i ^ a i * (1 - x i) ^ b i

def claim_1 : Prop :=
  ∀ (n k d : ℕ) (f : slice n k → ℝ),
    hasDegree n k f d →
      ((∀ x : slice n k, 0 ≤ f x) →
        ∃ (r : ℕ) (c : Fin r → ℝ) (a b : Fin r → Fin n → ℕ),
          (∀ j : Fin r, 0 ≤ c j) ∧
          (∀ j : Fin r, ∑ i : Fin n, (a j i + b j i) = d) ∧
          (∀ x : slice n k, f x = ∑ j : Fin r, c j * evalMon n (a j) (b j) x.1)) ∧
      ((∀ x : slice n k, f x = 0 ∨ f x = 1) →
        ∃ (r : ℕ) (a b : Fin r → Fin n → ℕ),
          (∀ j : Fin r, ∑ i : Fin n, (a j i + b j i) = d) ∧
          (∀ x : slice n k, f x = ∑ j : Fin r, evalMon n (a j) (b j) x.1) ∧
          (∀ j1 j2 : Fin r, j1 ≠ j2 → ∀ x : slice n k,
            ¬ (evalMon n (a j1) (b j1) x.1 = 1 ∧ evalMon n (a j2) (b j2) x.1 = 1)))

end Audit.A10338s3
