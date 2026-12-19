import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7449

open scoped BigOperators

noncomputable def binEntropy (x : ℝ) : ℝ :=
  - x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x)

noncomputable def gammaConst : ℝ :=
  sSup {r : ℝ | ∃ eps : ℝ, 0 < eps ∧ eps < 1 / 4 ∧
    r = (1 / 2) * (binEntropy (1 / 2 - eps) + binEntropy (2 * eps))}

def ProgFree {n : ℕ} (A : Finset (Fin n → ZMod 4)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c → a + b ≠ 2 * c

def claim_1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ A : Finset (Fin n → ZMod 4),
    ProgFree A → (A.card : ℝ) ≤ 4 * gammaConst ^ n

def claim_2 : Prop :=
  ∀ (n d : ℕ), 1 ≤ n →
    ∀ (F : Type) [Field F] (P : MvPolynomial (Fin n) F) (A : Finset (Fin n → F)),
      (∀ i : Fin n, MvPolynomial.degreeOf i P ≤ 1) →
      MvPolynomial.totalDegree P ≤ d →
      A.card > 2 * ∑ i ∈ Finset.range (d / 2 + 1), Nat.choose n i →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → MvPolynomial.eval (a - b) P = 0) →
      MvPolynomial.eval 0 P = 0

noncomputable def FnSub (n : ℕ) : Finset (Fin n → ZMod 4) :=
  Finset.univ.filter (fun x => 2 * x = 0)

noncomputable def cosetFn (n : ℕ) (x : Fin n → ZMod 4) : Finset (Fin n → ZMod 4) :=
  (FnSub n).image (fun y => x + y)

def claim_3 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (A : Finset (Fin n → ZMod 4)), ProgFree A →
    ∀ eps : ℝ, 0 < eps → eps < 1 / 4 →
      ((Finset.univ.image (fun x : Fin n → ZMod 4 => cosetFn n x)).filter
        (fun C => (2 : ℝ) ^ ((n : ℝ) * binEntropy (1 / 2 - eps) + 1) ≤ ((A ∩ C).card : ℝ))).card
        < (2 : ℝ) ^ ((n : ℝ) * binEntropy (2 * eps))
def ProgFreeG {G : Type} [AddCommGroup G] (A : Finset G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c → a + b ≠ 2 • c

noncomputable def r3 (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] : ℕ := by
  classical
  exact Finset.univ.sup (fun A : Finset G => if ProgFreeG A then A.card else 0)

noncomputable def rk4 (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] : ℕ :=
  Nat.log 2 (Fintype.card {x : G // 4 • x = 0}) -
    Nat.log 2 (Fintype.card {x : G // 2 • x = 0})

def claim_4 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
    (r3 G : ℝ) ≤ (4 : ℝ) ^ (-(1 - gammaConst) * (rk4 G : ℝ)) * (Fintype.card G : ℝ)

end Audit.A7449
