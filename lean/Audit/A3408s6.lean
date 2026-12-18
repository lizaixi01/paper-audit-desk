import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3408s6

open MeasureTheory Set
open scoped BigOperators Classical

def boundedMultiplicative (f : ℕ → ℂ) : Prop :=
  f 1 = 1 ∧ (∀ a b : ℕ, a.Coprime b → f (a*b) = f a*f b) ∧ ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1

noncomputable def distance (f : ℕ → ℂ) (X t : ℝ) : ℝ :=
  Real.sqrt (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
    (1 - (f p * starRingEnd ℂ ((p:ℂ)^(Complex.I*(t:ℂ)))).re)/(p:ℝ))

noncomputable def minimumDistance (f : ℕ → ℂ) (X : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ t : ℝ, |t| ≤ X ∧ r = distance f X t ^ 2}

def successiveBounds (eta : ℝ) (P Q : ℕ → ℝ) : Prop :=
  (∀ j : ℕ, 2 ≤ j → Real.log (Real.log (Q j)) / (Real.log (P (j-1))-1) ≤
    eta/(4*(j:ℝ)^2)) ∧
  (∀ j : ℕ, 2 ≤ j → (eta/(j:ℝ)^2)*Real.log (P j) ≥ 8*Real.log (Q (j-1))+16*Real.log (j:ℝ))

def admissible (eta X Y : ℝ) (P Q : ℕ → ℝ) (J : ℕ) : Prop :=
  0 < eta ∧ eta < 1/6 ∧ 1 < X ∧ Real.sqrt X ≤ Y ∧ Y ≤ X ∧ Real.exp 1 < P 1 ∧
  (∀ j : ℕ, 1 ≤ j → P j < Q j ∧ Q j < P (j+1)) ∧
  Q 1 ≤ Real.exp (Real.sqrt (Real.log Y)) ∧
  successiveBounds eta P Q ∧
  1 ≤ J ∧ Q J ≤ Real.exp (Real.sqrt (Real.log Y)) ∧
  ∀ j : ℕ, J < j → Real.exp (Real.sqrt (Real.log Y)) < Q j

def typical (X : ℝ) (P Q : ℕ → ℝ) (J n : ℕ) : Prop :=
  X ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*X ∧
  ∀ j : ℕ, 1 ≤ j → j ≤ J → ∃ k : ℕ, k.Prime ∧ k ∣ n ∧ P j ≤ (k:ℝ) ∧ (k:ℝ) ≤ Q j

noncomputable def dirichletPolynomial (f : ℕ → ℂ) (X : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 ⌊2*X⌋₊).filter (typical X P Q J),
    f n/((n:ℂ)^((1:ℂ)+Complex.I*(t:ℂ)))

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∃ C : ℝ, ∀ (eta X Y T : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ),
    admissible eta X Y P Q J → boundedMultiplicative f → 1 ≤ T →
    let M := minimumDistance f X
    (∫ t in (-T)..T, ‖dirichletPolynomial f X P Q J t‖^2) ≤
      C*((T/(X/Q 1)+1)*((Real.log (Q 1))^((1:ℝ)/3)/(P 1)^((1:ℝ)/6-eta) +
        M/Real.exp M + 1/(Real.log X)^((1:ℝ)/50)))

end Audit.A3408s6
