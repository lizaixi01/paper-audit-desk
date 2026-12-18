import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3408s5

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

noncomputable def shortMean (f : ℕ → ℂ) (X h : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (x : ℝ) : ℂ :=
  (1/(h:ℂ))*∑ n ∈ (Finset.Icc 1 ⌊2*X⌋₊).filter
    (fun n : ℕ => x ≤ (n:ℝ) ∧ (n:ℝ) ≤ x+h ∧ typical X P Q J n), f n

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∃ C : ℝ, ∀ eta : ℝ, 0 < eta → eta < 1/6 →
    ∃ Xmin : ℝ, ∀ (X Y h : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ),
      admissible eta X Y P Q J → Xmin < X → boundedMultiplicative f →
      3 ≤ h → 1 ≤ P 1 → Q 1 ≤ h →
      let M := minimumDistance f X
      (1/X)*(∫ x in X..(2*X), ‖shortMean f X h P Q J x‖^2) ≤
        C*(Real.exp (-M)*M + (Real.log h)^((1:ℝ)/3)/(P 1)^((1:ℝ)/6-eta) +
          1/(Real.log X)^((1:ℝ)/50))

end Audit.A3408s5
