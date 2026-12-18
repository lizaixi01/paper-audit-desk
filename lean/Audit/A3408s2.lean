import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3408s2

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

noncomputable def sieveWeight (P Q : ℕ → ℝ) (I : Finset ℕ) (n : ℕ) : ℂ :=
  if ∀ j ∈ I, ∀ p : ℕ, p.Prime → p ∣ n → ¬(P j < (p:ℝ) ∧ (p:ℝ) ≤ Q j) then 1 else 0
noncomputable def twistedSum (f : ℕ → ℂ) (X : ℝ) (P Q : ℕ → ℝ) (I : Finset ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, sieveWeight P Q I n * f n * (n:ℂ)^(-Complex.I*(t:ℂ))

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∃ C : ℝ,
    ∀ (eta X Y : ℝ) (P Q : ℕ → ℝ) (J : ℕ), admissible eta X Y P Q J →
    ∀ f : ℕ → ℂ, boundedMultiplicative f →
    ∀ T t0 t : ℝ, 1 ≤ T → T ≤ X/2 → 1 ≤ minimumDistance f X →
      minimumDistance f X < (1/8:ℝ)*Real.log (Real.log X) →
      |t0| ≤ X → distance f X t0 ^ 2 = minimumDistance f X →
      |t| ≤ T → |t-t0| ≤ (Real.log X)^((1:ℝ)/16) →
      ∀ I : Finset ℕ, I ⊆ Finset.Icc 1 J →
        ‖twistedSum f X P Q I t -
          ((X:ℂ)^(Complex.I*((t-t0:ℝ):ℂ))/(1+Complex.I*((t-t0:ℝ):ℂ))) *
          twistedSum f X P Q I t0‖ ≤ C*(X/(Real.log X)^((1:ℝ)/10))

end Audit.A3408s2
