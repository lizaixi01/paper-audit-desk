import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3764s8

open MeasureTheory

noncomputable def hatBehaviorPolicy (S A : Type) [Fintype A]
    (count : S → A → ℝ) (s : S) (a : A) : ℝ :=
  count s a / ∑ x : A, count s x

noncomputable def stateCount (S A : Type) [Fintype A]
    (count : S → A → ℝ) (s : S) : ℝ :=
  ∑ a : A, count s a

noncomputable def DCQL (S A : Type) [Fintype A]
    (pol hatb : S → A → ℝ) (s : S) : ℝ :=
  ∑ a : A, pol s a * (pol s a / hatb s a - 1)

noncomputable def transitionMatrix (S A : Type) [Fintype S] [DecidableEq S] [Fintype A]
    (T : S → A → S → ℝ) (pol : S → A → ℝ) : Matrix S S ℝ :=
  fun s s' => ∑ a : A, pol s a * T s a s'

noncomputable def policyRewardVector (S A : Type) [Fintype A]
    (r : S → A → ℝ) (pol : S → A → ℝ) : S → ℝ :=
  fun s => ∑ a : A, pol s a * r s a

noncomputable def discountedStateDistribution (S A : Type) [Fintype S] [DecidableEq S] [Fintype A]
    (γ : ℝ) (T : S → A → S → ℝ) (pol : S → A → ℝ) (ρ : S → ℝ) : S → ℝ :=
  fun s => (1 - γ) *
    Matrix.mulVec (((1 : Matrix S S ℝ) - γ • transitionMatrix S A T pol)⁻¹.transpose) ρ s

noncomputable def discountedReturn (S A : Type) [Fintype S] [DecidableEq S] [Fintype A]
    (γ : ℝ) (T : S → A → S → ℝ) (r : S → A → ℝ) (pol : S → A → ℝ) (ρ : S → ℝ) : ℝ :=
  ∑ s : S, ρ s *
    Matrix.mulVec (((1 : Matrix S S ℝ) - γ • transitionMatrix S A T pol)⁻¹)
      (policyRewardVector S A r pol) s

noncomputable def empiricalReturn (S A Ω : Type) [Fintype S] [DecidableEq S] [Fintype A]
    (γ : ℝ) (That : Ω → S → A → S → ℝ) (rhat : Ω → S → A → ℝ)
    (pol : S → A → ℝ) (ρ : S → ℝ) (ω : Ω) : ℝ :=
  discountedReturn S A γ (That ω) (rhat ω) pol ρ

noncomputable def empiricalStateDistribution (S A Ω : Type) [Fintype S] [DecidableEq S] [Fintype A]
    (γ : ℝ) (That : Ω → S → A → S → ℝ) (pol : S → A → ℝ) (ρ : S → ℝ) (ω : Ω) : S → ℝ :=
  discountedStateDistribution S A γ (That ω) pol ρ

def claim_1 : Prop :=
  ∀ (S A Ω : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [Nonempty A] [MeasurableSpace Ω],
  ∀ (P : Measure Ω) (hP : P Set.univ = 1)
    (γ Rmax δ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hRmax : 0 ≤ Rmax)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (T : S → A → S → ℝ) (hT0 : ∀ s a s', 0 ≤ T s a s')
    (hT1 : ∀ s a, ∑ s' : S, T s a s' = 1)
    (r : S → A → ℝ) (hr : ∀ s a, |r s a| ≤ Rmax)
    (ρ : S → ℝ) (hρ0 : ∀ s, 0 ≤ ρ s) (hρ1 : ∑ s : S, ρ s = 1)
    (Cr CT : ℝ → ℝ)
    (count : Ω → S → A → ℝ) (tcount : Ω → S → A → S → ℝ)
    (rhat : Ω → S → A → ℝ) (That : Ω → S → A → S → ℝ)
    (hcount0 : ∀ ω s a, 0 ≤ count ω s a)
    (htcount0 : ∀ ω s a s', 0 ≤ tcount ω s a s')
    (hcountsum : ∀ ω s a, count ω s a = ∑ s' : S, tcount ω s a s')
    (hThat : ∀ ω s a s', count ω s a ≠ 0 → That ω s a s' = tcount ω s a s' / count ω s a)
    (hThat0 : ∀ ω s a s', 0 ≤ That ω s a s')
    (hThat1 : ∀ ω s a, stateCount S A (count ω) s ≠ 0 → ∑ s' : S, That ω s a s' = 1)
    (hsupp : ∀ ω s a, hatBehaviorPolicy S A (count ω) s a = 0 → count ω s a = 0)
    (hpos : ∀ ω s a, stateCount S A (count ω) s ≠ 0 →
      0 < hatBehaviorPolicy S A (count ω) s a)
    (hconc : ENNReal.ofReal (1 - δ) ≤ P {ω : Ω | ∀ s a, count ω s a ≠ 0 →
      |rhat ω s a - r s a| ≤ Cr δ / Real.sqrt (count ω s a) ∧
      (∑ s' : S, |That ω s a s' - T s a s'|) ≤ CT δ / Real.sqrt (count ω s a)}),
  ∀ (pol : S → A → ℝ) (hpol0 : ∀ s a, 0 ≤ pol s a)
    (hpol1 : ∀ s, ∑ a : A, pol s a = 1),
  ENNReal.ofReal (1 - δ) ≤ P {ω : Ω |
    |empiricalReturn S A Ω γ That rhat pol ρ ω - discountedReturn S A γ T r pol ρ| ≤
      (Cr δ / (1 - γ) + γ * Rmax * CT δ / (1 - γ) ^ 2) *
        (∑ s : S, empiricalStateDistribution S A Ω γ That pol ρ ω s *
          (Real.sqrt (Fintype.card A) / stateCount S A (count ω) s *
            Real.sqrt (DCQL S A pol (hatBehaviorPolicy S A (count ω)) s + 1)))}

end Audit.A3764s8
