import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3829s6

noncomputable def stateDist {S A : Type} [Fintype S] [Fintype A]
    (π : S → A → ℝ) (T : S → A → S → ℝ) (d0 : S → ℝ) : ℕ → S → ℝ
  | 0, s => d0 s
  | t + 1, s' => ∑ s, ∑ a, stateDist π T d0 t s * π s a * T s a s'

noncomputable def dDisc {S A : Type} [Fintype S] [Fintype A]
    (π : S → A → ℝ) (T : S → A → S → ℝ) (γ : ℝ) (d0 : S → ℝ) (s : S) : ℝ :=
  (1 - γ) * ∑' t : ℕ, γ ^ t * stateDist π T d0 t s

noncomputable def ret {S A : Type} [Fintype S] [Fintype A]
    (π : S → A → ℝ) (r : S → A → ℝ) (T : S → A → S → ℝ) (γ : ℝ) (d0 : S → ℝ) : ℝ :=
  ∑' t : ℕ, γ ^ t * ∑ s, stateDist π T d0 t s * ∑ a, π s a * r s a

noncomputable def dcql {A : Type} [Fintype A] (π b : A → ℝ) : ℝ :=
  ∑ a, π a * (π a / b a - 1)

def claim_1 : Prop :=
  ∀ (S A Ω : Type) [Fintype S] [Fintype A] [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (r : S → A → ℝ) (rhat : Ω → S → A → ℝ)
    (T : S → A → S → ℝ) (That : Ω → S → A → S → ℝ) (d0 : S → ℝ)
    (γ Rmax Cr CT δ α : ℝ) (βhat : S → A → ℝ) (πstar : Ω → S → A → ℝ)
    (n : S → A → ℕ),
    0 < γ → γ < 1 →
    0 < δ → δ < 1 →
    (∀ s a, |r s a| ≤ Rmax) →
    (∀ ω, ∀ π : S → A → ℝ,
        ret π (rhat ω) (That ω) γ d0
            - α / (1 - γ) * ∑ s, dDisc π (That ω) γ d0 s * dcql (π s) (βhat s)
        ≤ ret (πstar ω) (rhat ω) (That ω) γ d0
            - α / (1 - γ)
                * ∑ s, dDisc (πstar ω) (That ω) γ d0 s * dcql (πstar ω s) (βhat s)) →
    MeasurableSet {ω : Ω | ∀ s a, (|rhat ω s a - r s a| ≤ Cr / Real.sqrt (n s a : ℝ)
          ∧ ∑ s', |That ω s a s' - T s a s'| ≤ CT / Real.sqrt (n s a : ℝ))} →
    μ {ω : Ω | ∀ s a, (|rhat ω s a - r s a| ≤ Cr / Real.sqrt (n s a : ℝ)
          ∧ ∑ s', |That ω s a s' - T s a s'| ≤ CT / Real.sqrt (n s a : ℝ))}
        ≥ ENNReal.ofReal (1 - δ) →
    ∀ ω : Ω, (∀ s a, (|rhat ω s a - r s a| ≤ Cr / Real.sqrt (n s a : ℝ)
          ∧ ∑ s', |That ω s a s' - T s a s'| ≤ CT / Real.sqrt (n s a : ℝ))) →
      ret (πstar ω) r T γ d0
        ≥ ret βhat r T γ d0
          - (2 * (Cr / (1 - γ) + γ * Rmax * CT / (1 - γ) ^ 2)
              * ∑ s, dDisc (πstar ω) (That ω) γ d0 s
                  * (Real.sqrt (Fintype.card A : ℝ)
                      / Real.sqrt (∑ a, (n s a : ℝ))
                      * Real.sqrt (dcql (πstar ω s) (βhat s) + 1))
            - (ret (πstar ω) (rhat ω) (That ω) γ d0 - ret βhat (rhat ω) (That ω) γ d0))
      ∧ ret (πstar ω) (rhat ω) (That ω) γ d0 - ret βhat (rhat ω) (That ω) γ d0
          ≥ α / (1 - γ) * ∑ s, dDisc (πstar ω) (That ω) γ d0 s * dcql (πstar ω s) (βhat s)

end Audit.A3829s6
