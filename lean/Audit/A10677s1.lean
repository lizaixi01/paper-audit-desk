import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10677s1

open MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators

abbrev Table (k : ℕ) (Ω : Type) := (Fin k × ℕ) → Ω → ℝ
abbrev Plays (k : ℕ) (Ω : Type) := ℕ → Ω → Fin k
variable {k : ℕ} {Ω : Type}

noncomputable def countPrev (A : Plays k Ω) (a : Fin k) (t : ℕ) (w : Ω) : ℕ :=
  ((Finset.range t).filter (fun s => A s w = a)).card

noncomputable def rewardAt (X : Table k Ω) (A : Plays k Ω) (t : ℕ) (w : Ω) : ℝ :=
  X (A t w, countPrev A (A t w) t w) w

noncomputable def meanPrev (X : Table k Ω) (A : Plays k Ω) (a : Fin k) (t : ℕ) (w : Ω) : ℝ :=
  (∑ r ∈ Finset.range (countPrev A a t w), X (a,r) w) / (countPrev A a t w : ℝ)

noncomputable def kl (x y : ℝ) : ℝ :=
  x * Real.log (x / y) + (1-x) * Real.log ((1-x)/(1-y))

def indexSet (m : ℕ) (x : ℝ) (t : ℕ) : Set ℝ :=
  {q | 0 ≤ q ∧ q ≤ 1 ∧ (q = 0 → x = 0) ∧ (q = 1 → x = 1) ∧
    (m : ℝ) * kl x q ≤ Real.log ((t:ℝ)+1) + 3 * Real.log (Real.log ((t:ℝ)+1))}

def policy [MeasurableSpace Ω] (P : Measure Ω) (X : Table k Ω) (A : Plays k Ω) : Prop :=
  (∀ t, Measurable (A t)) ∧
  (∃ (S : Type) (_ : MeasurableSpace S) (seed : Ω → S),
    Measurable seed ∧ IndepFun seed (fun w r => X r w) P ∧
    ∀ t, ∃ rule : S → (Fin t → Fin k × ℝ) → Fin k,
      Measurable (Function.uncurry rule) ∧
      ∀ᵐ w ∂P, A t w = rule (seed w) (fun s => (A s.val w,rewardAt X A s.val w))) ∧
  (∀ t, t < k → ∀ᵐ w ∂P, (A t w).val = t) ∧
  (∀ t, k ≤ t → 1 < k → ∀ᵐ w ∂P, ∃ U : Fin k → ℝ,
    (∀ a, IsGreatest (indexSet (countPrev A a t w) (meanPrev X A a t w) t) (U a)) ∧
    ∀ a, U a ≤ U (A t w))

noncomputable def expectedLoss [MeasurableSpace Ω] (P : Measure Ω)
    (X : Table k Ω) (A : Plays k Ω) (a : Fin k) (n : ℕ) : ℝ :=
  ∫ w, (∑ t ∈ Finset.range n, (X (a,t) w - rewardAt X A t w)) ∂P

noncomputable def rate (μ : Fin k → ℝ) (a : Fin k) : ℝ :=
  ∑ b, if μ b < μ a then
    (if μ a = 1 then 0 else (μ a - μ b) / kl (μ b) (μ a)) else 0

def claim_1 : Prop :=
  ∀ (k : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Table k Ω) (μ : Fin k → ℝ) (A : Plays k Ω) (a : Fin k),
    (∀ r, Measurable (X r)) → iIndepFun X P →
    (∀ r, ∀ᵐ w ∂P, 0 ≤ X r w ∧ X r w ≤ 1) →
    (∀ r, (∫ w, X r w ∂P) = μ r.1) →
    (∀ b, μ b ≤ μ a) → policy P X A →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      expectedLoss P X A a n / Real.log (n : ℝ) ≤ rate μ a + ε

end Audit.A10677s1
