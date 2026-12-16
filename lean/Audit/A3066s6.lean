import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3066s6

def Feature (k : ℕ) : Type := Fin k → ℝ

def Label : Type := Fin 2

def Observation (k : ℕ) : Type := Feature k × Label

def Classifier (k : ℕ) : Type :=
  {f : Feature k → ℝ // ∀ x, 0 ≤ f x ∧ f x ≤ 1}

structure Group (k : ℕ) where
  support : Set (Observation k)
  negativeProbability : ℝ
  positiveProbability : ℝ
  negativeExpectation : (Feature k → ℝ) → ℝ
  positiveExpectation : (Feature k → ℝ) → ℝ
  negativeProbability_nonnegative : 0 ≤ negativeProbability
  positiveProbability_nonnegative : 0 ≤ positiveProbability
  probabilities_sum : negativeProbability + positiveProbability = 1
  negativeExpectation_linear : ∀ (r s : ℝ) (f q : Feature k → ℝ),
    negativeExpectation (fun x => r * f x + s * q x) =
      r * negativeExpectation f + s * negativeExpectation q
  positiveExpectation_linear : ∀ (r s : ℝ) (f q : Feature k → ℝ),
    positiveExpectation (fun x => r * f x + s * q x) =
      r * positiveExpectation f + s * positiveExpectation q
  negativeExpectation_constant : ∀ c : ℝ,
    negativeExpectation (fun _ => c) = c
  positiveExpectation_constant : ∀ c : ℝ,
    positiveExpectation (fun _ => c) = c

def baseRate {k : ℕ} (g : Group k) : ℝ := g.positiveProbability

def falsePositiveRate {k : ℕ} (g : Group k) (h : Classifier k) : ℝ :=
  g.negativeExpectation (fun x => h.1 x)

def falseNegativeRate {k : ℕ} (g : Group k) (h : Classifier k) : ℝ :=
  g.positiveExpectation (fun x => 1 - h.1 x)

structure CostFunction where
  a : ℝ
  b : ℝ
  a_nonnegative : 0 ≤ a
  b_nonnegative : 0 ≤ b
  nonzero : a ≠ 0 ∨ b ≠ 0

def cost {k : ℕ} (c : CostFunction) (g : Group k) (h : Classifier k) : ℝ :=
  c.a * falsePositiveRate g h + c.b * falseNegativeRate g h

def trivialClassifier {k : ℕ} (g : Group k) : Classifier k :=
  ⟨fun _ => baseRate g, by
    intro x
    show 0 ≤ baseRate g ∧ baseRate g ≤ 1
    constructor
    · exact g.positiveProbability_nonnegative
    · have hsum := g.probabilities_sum
      have hnonneg := g.negativeProbability_nonnegative
      unfold baseRate
      linarith⟩

def interpolatedClassifier {k : ℕ} (alpha : ℝ) (h₂ hTrivial : Classifier k)
    (alpha_nonnegative : 0 ≤ alpha) (alpha_le_one : alpha ≤ 1) : Classifier k :=
  ⟨fun x => (1 - alpha) * h₂.1 x + alpha * hTrivial.1 x, by
    intro x
    show 0 ≤ (1 - alpha) * h₂.1 x + alpha * hTrivial.1 x ∧
      (1 - alpha) * h₂.1 x + alpha * hTrivial.1 x ≤ 1
    have h₂_bounds := h₂.2 x
    have hTrivial_bounds := hTrivial.2 x
    constructor
    · nlinarith
    · nlinarith⟩

def claim_1 : Prop :=
  ∀ (k : ℕ) (g : Group k) (c : CostFunction) (h₂ : Classifier k)
    (alpha : ℝ) (alpha_nonnegative : 0 ≤ alpha) (alpha_le_one : alpha ≤ 1),
    cost c g (interpolatedClassifier alpha h₂ (trivialClassifier g)
        alpha_nonnegative alpha_le_one) =
      (1 - alpha) * cost c g h₂ + alpha * cost c g (trivialClassifier g)

end Audit.A3066s6
