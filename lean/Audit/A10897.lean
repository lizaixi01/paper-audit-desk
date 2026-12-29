import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10897

open MeasureTheory

noncomputable def otPhase (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (2 * Real.pi * x : ℝ))

noncomputable def otPair (rx s : ℝ → ℂ) (t f u : ℝ) : ℂ :=
  star (rx (u - t)) * s u * otPhase (-f * (u - t))

noncomputable def otAmb (rx s : ℝ → ℂ) (t f : ℝ) : ℂ :=
  ∫ u : ℝ, otPair rx s t f u

noncomputable def otSend {N M : ℕ} (T : ℝ) (tx : ℝ → ℂ)
    (X : Fin N → Fin M → ℂ) (u : ℝ) : ℂ :=
  ∑ a, ∑ b, X a b * tx (u - a.val * T) * otPhase (b.val / T * (u - a.val * T))

noncomputable def otChannel {P : ℕ} (h : Fin P → ℂ) (τ ν : Fin P → ℝ)
    (s : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∑ i, h i * s (u - τ i) * otPhase (ν i * (u - τ i))

noncomputable def otH {P : ℕ} (T : ℝ) (A : ℝ → ℝ → ℂ)
    (h : Fin P → ℂ) (τ ν : Fin P → ℝ) (n m a b : ℝ) : ℂ :=
  ∑ i, h i * A ((n - a) * T - τ i) ((m - b) / T - ν i) *
    otPhase ((ν i + b / T) * ((n - a) * T - τ i)) * otPhase (ν i * a * T)

noncomputable def otOut {N M P : ℕ} (T : ℝ) (A : ℝ → ℝ → ℂ)
    (h : Fin P → ℂ) (τ ν : Fin P → ℝ) (X : Fin N → Fin M → ℂ)
    (n : Fin N) (m : Fin M) : ℂ :=
  ∑ a : Fin N, ∑ b : Fin M, otH T A h τ ν n.val m.val a.val b.val * X a b

-- [REPAIR] IMPLICIT_GUARD: positive time spacing and existence of precisely the sampled integrals exclude undefined measurements.
-- [REPAIR] SAFE_GENERALIZATION: arbitrary complex TF samples and real path offsets include all ISFFT alphabets, tap grids and support constraints. Dirac integration is evaluated as the stated P-path sum.
def claim_1 : Prop :=
  ∀ (N M P : ℕ) (T : ℝ) (tx rx : ℝ → ℂ) (h : Fin P → ℂ) (τ ν : Fin P → ℝ)
    (X : Fin N → Fin M → ℂ), 0 < N → 0 < M → 0 < T →
    let r := otChannel h τ ν (otSend T tx X)
    ∀ (n : Fin N) (m : Fin M),
      Integrable (otPair rx r (n.val * T) (m.val / T)) →
      (∀ (a : Fin N) (b : Fin M) (i : Fin P),
        Integrable (otPair rx tx (((n.val : ℝ) - a.val) * T - τ i)
          (((m.val : ℝ) - b.val) / T - ν i))) →
      otAmb rx r (n.val * T) (m.val / T) = otOut T (otAmb rx tx) h τ ν X n m

def otIdeal {P : ℕ} (T : ℝ) (A : ℝ → ℝ → ℂ) (τ ν : Fin P → ℝ) (D F : ℝ) : Prop :=
  0 ≤ D ∧ D < T ∧ 0 ≤ F ∧ F < 1 / T ∧
  (∀ i, |τ i| ≤ D ∧ |ν i| ≤ F) ∧
  ∀ (a b : ℤ) (t f : ℝ), |t - a * T| < D → |f - b / T| < F →
    A t f = if a = 0 ∧ b = 0 then 1 else 0

noncomputable def otDiagonal {P : ℕ} (T : ℝ) (h : Fin P → ℂ) (τ ν : Fin P → ℝ)
    (n m : ℝ) : ℂ :=
  ∑ i, h i * otPhase (ν i * n * T) * otPhase (-(ν i + m / T) * τ i)

-- [REPAIR] IMPLICIT_GUARD: T is the positive duration and D,F are nonnegative support radii in the physical model.
-- [REPAIR] SAFE_GENERALIZATION: use Theorem 1 with any ideal ambiguity function, without demanding physical realization. Allow arbitrary input samples and real offsets within support bounds, including their endpoints, without tap quantization. Keep the ideal rectangles open.
def claim_2 : Prop :=
  ∀ (N M P : ℕ) (T D F : ℝ) (A : ℝ → ℝ → ℂ) (h : Fin P → ℂ) (τ ν : Fin P → ℝ)
    (X : Fin N → Fin M → ℂ), 0 < N → 0 < M → 0 < T → otIdeal T A τ ν D F →
    ∀ (n : Fin N) (m : Fin M),
      otH T A h τ ν n.val m.val n.val m.val = otDiagonal T h τ ν n.val m.val ∧
      otOut T A h τ ν X n m = otDiagonal T h τ ν n.val m.val * X n m

noncomputable def otTransform {N M : ℕ} (sgn : ℝ) (x : Fin N → Fin M → ℂ)
    (n : Fin N) (m : Fin M) : ℂ :=
  (Real.sqrt ((N : ℝ) * M) : ℂ)⁻¹ *
    ∑ k : Fin N, ∑ l : Fin M, x k l *
      otPhase (sgn * ((n.val : ℝ) * k.val / N - (m.val : ℝ) * l.val / M))

noncomputable def otWindow (N M : ℕ) (T v t : ℝ) : ℂ :=
  ∑ n : Fin N, ∑ m : Fin M, otPhase (-(v * n.val * T - t * m.val / T))

-- [REPAIR] TYPO_FIX: use the primed path variables in the phase, as in the sparse substitution and Appendix B, instead of the unprimed arguments printed in the proposition.
noncomputable def otKernel {P : ℕ} (N M : ℕ) (T : ℝ) (h : Fin P → ℂ)
    (τ ν : Fin P → ℝ) (v t : ℝ) : ℂ :=
  ∑ i, h i * otWindow N M T (v - ν i) (t - τ i) * otPhase (-(ν i * τ i))

-- [REPAIR] IMPLICIT_GUARD: T is positive and D,F are nonnegative support radii.
-- [REPAIR] SAFE_GENERALIZATION: apply Theorem 1 to any ideal ambiguity function, without requiring realizability. Include all complex symbols and all real path offsets within bounds, including endpoints, while keeping the ideal rectangles open.
-- [REPAIR] TYPO_FIX: use the path phase in otKernel exactly as in the appendix and the subsequent expansion of the sparse channel.
def claim_3 : Prop :=
  ∀ (N M P : ℕ) (T D F : ℝ) (A : ℝ → ℝ → ℂ) (h : Fin P → ℂ) (τ ν : Fin P → ℝ)
    (x : Fin N → Fin M → ℂ), 0 < N → 0 < M → 0 < T → otIdeal T A τ ν D F →
    let Y := otOut T A h τ ν (otTransform 1 x)
    ∀ (k : Fin N) (l : Fin M),
      otTransform (-1) Y k l =
        ((N : ℂ) * M)⁻¹ * ∑ a : Fin N, ∑ b : Fin M, x a b *
          otKernel N M T h τ ν (((k.val : ℝ) - a.val) / (N * T))
            (((l.val : ℝ) - b.val) / (M / T))

end Audit.A10897
