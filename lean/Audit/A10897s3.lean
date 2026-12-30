import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10897s3

variable {N M P : ℕ}

noncomputable def ph (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

noncomputable def freq (n : Fin N) (m : Fin M) (k : Fin N) (l : Fin M) : ℝ :=
  (n.val:ℝ)*k.val / N - (m.val:ℝ)*l.val / M

noncomputable def normFactor (N M : ℕ) : ℂ :=
  1 / (Real.sqrt ((N:ℝ)*M) : ℂ)

noncomputable def tx2 (x : Fin N → Fin M → ℂ) (n : Fin N) (m : Fin M) : ℂ :=
  normFactor N M * ∑ k, ∑ l, x k l * ph (freq n m k l)

noncomputable def ideal13 (T df : ℝ) (h : Fin P → ℂ) (τ ν : Fin P → ℝ)
    (n : Fin N) (m : Fin M) : ℂ :=
  ∑ j, h j * ph (ν j * n.val * T) * ph (-(ν j + m.val * df) * τ j)

noncomputable def y11 (T df : ℝ) (h : Fin P → ℂ) (τ ν : Fin P → ℝ)
    (x : Fin N → Fin M → ℂ) (k : Fin N) (l : Fin M) : ℂ :=
  normFactor N M * ∑ n, ∑ m, ideal13 T df h τ ν n m * tx2 x n m * ph (-freq n m k l)

noncomputable def win17 (N M : ℕ) (T df u v : ℝ) : ℂ :=
  ∑ n : Fin N, ∑ m : Fin M, ph (-(u * n.val * T - v * m.val * df))

-- In (16) the printed exponent uses the evaluation arguments, not the integration variables.
noncomputable def hw16 (N M : ℕ) (T df : ℝ) (h : Fin P → ℂ)
    (τ ν : Fin P → ℝ) (u v : ℝ) : ℂ :=
  ∑ j, h j * win17 N M T df (u - ν j) (v - τ j) * ph (-(u*v))

noncomputable def sample15 {D : ℕ} (d : ℝ) (i j : Fin D) : ℝ :=
  ((i.val:ℝ) - j.val) / (D * d)

noncomputable def out14 (T df : ℝ) (x : Fin N → Fin M → ℂ) (H : ℝ → ℝ → ℂ)
    (k : Fin N) (l : Fin M) : ℂ :=
  1 / ((N:ℂ) * M) * ∑ a, ∑ b, x a b * H (sample15 T k a) (sample15 df l b)

def taps6 (N M : ℕ) (T df : ℝ) (τ ν : Fin P → ℝ) : Prop :=
  ∀ j, |τ j| < 1/df ∧ |ν j| < 1/T ∧
    ∃ r s : ℤ, ∃ κ : ℝ, -(1/2) < κ ∧ κ ≤ 1/2 ∧
      τ j = (r:ℝ)/(M*df) ∧ ν j = ((s:ℝ)+κ)/(N*T)

def claim_1 : Prop :=
  ∀ (N M P : ℕ) (T df : ℝ), 0 < N → 0 < M → 0 < T → df = 1/T →
    ∀ (h : Fin P → ℂ) (τ ν : Fin P → ℝ), taps6 N M T df τ ν →
    ∀ (x : Fin N → Fin M → ℂ) (k : Fin N) (l : Fin M),
      y11 T df h τ ν x k l = out14 T df x (hw16 N M T df h τ ν) k l

end Audit.A10897s3
