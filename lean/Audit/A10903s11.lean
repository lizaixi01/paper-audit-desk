import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10903s11

open scoped BigOperators

abbrev FrameData (n r : ℕ) := Fin n → Fin r → ℝ

def scaledFrame {n r : ℕ} (X : FrameData n r) (s : ℝ) : Prop :=
  ∀ i j : Fin r, (∑ k, X k i * X k j) = if i = j then s else 0

def rowCap {n r : ℕ} (X : FrameData n r) (μ : ℝ) : Prop :=
  ∀ i, (∑ j, X i j ^ 2) ≤ μ * r

-- Singular values of XᵀU/n are cosines of the principal angles.
def arcBound {n r : ℕ} (X U : FrameData n r) (b : ℝ) : Prop :=
  ∃ (P Q : FrameData r r) (θ : Fin r → ℝ),
    scaledFrame P 1 ∧ scaledFrame Q 1 ∧
    (∀ k, 0 ≤ θ k ∧ θ k ≤ Real.pi / 2) ∧
    (∀ i j, (∑ k, X k i * U k j) / n =
      ∑ k, P i k * Real.cos (θ k) * Q j k) ∧
    Real.sqrt (∑ k, θ k ^ 2) ≤ b

-- A fixed finite real RAM program. State consists of the instruction pointer,
-- address registers, real registers, and doubly indexed real memory.
abbrev ResizeState := ℕ × (ℕ → ℕ) × (ℕ → ℝ) × (ℕ → ℕ → ℝ)
abbrev ResizeCode := List (ℕ × ℕ × ℕ × ℕ)

def resizeInput {n r : ℕ} (X : FrameData n r) (μ : ℝ) : ResizeState :=
  (0, (fun i => if i = 0 then n else if i = 1 then r else 0),
    (fun i => if i = 0 then μ else 0), fun i j =>
      if hi : i < n then (if hj : j < r then X ⟨i, hi⟩ ⟨j, hj⟩ else 0) else 0)

noncomputable def resizeStep (prog : ResizeCode) (s : ResizeState) : ResizeState :=
  let (pc, a, x, mem) := s
  let (op, i, j, k) := prog[pc]?.getD (0, 0, 0, 0)
  let put := fun (v : ℝ) => (pc + 1, a, Function.update x i v, mem)
  match op with
  | 0 => (pc + 1, Function.update a i (a j + 1), x, mem)
  | 1 => (pc + 1, Function.update a i (a j - 1), x, mem)
  | 2 => (if a i = 0 then j else k, a, x, mem)
  | 3 => (if x i ≤ 0 then j else k, a, x, mem)
  | 4 => put (mem (a j) (a k))
  | 5 => (pc + 1, a, x, Function.update mem (a j) (Function.update (mem (a j)) (a k) (x i)))
  | 6 => put (x j + x k)
  | 7 => put (x j - x k)
  | 8 => put (x j * x k)
  | 9 => put (x j / x k)
  | 10 => put (Real.sqrt (x j))
  | _ => put 1

def claim_1 : Prop :=
  ∃ (prog : ResizeCode) (C : ℕ), 0 < C ∧
    ∀ (n r : ℕ), 0 < r → r ≤ n →
      ∀ (U X : FrameData n r) (μ δ : ℝ),
        scaledFrame U n → scaledFrame X n → rowCap U μ →
        arcBound X U δ → δ ≤ 1 / 16 →
        ∃ (t : ℕ) (Y : FrameData n r),
          t ≤ C * n * r ^ 2 ∧
          (let out := (resizeStep prog)^[t] (resizeInput X μ)
           prog.length ≤ out.1 ∧ ∀ i j, Y i j = out.2.2.2 i.val j.val) ∧
          scaledFrame Y n ∧ rowCap Y (3 * μ) ∧ arcBound Y U (4 * δ)

end Audit.A10903s11
