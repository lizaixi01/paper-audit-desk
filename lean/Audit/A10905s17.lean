import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Basic.Real.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10905s17

def Frame11 (d : ℕ) := Fin d → Fin d → ℝ

noncomputable def scalar11 {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ k, x k * y k

def orthogonal11 {d : ℕ} (a : Frame11 d) : Prop :=
  ∀ i j, scalar11 (a i) (a j) = if i = j then 1 else 0

def feasible11 {d : ℕ} (u : Frame11 d) : Prop :=
  ∀ i, scalar11 (u i) (u i) = 1

noncomputable def distanceSq11 {d : ℕ} (u v : Frame11 d) : ℝ :=
  ∑ i, ∑ k, (u i k - v i k) ^ 2

noncomputable def coords11 {d : ℕ} (a u : Frame11 d) : Frame11 d :=
  fun i k => scalar11 (u i) (a k)

noncomputable def interaction11 {d : ℕ} (z : Frame11 d) (i j : Fin d) : ℝ :=
  ∑ k, (z i k * z j k) ^ 2

-- Equation (13) sums ordered pairs, without Appendix C.2's factor of one half.
noncomputable def objective11 {d : ℕ} (a u : Frame11 d) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else interaction11 (coords11 a u) i j

def localMin11 {d : ℕ} (a u : Frame11 d) : Prop :=
  feasible11 u ∧ ∃ r : ℝ, 0 < r ∧ ∀ v : Frame11 d,
    feasible11 v → distanceSq11 v u < r ^ 2 → objective11 a u ≤ objective11 a v

def unitTangent11 {d : ℕ} (u v : Frame11 d) : Prop :=
  (∀ i, scalar11 (u i) (v i) = 0) ∧ (∑ i, scalar11 (v i) (v i)) = 1

noncomputable def psi11 {d : ℕ} (z : Frame11 d) (i k : Fin d) : ℝ :=
  ∑ j, if i = j then 0 else (z j k) ^ 2 - interaction11 z i j

noncomputable def tangentGradSq11 {d : ℕ} (a u : Frame11 d) : ℝ :=
  let z := coords11 a u
  ∑ i, ∑ k, (4 * z i k * psi11 z i k) ^ 2

-- The Hessian is computed with fixed multipliers.
noncomputable def lagrangeForm11 {d : ℕ} (a u v : Frame11 d) : ℝ :=
  let z := coords11 a u
  let b := coords11 a v
  ∑ i, ∑ k, (4 * psi11 z i k * (b i k) ^ 2 +
    ∑ j, if i = j then 0 else 8 * z i k * z j k * b i k * b j k)

def strictSaddle11 {d : ℕ} (a : Frame11 d) (γ ε δ : ℝ) : Prop :=
  ∀ u : Frame11 d, feasible11 u →
    ε ^ 2 ≤ tangentGradSq11 a u ∨
    (∃ v : Frame11 d, unitTangent11 u v ∧ lagrangeForm11 a u v ≤ -γ) ∨
    (∃ w : Frame11 d, localMin11 a w ∧ distanceSq11 u w ≤ δ ^ 2 ∧
      ∀ x : Frame11 d, feasible11 x → distanceSq11 x w ≤ (2 * δ) ^ 2 →
        ∀ v : Frame11 d, unitTangent11 x v → 1 ≤ lagrangeForm11 a x v)

def signedPermutation11 {d : ℕ} (a u : Frame11 d) : Prop :=
  ∃ π : Equiv.Perm (Fin d), ∃ κ : Fin d → ℝ,
    (∀ i, κ i = 1 ∨ κ i = -1) ∧ ∀ i k, u i k = κ i * a (π i) k

def claim_1 : Prop :=
  ∃ p q r : Polynomial ℝ, ∀ d : ℕ, 0 < d →
    0 < p.eval (d : ℝ) ∧ 0 < q.eval (d : ℝ) ∧ 0 < r.eval (d : ℝ) ∧
    ∀ a : Frame11 d, orthogonal11 a →
      strictSaddle11 a (p.eval (d : ℝ))⁻¹ (q.eval (d : ℝ))⁻¹ (r.eval (d : ℝ))⁻¹ ∧
      ∀ u : Frame11 d, localMin11 a u → signedPermutation11 a u

end Audit.A10905s17
