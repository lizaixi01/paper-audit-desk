import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10859s1

open scoped BigOperators

def inBall131 {N : ℕ} (p : Option ℝ) (x₀ : Fin N → ℝ) (ε : ℝ) (x : Fin N → ℝ) : Prop :=
  match p with
  | none => ∀ a, |x a - x₀ a| ≤ ε
  | some q => (∑ a, |x a - x₀ a| ^ q) ≤ ε ^ q

variable {n : ℕ → ℕ}

noncomputable def hidden131 (W : (k : ℕ) → Fin (n (k+1)) → Fin (n k) → ℝ)
    (b : (k : ℕ) → Fin (n k) → ℝ) (x : Fin (n 0) → ℝ) : (k : ℕ) → Fin (n k) → ℝ
  | 0 => x
  | k+1 => fun r => max ((∑ i, W k r i * hidden131 W b x k i) + b (k+1) r) 0

noncomputable def pre131 (W : (k : ℕ) → Fin (n (k+1)) → Fin (n k) → ℝ)
    (b : (k : ℕ) → Fin (n k) → ℝ) (x : Fin (n 0) → ℝ)
    (k : ℕ) (j : Fin (n (k+1))) : ℝ :=
  (∑ i, W k j i * hidden131 W b x k i) + b (k+1) j

def allowed131 (l u d : ℝ) : Prop :=
  (l < 0 ∧ 0 < u ∧ d = u / (u-l)) ∨
  (0 ≤ l ∧ l ≤ u ∧ d = 1) ∨ (l ≤ u ∧ u ≤ 0 ∧ d = 0)

noncomputable def offset131 (up : Bool) (l u a : ℝ) : ℝ :=
  if l < 0 ∧ 0 < u ∧ (if up then 0 < a else a < 0) then l else 0

noncomputable def explicit131 (h : ℕ) (b l u : (k : ℕ) → Fin (n k) → ℝ)
    (A : (k : ℕ) → Fin (n (h+1)) → Fin (n k) → ℝ)
    (up : Bool) (x : Fin (n 0) → ℝ) (j : Fin (n (h+1))) : ℝ :=
  (∑ r, A 0 j r * x r) + b (h+1) j +
    ∑ k ∈ Finset.range h, ∑ r, A (k+1) j r *
      (b (k+1) r - offset131 up (l (k+1) r) (u (k+1) r) (A (k+1) j r))

def claim_1 : Prop :=
  ∀ (h : ℕ) (n : ℕ → ℕ)
    (W : (k : ℕ) → Fin (n (k+1)) → Fin (n k) → ℝ)
    (b l u : (k : ℕ) → Fin (n k) → ℝ)
    (p : Option ℝ) (x₀ : Fin (n 0) → ℝ) (ε : ℝ),
    (∀ k ≤ h+1, 0 < n k) →
    (∀ q : ℝ, p = some q → 1 ≤ q) → 0 ≤ ε →
    (∀ k < h, ∀ r : Fin (n (k+1)), ∀ x, inBall131 p x₀ ε x →
      l (k+1) r ≤ pre131 W b x k r ∧ pre131 W b x k r ≤ u (k+1) r) →
    ∃ (D : (k : ℕ) → Fin (n k) → ℝ)
      (A : (k : ℕ) → Fin (n (h+1)) → Fin (n k) → ℝ)
      (fL fU : (Fin (n 0) → ℝ) → Fin (n (h+1)) → ℝ),
      (∀ i, D 0 i = 1) ∧
      (∀ k < h, ∀ r, allowed131 (l (k+1) r) (u (k+1) r) (D (k+1) r)) ∧
      (∀ j i, A h j i = W h j i * D h i) ∧
      (∀ k < h, ∀ j i, A k j i = (∑ r, A (k+1) j r * W k r i) * D k i) ∧
      fL = explicit131 h b l u A false ∧ fU = explicit131 h b l u A true ∧
      (∀ j, ∀ x, inBall131 p x₀ ε x →
        fL x j ≤ pre131 W b x h j ∧ pre131 W b x h j ≤ fU x j)

end Audit.A10859s1
