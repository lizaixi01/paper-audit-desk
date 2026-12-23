import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9478s2

noncomputable def pNormN (n : ℕ) (p : ℝ) (v : Fin n → ℝ) : ℝ :=
  Real.rpow (∑ i : Fin n, Real.rpow |v i| p) (1 / p)

def headSum (n : ℕ) (k : ℕ) (v : Fin n → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < k), v i

def weakMajorizes (n : ℕ) (x y : Fin n → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n → headSum n k y ≤ headSum n k x

def claim_1 : Prop :=
  ∀ (n : ℕ) (p : ℝ) (x y : Fin n → ℝ),
    1 < p →
    (∀ i, 0 ≤ x i) →
    (∀ i, 0 ≤ y i) →
    Antitone x → Antitone y →
    weakMajorizes n x y →
    pNormN n p y ≤ pNormN n p x ∧
      (pNormN n p y = pNormN n p x ↔ x = y)

end Audit.A9478s2
