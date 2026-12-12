import Mathlib

set_option autoImplicit false

namespace Audit.A2514s4

noncomputable def cotR (x : ℝ) : ℝ :=
  Real.cos x / Real.sin x

noncomputable def bellPol (n k : ℕ) (xs : ℕ → ℝ) : ℝ :=
  ∑ a : Fin (n - k + 1) → Fin (n + 1),
    if ((∑ j : Fin (n - k + 1), (j.val + 1) * (a j).val) = n ∧ (∑ j : Fin (n - k + 1), (a j).val) = k) then
      ((Nat.factorial n : ℝ) / ∏ j : Fin (n - k + 1), (Nat.factorial (a j).val : ℝ)) *
        ∏ j : Fin (n - k + 1), (xs j.val / (Nat.factorial (j.val + 1) : ℝ)) ^ (a j).val
    else 0

noncomputable def bellArgsCos (m k : ℕ) (x : ℝ) : ℕ → ℝ :=
  fun j => if j = m - k then -Real.sin (x + ((m : ℝ) - (k : ℝ)) * Real.pi / 2)
    else Real.cos (x + ((j : ℝ) + 1) * Real.pi / 2)

noncomputable def bellArgsSin (m k : ℕ) (x : ℝ) : ℕ → ℝ :=
  fun j => if j = m - k then -Real.cos (x + ((m : ℝ) - (k : ℝ)) * Real.pi / 2)
    else Real.sin (x + ((j : ℝ) + 1) * Real.pi / 2)

noncomputable def inner6 (k m : ℕ) (x : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (k + 1),
    ((-1 : ℝ) ^ q * (Nat.choose k q : ℝ) * (2 * (q : ℝ) - (k : ℝ)) ^ m *
      Real.cos (((m : ℝ) - (k : ℝ)) * Real.pi / 2 + (2 * (q : ℝ) - (k : ℝ)) * x))

noncomputable def inner7 (k m : ℕ) (x : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (k + 1),
    ((Nat.choose k q : ℝ) * (2 * (q : ℝ) - (k : ℝ)) ^ m *
      Real.cos (Real.pi / 2 * (m : ℝ) + (2 * (q : ℝ) - (k : ℝ)) * x))

noncomputable def inner8 (k m : ℕ) (x : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (k + 1),
    ((-1 : ℝ) ^ q * (Nat.choose k q : ℝ) * (2 * (q : ℝ) - (k : ℝ)) ^ m *
      Real.sin (((m : ℝ) - (k : ℝ)) * Real.pi / 2 + (2 * (q : ℝ) - (k : ℝ)) * x))

noncomputable def inner9 (k m : ℕ) (x : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (k + 1),
    ((Nat.choose k q : ℝ) * (2 * (q : ℝ) - (k : ℝ)) ^ m *
      Real.sin (Real.pi / 2 * (m : ℝ) + (2 * (q : ℝ) - (k : ℝ)) * x))

noncomputable def innerTan (ell n : ℕ) (x : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (ell + 1),
    ((Nat.choose ell q : ℝ) * (2 * (q : ℝ) - (ell : ℝ)) ^ (n + 1) *
      Real.sin (Real.pi / 2 * (n : ℝ) + (2 * (q : ℝ) - (ell : ℝ)) * x))

noncomputable def innerCot (ell n : ℕ) (x : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (ell + 1),
    ((-1 : ℝ) ^ q * (Nat.choose ell q : ℝ) * (2 * (q : ℝ) - (ell : ℝ)) ^ (n + 1) *
      Real.sin (((n : ℝ) - (ell : ℝ)) * Real.pi / 2 + (2 * (q : ℝ) - (ell : ℝ)) * x))

noncomputable def bellMidCos (k m : ℕ) (x : ℝ) : ℝ :=
  ∑ ell ∈ Finset.range (k + 1),
    ((-1 : ℝ) ^ ell / (2 : ℝ) ^ ell * (Nat.choose k ell : ℝ) * (1 / (Real.cos x) ^ ell) * inner7 ell m x)

noncomputable def bellMidSin (k m : ℕ) (x : ℝ) : ℝ :=
  ∑ ell ∈ Finset.range (k + 1),
    (1 / (2 : ℝ) ^ ell * (Nat.choose k ell : ℝ) * (1 / (Real.sin x) ^ ell) * inner6 ell m x)

noncomputable def bellRhsCos (m k : ℕ) (x : ℝ) : ℝ :=
  ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) * (Real.cos x) ^ k * bellMidCos k m x

noncomputable def bellRhsSin (m k : ℕ) (x : ℝ) : ℝ :=
  ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) * (Real.sin x) ^ k * bellMidSin k m x

noncomputable def tanMid (t n : ℕ) (x : ℝ) : ℝ :=
  ∑ ell ∈ Finset.range (t + 1),
    ((-1 : ℝ) ^ ell / (2 : ℝ) ^ ell * (Nat.choose t ell : ℝ) * (1 / (Real.cos x) ^ ell) * innerTan ell n x)

noncomputable def cotMid (t n : ℕ) (x : ℝ) : ℝ :=
  ∑ ell ∈ Finset.range (t + 1),
    (1 / (2 : ℝ) ^ ell * (Nat.choose t ell : ℝ) * (1 / (Real.sin x) ^ ell) * innerCot ell n x)

noncomputable def tanRhs (n : ℕ) (x : ℝ) : ℝ :=
  -∑ t ∈ Finset.Icc 1 (n + 1), (1 / (t : ℝ) * tanMid t n x)

noncomputable def cotRhs (n : ℕ) (x : ℝ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 (n + 1), (1 / (t : ℝ) * cotMid t n x)

def claim_1 : Prop :=
  (∀ k m : ℕ, (k, m) ≠ (0, 0) → ∀ x : ℝ,
    (deriv^[m] (fun y : ℝ => (Real.sin y) ^ k)) x = (((-1 : ℝ) ^ k / (2 : ℝ) ^ k) * inner6 k m x) ∧
    (deriv^[m] (fun y : ℝ => (Real.cos y) ^ k)) x = ((1 / (2 : ℝ) ^ k) * inner7 k m x) ∧
    inner8 k m x = 0 ∧
    inner9 k m x = 0) ∧
  (∀ k m : ℕ, 1 ≤ k → k ≤ m → ∀ x : ℝ,
    (Real.cos x ≠ 0 → bellPol m k (bellArgsCos m k x) = bellRhsCos m k x) ∧
    (Real.sin x ≠ 0 → bellPol m k (bellArgsSin m k x) = bellRhsSin m k x)) ∧
  (∀ n : ℕ, ∀ x : ℝ, Real.cos x ≠ 0 → (deriv^[n] Real.tan) x = tanRhs n x) ∧
  (∀ n : ℕ, ∀ x : ℝ, Real.sin x ≠ 0 → (deriv^[n] cotR) x = cotRhs n x)

end Audit.A2514s4
