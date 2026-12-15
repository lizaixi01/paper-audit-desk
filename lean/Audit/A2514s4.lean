import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2514s4

noncomputable def bellPoly (m k : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ ℓ : (Fin (m - k + 1)) → Fin (k + 1),
    if (∑ q : Fin (m - k + 1), (q.val + 1) * (ℓ q).val = m) ∧ (∑ q : Fin (m - k + 1), (ℓ q).val = k)
    then (m.factorial : ℝ) * ∏ q : Fin (m - k + 1),
      (x (q.val + 1) : ℝ) ^ (ℓ q).val / ((q.val + 1).factorial : ℝ) ^ (ℓ q).val / ((ℓ q).val.factorial : ℝ)
    else 0

def claim_1 : Prop :=
  ∀ (k m : ℕ), k ≠ 0 ∨ m ≠ 0 →
    (∀ x : ℝ, iteratedDeriv m (fun t => (Real.sin t) ^ k) x =
      ((-1 : ℝ) ^ k) / (2 : ℝ) ^ k *
      ∑ q ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ q * (k.choose q : ℝ) * ((2 * (q : ℝ) - k) ^ m) *
        Real.cos ((m - k) * Real.pi / 2 + (2 * (q : ℝ) - k) * x)) ∧
    (∀ x : ℝ, iteratedDeriv m (fun t => (Real.cos t) ^ k) x =
      (1 : ℝ) / (2 : ℝ) ^ k *
      ∑ q ∈ Finset.range (k + 1),
        (k.choose q : ℝ) * ((2 * (q : ℝ) - k) ^ m) *
        Real.cos (Real.pi / 2 * m + (2 * (q : ℝ) - k) * x)) ∧
    (∀ x : ℝ, ∑ q ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ q * (k.choose q : ℝ) * ((2 * (q : ℝ) - k) ^ m) *
      Real.sin ((m - k) * Real.pi / 2 + (2 * (q : ℝ) - k) * x) = 0) ∧
    (∀ x : ℝ, ∑ q ∈ Finset.range (k + 1),
      (k.choose q : ℝ) * ((2 * (q : ℝ) - k) ^ m) *
      Real.sin (Real.pi / 2 * m + (2 * (q : ℝ) - k) * x) = 0) ∧
    (k ≥ 1 → m ≥ k →
      (∀ x : ℝ, bellPoly m k (fun q => (-Real.sin (x + (q - 1) * Real.pi / 2))) =
        ((-1 : ℝ) ^ k) / (k.factorial : ℝ) * (Real.cos x) ^ k *
        ∑ ℓ ∈ Finset.range (k + 1),
          ((-1 : ℝ) ^ ℓ) / (2 : ℝ) ^ ℓ * (k.choose ℓ : ℝ) *
          (1 : ℝ) / (Real.cos x) ^ ℓ *
          ∑ q ∈ Finset.range (ℓ + 1),
            (ℓ.choose q : ℝ) * ((2 * (q : ℝ) - ℓ) ^ m) *
            Real.cos (Real.pi / 2 * m + (2 * (q : ℝ) - ℓ) * x)) ∧
      (∀ x : ℝ, bellPoly m k (fun q => (Real.cos (x + (q - 1) * Real.pi / 2))) =
        ((-1 : ℝ) ^ k) / (k.factorial : ℝ) * (Real.sin x) ^ k *
        ∑ ℓ ∈ Finset.range (k + 1),
          (1 : ℝ) / (2 : ℝ) ^ ℓ * (k.choose ℓ : ℝ) *
          (1 : ℝ) / (Real.sin x) ^ ℓ *
          ∑ q ∈ Finset.range (ℓ + 1),
            (-1 : ℝ) ^ q * (ℓ.choose q : ℝ) * ((2 * (q : ℝ) - ℓ) ^ m) *
            Real.cos ((m - ℓ) * Real.pi / 2 + (2 * (q : ℝ) - ℓ) * x))) ∧
    (∀ n : ℕ, n ≥ 1 →
      (∀ x : ℝ, iteratedDeriv n Real.tan x =
        -∑ k' ∈ Finset.Icc 1 (n + 1),
          (1 : ℝ) / (k' : ℝ) *
          ∑ ℓ ∈ Finset.range (k' + 1),
            ((-1 : ℝ) ^ ℓ) / (2 : ℝ) ^ ℓ * (k'.choose ℓ : ℝ) *
            (1 : ℝ) / (Real.cos x) ^ ℓ *
            ∑ q ∈ Finset.range (ℓ + 1),
              (ℓ.choose q : ℝ) * ((2 * (q : ℝ) - ℓ) ^ (n + 1)) *
              Real.sin (Real.pi / 2 * n + (2 * (q : ℝ) - ℓ) * x)) ∧
      (∀ x : ℝ, iteratedDeriv n Real.tan (Real.pi / 2 - x) =
        ∑ k' ∈ Finset.Icc 1 (n + 1),
          (1 : ℝ) / (k' : ℝ) *
          ∑ ℓ ∈ Finset.range (k' + 1),
            (1 : ℝ) / (2 : ℝ) ^ ℓ * (k'.choose ℓ : ℝ) *
            (1 : ℝ) / (Real.sin x) ^ ℓ *
            ∑ q ∈ Finset.range (ℓ + 1),
              (-1 : ℝ) ^ q * (ℓ.choose q : ℝ) * ((2 * (q : ℝ) - ℓ) ^ (n + 1)) *
              Real.sin ((n - ℓ) * Real.pi / 2 + (2 * (q : ℝ) - ℓ) * x)))

end Audit.A2514s4
