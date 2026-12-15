import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3235s32

noncomputable def bellF (s : Finset ℕ) (a : ℕ → ℝ) : ℝ :=
  (∏ i ∈ s, Real.Gamma (a i)) / Real.Gamma (∑ i ∈ s, a i)

noncomputable def claim_1 : Prop :=
  ∀ (m n ℓ : ℕ) (Λ : ℕ → ℕ → ℝ) (θ y : ℕ → ℝ),
    (∀ k ∈ Finset.Icc 1 ℓ, 0 < θ k ∧ θ k < 1) →
    (∑ k ∈ Finset.Icc 1 ℓ, θ k) = 1 →
    (∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 n, 0 < Λ i j) →
    (∀ k ∈ Finset.Icc 1 ℓ, 0 < y k) →
    let S : ℝ := ∑ k ∈ Finset.Icc 1 ℓ, θ k * y k
    let E : ℝ := (2 : ℝ) * (m : ℝ) * (n : ℝ) - (m : ℝ) - (n : ℝ)
    (∏ i ∈ Finset.Icc 1 m, bellF (Finset.Icc 1 m) (fun j => Λ i j * S)) /
        (∏ k ∈ Finset.Icc 1 ℓ,
          (∏ i ∈ Finset.Icc 1 m, bellF (Finset.Icc 1 m) (fun j => Λ i j * y k)) ^ (θ k)) *
      ((∏ j ∈ Finset.Icc 1 n, bellF (Finset.Icc 1 m) (fun i => Λ i j * S)) /
        (∏ k ∈ Finset.Icc 1 ℓ,
          (∏ j ∈ Finset.Icc 1 n, bellF (Finset.Icc 1 m) (fun i => Λ i j * y k)) ^ (θ k)))
    ≥
    (∏ k ∈ Finset.Icc 1 ℓ, y k ^ (E * θ k)) /
        (∑ k ∈ Finset.Icc 1 ℓ, (θ k * y k) ^ E) *
      (∏ i ∈ Finset.Icc 1 m,
        (∑ j ∈ Finset.Icc 1 n, Λ i j) / (∏ j ∈ Finset.Icc 1 n, Λ i j)) *
      (∏ j ∈ Finset.Icc 1 n,
        (∑ i ∈ Finset.Icc 1 m, Λ i j) / (∏ i ∈ Finset.Icc 1 m, Λ i j)) *
      (∏ k ∈ Finset.Icc 1 ℓ,
        ((∏ i ∈ Finset.Icc 1 m,
            (∏ j ∈ Finset.Icc 1 n, Λ i j) / (∑ j ∈ Finset.Icc 1 n, Λ i j)) *
          (∏ j ∈ Finset.Icc 1 n,
            (∏ i ∈ Finset.Icc 1 m, Λ i j) / (∑ i ∈ Finset.Icc 1 m, Λ i j))) ^ (θ k))

end Audit.A3235s32
