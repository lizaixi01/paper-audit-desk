import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s5

noncomputable def diag (X : Type*) [DecidableEq X] (A : Type*) [Fintype A] [DecidableEq A]
    (m₀ m₁ : A → X) (ω : A → Bool) : A → X :=
  fun α => if ω α then m₁ α else m₀ α

noncomputable def box_norm_pow (X : Type*) [Fintype X] [DecidableEq X] (A : Type*) [Fintype A] [DecidableEq A]
    (f : (A → X) → ℝ) : ℝ :=
  (1 / (Fintype.card X : ℝ) ^ (2 * Fintype.card A)) *
  ∑ m₀ : A → X, ∑ m₁ : A → X, ∏ ω : A → Bool, f (diag X A m₀ m₁ ω)

noncomputable def weighted_box_norm_pow (X : Type*) [Fintype X] [DecidableEq X] (A : Type*) [Fintype A] [DecidableEq A]
    (f : (A → X) → ℝ)
    (ν : ∀ α : A, ({β : A // β ≠ α} → X) → ℝ) : ℝ :=
  (1 / (Fintype.card X : ℝ) ^ (2 * Fintype.card A)) *
  ∑ m₀ : A → X, ∑ m₁ : A → X,
    (∏ ω : A → Bool, f (diag X A m₀ m₁ ω)) *
    ∏ α : A, ∏ ω' : {β : A // β ≠ α} → Bool,
      ν α (fun β => if ω' β then m₁ β.val else m₀ β.val)

noncomputable def box_norm (X : Type*) [Fintype X] [DecidableEq X] (A : Type*) [Fintype A] [DecidableEq A]
    (f : (A → X) → ℝ) : ℝ :=
  (box_norm_pow X A f) ^ (1 / (2 : ℝ) ^ (Fintype.card A))

noncomputable def weighted_box_norm (X : Type*) [Fintype X] [DecidableEq X] (A : Type*) [Fintype A] [DecidableEq A]
    (f : (A → X) → ℝ)
    (ν : ∀ α : A, ({β : A // β ≠ α} → X) → ℝ) : ℝ :=
  |weighted_box_norm_pow X A f ν| ^ (1 / (2 : ℝ) ^ (Fintype.card A))

noncomputable def claim_1 : Prop :=
  ∀ (X : Type*) [Fintype X] [DecidableEq X] (A : Type*) [Fintype A] [DecidableEq A]
  (_hA : Nonempty A),
  ∀ (f : (A → X) → ℝ)
    (fA : ∀ α : A, ({β : A // β ≠ α} → X) → ℝ)
    (νA : ∀ α : A, ({β : A // β ≠ α} → X) → ℝ)
    (hν : ∀ α : A, ∀ x : {β : A // β ≠ α} → X, 0 ≤ νA α x)
    (hbound : ∀ α : A, ∀ x : {β : A // β ≠ α} → X, |fA α x| ≤ νA α x),
  |((1 : ℝ) / (Fintype.card X : ℝ) ^ (Fintype.card A)) *
    ∑ m : A → X, f m * ∏ α : A, fA α (fun β : {γ : A // γ ≠ α} => m β.val)| ≤
    weighted_box_norm X A f νA *
    ∏ α : A, (box_norm X {β : A // β ≠ α} (νA α)) ^ ((1 : ℝ) / 2)

end Audit.A3138s5
