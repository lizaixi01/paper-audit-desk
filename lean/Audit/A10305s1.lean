import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10305s1

def intervalN (n : ℤ) : Set ℤ := {x : ℤ | 1 ≤ x ∧ x ≤ n}

def pmOneSet : Set ℤ := {-1, 1}

def hasSubsetWeight (X : Set ℤ) (f : {x : ℤ // x ∈ X} → ℤ) (Y : Set ℤ) (w : ℤ) : Prop :=
  Y ⊆ X ∧ ∃ F : Finset {x : ℤ // x ∈ X}, (∀ x : {x : ℤ // x ∈ X}, x ∈ F ↔ x.val ∈ Y) ∧ Finset.sum F f = w

def isBoundedGapBlock (d k : ℤ) (A : Set ℤ) : Prop :=
  0 < d ∧ 0 < k ∧
    ∃ (m : ℕ) (a : Fin m → ℤ),
      (m : ℤ) = k ∧
      (∀ i j : Fin m, i.val < j.val → a i < a j) ∧
      (∀ i j : Fin m, i.val + 1 = j.val → a j - a i ≤ d) ∧
      (∀ x : ℤ, x ∈ A ↔ ∃ i : Fin m, a i = x)

def claim_1 : Prop :=
  ∀ (k d n : ℤ), 0 < k → 0 < d → 0 < n → 2 ≤ d →
    ∀ (f : {x : ℤ // x ∈ intervalN n} → {y : ℤ // y ∈ pmOneSet}),
      (∃ (S T : Set ℤ),
        isBoundedGapBlock k d S ∧ S ⊆ intervalN n ∧
        isBoundedGapBlock k d T ∧ T ⊆ intervalN n ∧
        (∃ wS : ℤ, hasSubsetWeight (intervalN n) (fun x => (f x).val) S wS ∧ wS < 0) ∧
        (∃ wT : ℤ, hasSubsetWeight (intervalN n) (fun x => (f x).val) T wT ∧ 0 < wT)) →
      ∃ (B : Set ℤ),
        isBoundedGapBlock k d B ∧
        hasSubsetWeight (intervalN n) (fun x => (f x).val) B 0

end Audit.A10305s1
