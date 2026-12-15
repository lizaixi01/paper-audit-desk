import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s1

noncomputable def ivl (x w : ℝ) : Finset ℕ :=
  (Finset.range (Nat.floor x + 1)).filter
    (fun n ↦ 0 < n ∧ x / w < (n : ℝ) ∧ (n : ℝ) ≤ x)

noncomputable def prob (x w : ℝ) (s : ℕ → Bool) : ℝ :=
  (∑ n ∈ ivl x w, if s n = true then (1 : ℝ) / (n : ℝ) else 0) /
    ∑ n ∈ ivl x w, (1 : ℝ) / (n : ℝ)

noncomputable def expct (x w : ℝ) (X : ℤ → ℂ) : ℂ :=
  (∑ n ∈ ivl x w, X (n : ℤ) / (n : ℝ)) /
    ∑ n ∈ ivl x w, (1 : ℝ) / (n : ℝ)

def claim_1 : Prop :=
  ∀ (x w : ℝ → ℝ) (Hplus : ℝ),
    (∀ A : ℝ, 1 ≤ A → 2 ≤ x A ∧ A ≤ w A ∧ w A ≤ x A / Real.log (x A)) →
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Hplus →
    ∀ r : ℤ, |(r : ℝ)| ≤ Hplus →
    (∀ P : ℕ → Bool,
        Filter.Tendsto
          (fun A : ℝ =>
            |prob (x A) (w A)
                (fun n ↦ P n && decide (r ≡ (n : ℤ) [ZMOD q]))
              - (1 : ℝ) / (q : ℝ) *
                prob (x A) (w A) (fun n ↦ P (Int.toNat ((q : ℤ) * (n : ℤ) + r)))|)
          Filter.atTop (nhds 0)) ∧
    ∀ X : ℤ → ℂ, (∀ n : ℤ, ‖X n‖ ≤ 1) →
      Filter.Tendsto
        (fun A : ℝ =>
          ‖expct (x A) (w A)
              (fun n : ℤ => X n * if r ≡ n [ZMOD q] then 1 else 0)
            - (1 : ℝ) / (q : ℝ) *
              expct (x A) (w A) (fun n : ℤ => X ((q : ℤ) * n + r))‖)
        Filter.atTop (nhds 0)

end Audit.A3478s1
