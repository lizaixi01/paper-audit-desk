import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2514s4

noncomputable def bellSecondKind (n k : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ l : Fin (n - k + 1) → Fin (n + 1),
    if (∑ q : Fin (n - k + 1), (q.val + 1) * (l q).val = n) ∧
        (∑ q : Fin (n - k + 1), (l q).val = k) then
      (n.factorial : ℝ) / (∏ q : Fin (n - k + 1), ((l q).val.factorial : ℝ)) *
        ∏ q : Fin (n - k + 1),
          (x (q.val + 1) / ((q.val + 1).factorial : ℝ)) ^ (l q).val
    else 0

noncomputable def bellArgsSin (m k : ℕ) (x : ℝ) (q : ℕ) : ℝ :=
  -Real.sin (x + ((q : ℝ) - 1) * Real.pi / 2)

noncomputable def bellArgsCos (m k : ℕ) (x : ℝ) (q : ℕ) : ℝ :=
  if q = m - k + 1 then -Real.cos (x + ((m : ℝ) - (k : ℝ)) * Real.pi / 2)
  else Real.cos (x + ((q : ℝ) - 1) * Real.pi / 2)

def claim_1 : Prop :=
  ∀ k m : ℕ, (k, m) ≠ (0, 0) →
    (∀ i j : ℕ, ∀ x : ℝ,
      iteratedDeriv j (fun t => Real.sin t ^ i) x =
        ((-1 : ℝ) ^ i / 2 ^ i) *
          ∑ q ∈ Finset.range (i + 1),
            (-1 : ℝ) ^ q * (i.choose q : ℝ) * (2 * (q : ℝ) - (i : ℝ)) ^ j *
              Real.cos (((j : ℝ) - (i : ℝ)) * Real.pi / 2 + (2 * (q : ℝ) - (i : ℝ)) * x) ∧
      iteratedDeriv j (fun t => Real.cos t ^ i) x =
        (1 / 2 ^ i) *
          ∑ q ∈ Finset.range (i + 1),
            (i.choose q : ℝ) * (2 * (q : ℝ) - (i : ℝ)) ^ j *
              Real.cos (Real.pi / 2 * (j : ℝ) + (2 * (q : ℝ) - (i : ℝ)) * x) ∧
      (∑ q ∈ Finset.range (i + 1),
        (-1 : ℝ) ^ q * (i.choose q : ℝ) * (2 * (q : ℝ) - (i : ℝ)) ^ j *
          Real.sin (((j : ℝ) - (i : ℝ)) * Real.pi / 2 + (2 * (q : ℝ) - (i : ℝ)) * x)) = 0 ∧
      (∑ q ∈ Finset.range (i + 1),
        (i.choose q : ℝ) * (2 * (q : ℝ) - (i : ℝ)) ^ j *
          Real.sin (Real.pi / 2 * (j : ℝ) + (2 * (q : ℝ) - (i : ℝ)) * x)) = 0) ∧
    (∀ i j : ℕ, 1 ≤ j → j ≤ i → ∀ x : ℝ,
      Real.cos x ≠ 0 →
      bellSecondKind i j (bellArgsSin i j x) =
        ((-1 : ℝ) ^ j / (j.factorial : ℝ)) * Real.cos x ^ j *
          ∑ l ∈ Finset.range (j + 1),
            ((-1 : ℝ) ^ l / 2 ^ l) * (j.choose l : ℝ) * (1 / Real.cos x ^ l) *
              ∑ q ∈ Finset.range (l + 1),
                (l.choose q : ℝ) * (2 * (q : ℝ) - (l : ℝ)) ^ i *
                  Real.cos (Real.pi / 2 * (i : ℝ) + (2 * (q : ℝ) - (l : ℝ)) * x) ∧
      Real.sin x ≠ 0 →
      bellSecondKind i j (bellArgsCos i j x) =
        ((-1 : ℝ) ^ j / (j.factorial : ℝ)) * Real.sin x ^ j *
          ∑ l ∈ Finset.range (j + 1),
            (1 / 2 ^ l) * (j.choose l : ℝ) * (1 / Real.sin x ^ l) *
              ∑ q ∈ Finset.range (l + 1),
                (-1 : ℝ) ^ q * (l.choose q : ℝ) * (2 * (q : ℝ) - (l : ℝ)) ^ i *
                  Real.cos (((i : ℝ) - (l : ℝ)) * Real.pi / 2 + (2 * (q : ℝ) - (l : ℝ)) * x)) ∧
    (∀ n : ℕ, ∀ x : ℝ,
      Real.cos x ≠ 0 →
      iteratedDeriv n Real.tan x =
        -∑ k' ∈ Finset.Icc 1 (n + 1),
          (1 / (k' : ℝ)) *
            ∑ l ∈ Finset.range (k' + 1),
              ((-1 : ℝ) ^ l / 2 ^ l) * (k'.choose l : ℝ) * (1 / Real.cos x ^ l) *
                ∑ q ∈ Finset.range (l + 1),
                  (l.choose q : ℝ) * (2 * (q : ℝ) - (l : ℝ)) ^ (n + 1) *
                    Real.sin (Real.pi / 2 * (n : ℝ) + (2 * (q : ℝ) - (l : ℝ)) * x) ∧
      Real.sin x ≠ 0 →
      iteratedDeriv n (fun t => Real.cos t / Real.sin t) x =
        ∑ k' ∈ Finset.Icc 1 (n + 1),
          (1 / (k' : ℝ)) *
            ∑ l ∈ Finset.range (k' + 1),
              (1 / 2 ^ l) * (k'.choose l : ℝ) * (1 / Real.sin x ^ l) *
                ∑ q ∈ Finset.range (l + 1),
                  (-1 : ℝ) ^ q * (l.choose q : ℝ) * (2 * (q : ℝ) - (l : ℝ)) ^ (n + 1) *
                    Real.sin (((n : ℝ) - (l : ℝ)) * Real.pi / 2 + (2 * (q : ℝ) - (l : ℝ)) * x))

end Audit.A2514s4
