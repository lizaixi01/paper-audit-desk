import Mathlib

set_option autoImplicit false

namespace Audit.A2532s5

noncomputable def fallFact (x : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (x - (i : ℝ))

noncomputable def degFallFact (x lam : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (x - (i : ℝ) * lam)

noncomputable def stirlingFirstDeg (lam : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun k => if k = 0 then 1 else 0
  | n + 1 => fun k =>
      (if k = 0 then 0 else stirlingFirstDeg lam n (k - 1))
        + ((k : ℝ) * lam - (n : ℝ)) * stirlingFirstDeg lam n k

noncomputable def degLogCoeff (lam : ℝ) (m : ℕ) : ℝ :=
  (∏ i ∈ Finset.range m, (lam - ((i : ℝ) + 1))) / (Nat.factorial (m + 1) : ℝ)

noncomputable def degDaehee (n : ℕ) (lam x : ℝ) : ℝ :=
  (Nat.factorial n : ℝ)
    * ∑ k ∈ Finset.range (n + 1),
        degLogCoeff lam (n - k) * (fallFact x k / (Nat.factorial k : ℝ))

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (lam x : ℝ),
    degDaehee n lam x
      = (1 / ((n : ℝ) + 1))
          * ∑ m ∈ Finset.range (n + 1),
              ((m : ℝ) + 1) * degFallFact x lam m
                * stirlingFirstDeg lam (n + 1) (m + 1)

end Audit.A2532s5
