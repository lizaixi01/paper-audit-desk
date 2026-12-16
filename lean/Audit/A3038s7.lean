import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3038s7

noncomputable def F_sum (x : ℝ) : ℝ :=
  ((Finset.range (Nat.floor x + 1)).filter Nat.Prime).sum fun p => (1 : ℝ) / p

noncomputable def mertensB1 : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ =>
    F_sum n - Real.log (Real.log n)

noncomputable def Sr (N D : ℝ) (r : ℕ) : Finset ℕ :=
  (Finset.range (Nat.ceil N)).filter fun n =>
    0 < n ∧ (n : ℝ) < N ∧ Squarefree n ∧ n.primeFactors.card = r ∧
      ∀ p ∈ n.primeFactors, D ≤ (p : ℝ)

noncomputable def N1 (N D : ℝ) : ℝ :=
  Real.exp (Real.sqrt (Real.log N * Real.exp (F_sum D - mertensB1)))

noncomputable def Srk (N D : ℝ) (r k : ℕ) : Finset ℕ :=
  (Sr N D r).filter fun n =>
    (n.primeFactors.filter fun (p : ℕ) => (p : ℝ) < N1 N D).card = k

noncomputable def Sr_bad (N D : ℝ) (r : ℕ) : Finset ℕ :=
  ((Finset.range (r + 1)).filter fun (k : ℕ) =>
    |(r : ℝ) - 0.5 * (k : ℝ)| > (r : ℝ) ^ ((2 : ℝ) / 3)).biUnion (Srk N D r)

def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (N D : ℝ) (r : ℕ),
        0 < Real.log (Real.log D) →
        (1 + ε) * Real.log (Real.log D) < Real.log (Real.log N) →
        0 < r →
        let u := Real.log N / Real.exp (F_sum D - mertensB1)
        1 ≤ ε * (r : ℝ) →
        ε * (r : ℝ) ≤ Real.log u →
        Real.log u ≤ ε⁻¹ * (r : ℝ) →
        ((Sr_bad N D r).card : ℝ) / ((Sr N D r).card : ℝ) ≤
          C * Real.exp (-c * (Real.log (Real.log N)) ^ ((1 : ℝ) / 3))

end Audit.A3038s7
