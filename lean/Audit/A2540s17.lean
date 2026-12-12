import Mathlib

set_option autoImplicit false

namespace Audit.A2540s17

noncomputable def mobiusReal (d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ)

noncomputable def LambdaR (R : ℝ) (n : ℤ) : ℝ :=
  ∑ d ∈ Finset.filter (fun d : ℕ => (d : ℤ) ∣ n ∧ (d : ℝ) ≤ R) (Finset.range (Nat.floor R + 1)),
    mobiusReal d * Real.log (R / (d : ℝ))

noncomputable def deltaNat {m : ℕ} (h : Fin m → ℤ) : ℕ :=
  ∏ q ∈ Finset.filter (fun q : Fin m × Fin m => q.1 < q.2) (Finset.univ ×ˢ Finset.univ),
    Int.natAbs (h q.2 - h q.1)

noncomputable def primeProduct (C : ℝ) (D : ℕ) : ℝ :=
  ∏ p ∈ Finset.filter (fun p : ℕ => Nat.Prime p ∧ p ∣ D) (Finset.Icc 2 D),
    (1 + C * (Real.sqrt (p : ℝ))⁻¹)

noncomputable def Wof (w : ℕ) : ℕ :=
  ∏ p ∈ Finset.filter Nat.Prime (Finset.Icc 2 w), p

noncomputable def Rof (k N : ℕ) : ℝ :=
  (N : ℝ) ^ (((k : ℝ) * (2 : ℝ) ^ (k + 4))⁻¹)

noncomputable def averageOver {m : ℕ} (B : Finset ℤ) (R : ℝ) (W : ℕ) (h : Fin m → ℤ) : ℝ :=
  (∑ x ∈ B, ∏ i : Fin m, (LambdaR R ((W : ℤ) * (x + h i) + 1)) ^ 2) / (B.card : ℝ)

noncomputable def claim_1 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
  ∀ wseq : ℕ → ℕ,
    Filter.Tendsto wseq Filter.atTop Filter.atTop →
    Asymptotics.IsLittleO Filter.atTop (fun N : ℕ => (wseq N : ℝ)) (fun N : ℕ => Real.log (Real.log N)) →
    ∀ k : ℕ, 1 ≤ k →
    ∃ C : ℝ, 0 ≤ C ∧
    ∃ err : ℕ → ℝ, Filter.Tendsto err Filter.atTop (nhds 0) ∧
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Nat.Prime N →
      ∀ B : Finset ℤ, ∀ h : Fin m → ℤ,
        (∃ a b : ℤ, B = Finset.Icc a b ∧ (Rof k N) ^ (10 * m) ≤ (b : ℝ) - (a : ℝ)) →
        Function.Injective h →
        (∀ i, Int.natAbs (h i) ≤ N ^ 2) →
        averageOver B (Rof k N) (Wof (wseq N)) h ≤
          (1 + err N) *
            (((Wof (wseq N) : ℝ) * Real.log (Rof k N) / (Nat.totient (Wof (wseq N)) : ℝ)) ^ m) *
            primeProduct C (deltaNat h)

end Audit.A2540s17
