import Mathlib

set_option autoImplicit false

namespace Audit.A2540s15

noncomputable def expectZN (N : ℕ) (f : ZMod N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, f (i : ZMod N)

noncomputable def muNat (d : ℕ) : ℤ :=
  if (Nat.primeFactorsList d).Nodup then (-1 : ℤ) ^ (Nat.primeFactorsList d).length else 0

noncomputable def lambdaR (Rr : ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors, if (d : ℝ) ≤ Rr then (muNat d : ℝ) * Real.log (Rr / (d : ℝ)) else 0

noncomputable def Wof (w : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p

noncomputable def epsk (k : ℕ) : ℝ :=
  ((2 : ℝ) ^ k * (Nat.factorial (k + 4) : ℝ))⁻¹

noncomputable def Rof (N k : ℕ) : ℝ :=
  (N : ℝ) ^ (((k : ℝ)⁻¹) * ((2 : ℝ) ^ (-((k : ℝ) + 4))))

noncomputable def nuOf (N k w : ℕ) [NeZero N] (x : ZMod N) : ℝ :=
  if epsk k * (N : ℝ) ≤ ((x.val : ℕ) : ℝ) ∧ ((x.val : ℕ) : ℝ) ≤ 2 * epsk k * (N : ℝ) then
    ((Nat.totient (Wof w) : ℝ) / (Wof w : ℝ)) * (lambdaR (Rof N k) (Wof w * x.val + 1)) ^ 2 / Real.log (Rof N k)
  else 1

noncomputable def measureFamily (k : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ (N : ℕ) [NeZero N], N0 ≤ N → Nat.Prime N →
    |expectZN N (nuOf N k (w N)) - 1| < ε ∧ ∀ x : ZMod N, 0 ≤ nuOf N k (w N) x

noncomputable def corrFamily (k : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, 1 < m → m ≤ 2 ^ (k - 1) →
    ∃ τfam : ∀ N : ℕ, ZMod N → ℝ,
      (∀ N : ℕ, ∀ z : ZMod N, 0 ≤ τfam N z) ∧
      (∀ q : ℝ, 1 ≤ q → ∃ C : ℝ, ∃ N0 : ℕ, ∀ (N : ℕ) [NeZero N], N0 ≤ N → Nat.Prime N →
        expectZN N (fun z => (τfam N z) ^ q) ≤ C) ∧
      (∀ (N : ℕ) [NeZero N], ∀ h : Fin m → ZMod N,
        expectZN N (fun x => ∏ i : Fin m, nuOf N k (w N) (x + h i)) ≤
          ∑ i : Fin m, ∑ j : Fin m, if i < j then τfam N (h i - h j) else 0)

noncomputable def claim_1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ w : ℕ → ℕ,
    Filter.Tendsto w Filter.atTop Filter.atTop →
    (∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (w N : ℝ) ≤ ε * Real.log (N : ℝ)) →
    measureFamily k w ∧ corrFamily k w

end Audit.A2540s15
