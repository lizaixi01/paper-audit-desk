import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2601s12

noncomputable def Psi (B : ℝ) : Finset ℕ :=
  (Finset.range (Nat.floor B + 1)).filter fun b =>
    0 < b ∧ (Nat.totient b : ℝ) ≤ B

noncomputable def ZeroSet (B : ℝ) : Finset ℚ :=
  (Psi B).biUnion fun b =>
    ((Finset.range b).image fun a => ((a + 1 : ℕ) : ℚ) / (b : ℚ)).filter fun x =>
      x.den = b

noncomputable def A1 (q : ℚ) (B : ℝ) : ℝ :=
  ∏ b ∈ Psi B, (b : ℝ) ^ (((2 * (q : ℝ) + 1) * Nat.totient b : ℝ))

noncomputable def A2 (q : ℚ) (B : ℝ) : ℝ :=
  ∏ b ∈ Psi B, ∏ p ∈ (Nat.primeFactors b),
    (p : ℝ) ^ (((2 * (q : ℝ) + 1) * Nat.totient b / (p - 1) : ℝ))

noncomputable def zr (n : ℕ) : ℝ := (riemannZeta (n : ℂ)).re

noncomputable def Bval (c : ℝ) (s : ℕ) : ℝ :=
  c * (s : ℝ) ^ (1 / 2 : ℝ) / Real.log (s : ℝ) ^ (1 / 2 : ℝ)

noncomputable def fAux (q : ℚ) (s : ℕ) (B X : ℝ) : ℝ :=
  ((X + 2 * (q : ℝ) + 1) / X) ^ (ZeroSet B).card *
    ((X + (q : ℝ)) / (X + (q : ℝ) + 1)) ^ (s + 1)

noncomputable def gAux (q : ℚ) (s : ℕ) (B X : ℝ) : ℝ :=
  A1 q B * A2 q B *
    (q.den : ℝ) ^ (((2 * (q : ℝ) + 1) * (ZeroSet B).card : ℝ)) *
    (X + 2 * (q : ℝ) + 1) ^ (((2 * (q : ℝ) + 1) * (ZeroSet B).card : ℝ)) *
    (((X + (q : ℝ)) ^ (q : ℝ)) /
      ((X + (q : ℝ) + 1) ^ ((q : ℝ) + 1))) ^ (s + 1)

noncomputable def claim_1 : Prop :=
  ∀ (q : ℚ) (hq : 0 < q) (c : ℝ) (hc : 0 < c),
    ∀ x0 : ℕ → ℝ,
      (∀ s : ℕ, Odd s → 0 < x0 s ∧
        fAux q s (Bval c s) (x0 s) = 1) →
      Filter.Tendsto
        (fun k : ℕ =>
          gAux q (2 * k + 1) (Bval c (2 * k + 1)) (x0 (2 * k + 1)) ^
            (1 / ((2 * k + 1 : ℕ) : ℝ) + 1))
        Filter.atTop
        (nhds
          (Real.exp
              ((zr 2 * zr 3 / (4 * zr 6)) *
                (2 * (q : ℝ) + 1) * c ^ 2) *
            ((q : ℝ) ^ (q : ℝ)) /
              (((q : ℝ) + 1) ^ ((q : ℝ) + 1))))

end Audit.A2601s12
