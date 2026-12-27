import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2787s20

def denum (a b c n : ℕ) : ℕ :=
  Finset.card
    (Finset.filter
      (fun t : ℕ × (ℕ × ℕ) => a * t.1 + b * t.2.1 + c * t.2.2 = n)
      (Finset.product (Finset.range (n + 1))
        (Finset.product (Finset.range (n + 1)) (Finset.range (n + 1)))))

noncomputable def spow (a b c p mu : ℕ) : ℕ :=
  letI : Decidable (Set.Finite {n : ℕ | denum a b c n ≤ p}) :=
    Classical.propDecidable (Set.Finite {n : ℕ | denum a b c n ≤ p})
  if h : Set.Finite {n : ℕ | denum a b c n ≤ p} then
    Finset.sum h.toFinset (fun n : ℕ => n ^ mu)
  else 0

noncomputable def expr5711 : ℚ :=
  (((50 : ℚ) ^ 7 + (51 : ℚ) ^ 7 + (47 : ℚ) ^ 7 + (53 : ℚ) ^ 7 + (49 : ℚ) ^ 7) /
      (7 * 5 : ℚ))
  - (((50 : ℚ) ^ 6 + (51 : ℚ) ^ 6 + (47 : ℚ) ^ 6 + (53 : ℚ) ^ 6 + (49 : ℚ) ^ 6) /
      (2 : ℚ))
  + (((5 : ℚ) * ((50 : ℚ) ^ 5 + (51 : ℚ) ^ 5 + (47 : ℚ) ^ 5 + (53 : ℚ) ^ 5 + (49 : ℚ) ^ 5)) /
      (2 : ℚ))
  - (((5 : ℚ) ^ 3 * ((50 : ℚ) ^ 3 + (51 : ℚ) ^ 3 + (47 : ℚ) ^ 3 + (53 : ℚ) ^ 3 + (49 : ℚ) ^ 3)) /
      (6 : ℚ))
  + (((5 : ℚ) ^ 5 * ((50 : ℚ) + (51 : ℚ) + (47 : ℚ) + (53 : ℚ) + (49 : ℚ))) /
      (42 : ℚ))

noncomputable def claim_1 : Prop :=
  ((spow 5 7 11 4 6 : ℚ) = expr5711 ∧ expr5711 = (79330369495 : ℚ)) ∧
  (Finset.sum (Finset.Icc 1 46 : Finset ℕ) (fun n : ℕ => n ^ 6) + 48 ^ 6 =
    79330369495)

end Audit.A2787s20
