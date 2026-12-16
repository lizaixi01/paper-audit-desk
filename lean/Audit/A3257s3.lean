import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3257s3

abbrev SymFun := Polynomial (RatFunc ℚ)

noncomputable def qVar : RatFunc ℚ := RatFunc.X

noncomputable def hPerp (r : ℕ) (P : SymFun) : SymFun :=
  Polynomial.C ((1 - qVar) ^ r / (r.factorial : RatFunc ℚ)) *
    (Polynomial.derivative^[r] P)

noncomputable def elemMul (k : ℤ) (P : SymFun) : SymFun :=
  if 0 ≤ k then (Polynomial.X ^ k.toNat) * P else 0

noncomputable def Bop (m : ℤ) (P : SymFun) : SymFun :=
  Finset.sum (Finset.range (P.natDegree + 1)) (fun r =>
    Polynomial.C (((-1 : RatFunc ℚ) ^ r)) *
      elemMul (m + (r : ℤ)) (hPerp r P))

noncomputable def Cop (m : ℤ) (P : SymFun) : SymFun :=
  Polynomial.C (((-1 / qVar) ^ (m - 1) : RatFunc ℚ)) *
    Finset.sum (Finset.range (P.natDegree + 1)) (fun r =>
      Polynomial.C (((qVar ^ r)⁻¹ : RatFunc ℚ)) *
        elemMul (m + (r : ℤ)) (hPerp r P))

def claim_1 : Prop :=
  ∀ m n : ℤ, 0 < m + n → ∀ P : SymFun,
    Bop n (Cop m P) = Polynomial.C qVar * (Cop m (Bop n P))

end Audit.A3257s3
