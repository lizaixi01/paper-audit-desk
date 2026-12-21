import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2504s15

noncomputable def reciprocalPoly (f : Polynomial (ZMod 4)) : Polynomial (ZMod 4) :=
  Finset.sum (Finset.range (f.natDegree + 1))
    (fun i => Polynomial.C (f.coeff i) * (Polynomial.X : Polynomial (ZMod 4)) ^ (f.natDegree - i))

noncomputable def thetaPoly (m : ℕ) : Polynomial (ZMod 4) :=
  Finset.sum (Finset.range m) (fun i => (Polynomial.X : Polynomial (ZMod 4)) ^ i)

noncomputable def phi (r s : ℕ) (c1 c2 : Polynomial (ZMod 4) × Polynomial (ZMod 4)) :
    Polynomial (ZMod 4) ⧸
      Ideal.span ({(Polynomial.X : Polynomial (ZMod 4)) ^ Nat.lcm r s - 1} : Set (Polynomial (ZMod 4))) :=
  let k := Nat.lcm r s
  let num : Polynomial (ZMod 4) :=
    c1.1 * (thetaPoly (k / r)).comp ((Polynomial.X : Polynomial (ZMod 4)) ^ r) *
      (Polynomial.X : Polynomial (ZMod 4)) ^ (k - 1 - c2.1.natDegree) * reciprocalPoly c2.1 +
    c1.2 * (thetaPoly (k / s)).comp ((Polynomial.X : Polynomial (ZMod 4)) ^ s) *
      (Polynomial.X : Polynomial (ZMod 4)) ^ (k - 1 - c2.2.natDegree) * reciprocalPoly c2.2
  Ideal.Quotient.mk
    (Ideal.span ({(Polynomial.X : Polynomial (ZMod 4)) ^ k - 1} : Set (Polynomial (ZMod 4)))) num

def claim_1 : Prop :=
  ∀ (r s : ℕ), 0 < r → 0 < s → Odd r → Odd s →
    (∀ (F1 l F2 : Polynomial (ZMod 4)),
      F1.natDegree < r → l.natDegree < r → F2.natDegree < s →
      phi r s (F1, 0) (l, F2) = 0 →
      Ideal.Quotient.mk
        (Ideal.span ({(Polynomial.X : Polynomial (ZMod 4)) ^ r - 1} : Set (Polynomial (ZMod 4))))
        (F1 * reciprocalPoly l) = 0) ∧
    (∀ (D1 m D2 : Polynomial (ZMod 4)),
      D1.natDegree < s → m.natDegree < r → D2.natDegree < s →
      phi r s (0, D1) (m, D2) = 0 →
      Ideal.Quotient.mk
        (Ideal.span ({(Polynomial.X : Polynomial (ZMod 4)) ^ s - 1} : Set (Polynomial (ZMod 4))))
        (D1 * reciprocalPoly D2) = 0)

end Audit.A2504s15
