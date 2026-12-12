import Mathlib

set_option autoImplicit false

namespace Audit.A2504s9

noncomputable def liftF2 (b : Polynomial (ZMod 2)) : Polynomial (ZMod 4) :=
  b.sum (fun i a => Polynomial.C ((a.val : ZMod 4)) * Polynomial.X ^ i)

def CongR (n : ℕ) (p q : Polynomial (ZMod 4)) : Prop :=
  Polynomial.X ^ n - 1 ∣ p - q

def claim_1 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s → 0 < r → 0 < s →
    ((∀ (f1 g1 h1 : Polynomial (ZMod 4)) (t1 t2 : ℕ),
      g1 ∣ f1 →
      f1 ∣ Polynomial.X ^ r - 1 →
      Polynomial.natDegree f1 = t1 →
      Polynomial.natDegree g1 = t2 →
      h1 * f1 = Polynomial.X ^ r - 1 →
      ∀ c1 c2 : Polynomial (ZMod 4),
        (∃ p : Polynomial (ZMod 4),
          CongR r c1 (p * (f1 + 2 * g1)) ∧ CongR s c2 0) →
        ∃ a : Polynomial (ZMod 4), ∃ b : Polynomial (ZMod 2),
          Polynomial.natDegree a = r - t1 - 1 ∧
          Polynomial.natDegree b = t1 - t2 - 1 ∧
          CongR r c1 (a * (f1 + 2 * g1) + liftF2 b * (2 * h1 * g1)) ∧
          CongR s c2 0)
    ∧
    (∀ (l f2 g2 h2 w : Polynomial (ZMod 4)) (r1 r2 : ℕ),
      w * g2 = Polynomial.X ^ s - 1 →
      Polynomial.X ^ r - 1 ∣ w * l →
      g2 ∣ f2 →
      f2 ∣ Polynomial.X ^ s - 1 →
      Polynomial.natDegree f2 = r1 →
      Polynomial.natDegree g2 = r2 →
      h2 * f2 = Polynomial.X ^ s - 1 →
      ∀ c1 c2 : Polynomial (ZMod 4),
        (∃ p : Polynomial (ZMod 4),
          CongR r c1 (p * l) ∧ CongR s c2 (p * (f2 + 2 * g2))) →
        ∃ a : Polynomial (ZMod 4), ∃ b : Polynomial (ZMod 2),
          Polynomial.natDegree a = s - r1 - 1 ∧
          Polynomial.natDegree b = r1 - r2 - 1 ∧
          CongR r c1 (a * l + liftF2 b * (h2 * l)) ∧
          CongR s c2 (a * (f2 + 2 * g2) + liftF2 b * (2 * h2 * g2)))
    ∧
    (∀ (f1 g1 l f2 g2 h1 h2 w : Polynomial (ZMod 4)) (t1 t2 r1 r2 : ℕ),
      g1 ∣ f1 →
      f1 ∣ Polynomial.X ^ r - 1 →
      Polynomial.natDegree l < Polynomial.natDegree (f1 + 2 * g1) →
      w * g2 = Polynomial.X ^ s - 1 →
      f1 + 2 * g1 ∣ w * l →
      g2 ∣ f2 →
      f2 ∣ Polynomial.X ^ s - 1 →
      Polynomial.natDegree f1 = t1 →
      Polynomial.natDegree g1 = t2 →
      Polynomial.natDegree f2 = r1 →
      Polynomial.natDegree g2 = r2 →
      h1 * f1 = Polynomial.X ^ r - 1 →
      h2 * f2 = Polynomial.X ^ s - 1 →
      ∀ c1 c2 : Polynomial (ZMod 4),
        (∃ p q : Polynomial (ZMod 4),
          CongR r c1 (p * (f1 + 2 * g1) + q * l) ∧
          CongR s c2 (q * (f2 + 2 * g2))) →
        ∃ a u : Polynomial (ZMod 4), ∃ b v : Polynomial (ZMod 2),
          Polynomial.natDegree a = r - t1 - 1 ∧
          Polynomial.natDegree u = s - r1 - 1 ∧
          Polynomial.natDegree b = t1 - t2 - 1 ∧
          Polynomial.natDegree v = r1 - r2 - 1 ∧
          CongR r c1 (a * (f1 + 2 * g1) + liftF2 b * (2 * h1 * g1) +
            u * l + liftF2 v * (h2 * l)) ∧
          CongR s c2 (u * (f2 + 2 * g2) + liftF2 v * (2 * h2 * g2))))

end Audit.A2504s9
