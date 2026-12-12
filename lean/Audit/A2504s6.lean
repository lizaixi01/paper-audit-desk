import Mathlib

set_option autoImplicit false

namespace Audit.A2504s6

abbrev Q4 (n : ℕ) :=
  Polynomial (ZMod 4) ⧸ Ideal.span {(Polynomial.X ^ n - 1 : Polynomial (ZMod 4))}

noncomputable def mkq {n : ℕ} (p : Polynomial (ZMod 4)) : Q4 n :=
  Ideal.Quotient.mk _ p

noncomputable def codeSet4 (r s : ℕ) (f1 g1 l f2 g2 : Polynomial (ZMod 4)) :
    Set (Q4 r × Q4 s) :=
  {c | ∃ p q : Polynomial (ZMod 4),
    c = (mkq (p * (f1 + Polynomial.C 2 * g1) + q * l),
      mkq (q * (f2 + Polynomial.C 2 * g2)))}

noncomputable def S1set4 (r s t1 : ℕ) (f1 g1 : Polynomial (ZMod 4)) :
    Set (Q4 r × Q4 s) :=
  ⋃ i ∈ Finset.range (r - t1),
    {(mkq (Polynomial.X ^ i * (f1 + Polynomial.C 2 * g1)),
      mkq (0 : Polynomial (ZMod 4)))}

noncomputable def S2set4 (r s t1 t2 : ℕ) (h1 g1 : Polynomial (ZMod 4)) :
    Set (Q4 r × Q4 s) :=
  ⋃ i ∈ Finset.range (t1 - t2),
    {(mkq (Polynomial.X ^ i * (Polynomial.C 2 * h1 * g1)),
      mkq (0 : Polynomial (ZMod 4)))}

noncomputable def S3set4 (r s r1 : ℕ) (l f2 g2 : Polynomial (ZMod 4)) :
    Set (Q4 r × Q4 s) :=
  ⋃ i ∈ Finset.range (s - r1),
    {(mkq (Polynomial.X ^ i * l),
      mkq (Polynomial.X ^ i * (f2 + Polynomial.C 2 * g2)))}

noncomputable def S4set4 (r s r1 r2 : ℕ) (l h2 g2 : Polynomial (ZMod 4)) :
    Set (Q4 r × Q4 s) :=
  ⋃ i ∈ Finset.range (r1 - r2),
    {(mkq (Polynomial.X ^ i * (h2 * l)),
      mkq (Polynomial.X ^ i * (Polynomial.C 2 * h2 * g2)))}

noncomputable def allS4 (r s t1 t2 r1 r2 : ℕ)
    (f1 g1 l f2 g2 h1 h2 : Polynomial (ZMod 4)) : Set (Q4 r × Q4 s) :=
  S1set4 r s t1 f1 g1 ∪ S2set4 r s t1 t2 h1 g1 ∪
    S3set4 r s r1 l f2 g2 ∪ S4set4 r s r1 r2 l h2 g2

def claim_1 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s → 0 < r → 0 < s →
  ∀ (f1 g1 l f2 g2 h1 h2 : Polynomial (ZMod 4)),
  ∀ (t1 t2 r1 r2 : ℕ),
    Polynomial.natDegree f1 = t1 →
    Polynomial.natDegree g1 = t2 →
    Polynomial.natDegree f2 = r1 →
    Polynomial.natDegree g2 = r2 →
    g1 ∣ f1 →
    f1 ∣ (Polynomial.X ^ r - 1 : Polynomial (ZMod 4)) →
    g2 ∣ f2 →
    f2 ∣ (Polynomial.X ^ s - 1 : Polynomial (ZMod 4)) →
    f1 * h1 = (Polynomial.X ^ r - 1 : Polynomial (ZMod 4)) →
    f2 * h2 = (Polynomial.X ^ s - 1 : Polynomial (ZMod 4)) →
    Polynomial.natDegree l <
      Polynomial.natDegree (f1 + Polynomial.C 2 * g1) →
    (∃ k m : Polynomial (ZMod 4),
      g2 * m = (Polynomial.X ^ s - 1 : Polynomial (ZMod 4)) ∧
      m * l = (f1 + Polynomial.C 2 * g1) * k) →
    ((Submodule.span (ZMod 4)
      (allS4 r s t1 t2 r1 r2 f1 g1 l f2 g2 h1 h2) : Set (Q4 r × Q4 s)) =
      codeSet4 r s f1 g1 l f2 g2 ∧
    (∀ x ∈ allS4 r s t1 t2 r1 r2 f1 g1 l f2 g2 h1 h2,
      x ∉ Submodule.span (ZMod 4)
        (allS4 r s t1 t2 r1 r2 f1 g1 l f2 g2 h1 h2 \ {x})) ∧
    Nat.card (codeSet4 r s f1 g1 l f2 g2) =
      4 ^ (r + s - t1 - r1) * 2 ^ (t1 + r1 - t2 - r2))

end Audit.A2504s6
