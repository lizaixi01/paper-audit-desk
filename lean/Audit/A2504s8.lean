import Mathlib

set_option autoImplicit false

namespace Audit.A2504s8

abbrev AmbientRs (r s : ℕ) : Type :=
  (Fin r → ZMod 4) × (Fin s → ZMod 4)

noncomputable def vecOf (n : ℕ) (p : Polynomial (ZMod 4)) : Fin n → ZMod 4 :=
  fun i => Finset.sum (Finset.filter (fun j => j % n = i.val) p.support) (fun j => p.coeff j)

noncomputable def pairOf (r s : ℕ) (a b : Polynomial (ZMod 4)) : AmbientRs r s :=
  (vecOf r a, vecOf s b)

noncomputable def shiftedPair (r s i : ℕ) (a b : Polynomial (ZMod 4)) : AmbientRs r s :=
  pairOf r s (Polynomial.X ^ i * a) (Polynomial.X ^ i * b)

noncomputable def codeOf (r s : ℕ) (l f2 g2 : Polynomial (ZMod 4)) : Set (AmbientRs r s) :=
  {y | ∃ p : Polynomial (ZMod 4), y = pairOf r s (p * l) (p * (f2 + Polynomial.C 2 * g2))}

noncomputable def S3Of (r s r1 : ℕ) (l f2 g2 : Polynomial (ZMod 4)) : Set (AmbientRs r s) :=
  {y | ∃ i : ℕ, i < s - r1 ∧ y = shiftedPair r s i l (f2 + Polynomial.C 2 * g2)}

noncomputable def S4Of (r s r1 r2 : ℕ) (l g2 h2 : Polynomial (ZMod 4)) : Set (AmbientRs r s) :=
  {y | ∃ i : ℕ, i < r1 - r2 ∧ y = shiftedPair r s i (h2 * l) (Polynomial.C 2 * h2 * g2)}

noncomputable def IsMinimalGeneratingSet {r s : ℕ} (C S : Set (AmbientRs r s)) : Prop :=
  (∀ y : AmbientRs r s, y ∈ Submodule.span (ZMod 4) S ↔ y ∈ C) ∧
    ∀ a : AmbientRs r s, a ∈ S → a ∉ Submodule.span (ZMod 4) (S \ {a})

noncomputable def claim_1 : Prop :=
  ∀ r s : ℕ, Odd r → Odd s → 0 < r → 0 < s →
    ∀ (l f2 g2 : Polynomial (ZMod 4)) (r1 r2 : ℕ),
      g2 ∣ f2 → f2 ∣ (Polynomial.X ^ s - 1) →
      Polynomial.natDegree f2 = r1 → Polynomial.natDegree g2 = r2 →
      ∃ h2 q : Polynomial (ZMod 4),
        f2 * h2 = Polynomial.X ^ s - 1 ∧
        g2 * q = Polynomial.X ^ s - 1 ∧
        (Polynomial.X ^ r - 1) ∣ q * l ∧
        IsMinimalGeneratingSet (codeOf r s l f2 g2)
          (S3Of r s r1 l f2 g2 ∪ S4Of r s r1 r2 l g2 h2) ∧
        Nat.card ↥(codeOf r s l f2 g2) = 4 ^ (s - r1) * 2 ^ (r1 - r2)

end Audit.A2504s8
