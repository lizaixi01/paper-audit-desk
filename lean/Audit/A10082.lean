import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10082

abbrev cycRing (n : ℕ) := Polynomial (ZMod 4) ⧸ Ideal.span ({Polynomial.X ^ n - 1} : Set (Polynomial (ZMod 4)))

abbrev dcRing (r s : ℕ) := cycRing r × cycRing s

noncomputable def cycMk (n : ℕ) (p : Polynomial (ZMod 4)) : cycRing n :=
  Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set (Polynomial (ZMod 4)))) p

noncomputable def dcMk (r s : ℕ) (p : Polynomial (ZMod 4)) (q : Polynomial (ZMod 4)) : dcRing r s :=
  (cycMk r p, cycMk s q)

noncomputable def dcSpan1 (r s : ℕ) (p q : Polynomial (ZMod 4)) : Submodule (Polynomial (ZMod 4)) (dcRing r s) :=
  Submodule.span (Polynomial (ZMod 4)) {dcMk r s p q}

noncomputable def dcSpan2 (r s : ℕ) (p1 q1 p2 q2 : Polynomial (ZMod 4)) :
    Submodule (Polynomial (ZMod 4)) (dcRing r s) :=
  Submodule.span (Polynomial (ZMod 4)) {dcMk r s p1 q1, dcMk r s p2 q2}

noncomputable def f2ToZ4Poly (p : Polynomial (ZMod 2)) : Polynomial (ZMod 4) :=
  ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C ((p.coeff i).val : ZMod 4) * Polynomial.X ^ i

noncomputable def genShifts (r s : ℕ) (p q : Polynomial (ZMod 4)) (m : ℕ) : Set (dcRing r s) :=
  { c | ∃ i ∈ Finset.range m, c = ((Polynomial.X : Polynomial (ZMod 4)) ^ i) • dcMk r s p q }

def isMinGenSet {r s : ℕ} (S : Set (dcRing r s)) (C : Submodule (Polynomial (ZMod 4)) (dcRing r s)) : Prop :=
  Submodule.span (ZMod 4) S = C.restrictScalars (ZMod 4) ∧
    ∀ x ∈ S, x ∉ Submodule.span (ZMod 4) (S \ {x})

def claim_1 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s →
    ∀ (f1 g1 l f2 g2 : Polynomial (ZMod 4)),
      g1 ∣ f1 → f1 ∣ (Polynomial.X ^ r - 1) →
      g2 ∣ f2 → f2 ∣ (Polynomial.X ^ s - 1) →
      ∃ l' : Polynomial (ZMod 4),
        dcSpan2 r s (f1 + 2 * g1) 0 l (f2 + 2 * g2) =
          dcSpan2 r s (f1 + 2 * g1) 0 l' (f2 + 2 * g2) ∧
        l'.degree < (f1 + 2 * g1).degree

def claim_2 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s →
    ∀ (C : Submodule (Polynomial (ZMod 4)) (dcRing r s)),
      (∃ f1 g1 : Polynomial (ZMod 4),
        g1 ∣ f1 ∧ f1 ∣ (Polynomial.X ^ r - 1) ∧ C = dcSpan1 r s (f1 + 2 * g1) 0) ∨
      (∃ l f2 g2 q2 : Polynomial (ZMod 4),
        g2 ∣ f2 ∧ f2 ∣ (Polynomial.X ^ s - 1) ∧ g2 * q2 = Polynomial.X ^ s - 1 ∧
        (Polynomial.X ^ r - 1) ∣ (q2 * l) ∧ C = dcSpan1 r s l (f2 + 2 * g2)) ∨
      (∃ f1 g1 l f2 g2 q2 : Polynomial (ZMod 4),
        g1 ∣ f1 ∧ f1 ∣ (Polynomial.X ^ r - 1) ∧
        g2 ∣ f2 ∧ f2 ∣ (Polynomial.X ^ s - 1) ∧ g2 * q2 = Polynomial.X ^ s - 1 ∧
        l.degree < (f1 + 2 * g1).degree ∧
        (f1 + 2 * g1) ∣ (q2 * l) ∧
        C = dcSpan2 r s (f1 + 2 * g1) 0 l (f2 + 2 * g2))

-- [REPAIR] implicit_domain_guard: include standing odd-length assumption Odd r and Odd s from Section 2 and Monic hypotheses on generator factors f1, g1, f2, g2 to exclude unit-inflated factors (such as 1 + 2X) in (ZMod 4)[X] that would violate t2 <= t1 <= r and r2 <= r1 <= s and trigger Nat subtraction truncation
def claim_3 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s →
    ∀ (f1 g1 l f2 g2 h1 h2 q2 : Polynomial (ZMod 4)),
      f1.Monic → g1.Monic → f2.Monic → g2.Monic →
      g1 ∣ f1 → f1 * h1 = Polynomial.X ^ r - 1 →
      g2 ∣ f2 → f2 * h2 = Polynomial.X ^ s - 1 →
      g2 * q2 = Polynomial.X ^ s - 1 →
      l.degree < (f1 + 2 * g1).degree →
      (f1 + 2 * g1) ∣ (q2 * l) →
      let C := dcSpan2 r s (f1 + 2 * g1) 0 l (f2 + 2 * g2)
      let t1 := f1.natDegree
      let t2 := g1.natDegree
      let r1 := f2.natDegree
      let r2 := g2.natDegree
      let S1 := genShifts r s (f1 + 2 * g1) 0 (r - t1)
      let S2 := genShifts r s (2 * h1 * g1) 0 (t1 - t2)
      let S3 := genShifts r s l (f2 + 2 * g2) (s - r1)
      let S4 := genShifts r s (h2 * l) (2 * h2 * g2) (r1 - r2)
      isMinGenSet (S1 ∪ S2 ∪ S3 ∪ S4) C ∧
      Nat.card C = 4 ^ (r + s - t1 - r1) * 2 ^ (t1 + r1 - t2 - r2)

-- [REPAIR] implicit_domain_guard: include standing odd-length assumption Odd r and Odd s from Section 2 and Monic hypotheses on generator factors f1, g1 to exclude unit-inflated factors in (ZMod 4)[X] that trigger Nat subtraction truncation in r - t1 and t1 - t2
def claim_4 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s →
    ∀ (f1 g1 h1 : Polynomial (ZMod 4)),
      f1.Monic → g1.Monic →
      g1 ∣ f1 → f1 * h1 = Polynomial.X ^ r - 1 →
      let C := dcSpan1 r s (f1 + 2 * g1) 0
      let t1 := f1.natDegree
      let t2 := g1.natDegree
      let S1 := genShifts r s (f1 + 2 * g1) 0 (r - t1)
      let S2 := genShifts r s (2 * h1 * g1) 0 (t1 - t2)
      isMinGenSet (S1 ∪ S2) C ∧
      (∀ c ∈ C, c.2 = 0) ∧
      (∀ x : cycRing r, x ∈ Submodule.span (Polynomial (ZMod 4)) {cycMk r (f1 + 2 * g1)} ↔ (x, 0) ∈ C) ∧
      Nat.card C = 4 ^ (r - t1) * 2 ^ (t1 - t2)

-- [REPAIR] implicit_domain_guard: include standing odd-length assumption Odd r and Odd s from Section 2 and Monic hypotheses on generator factors f2, g2 to exclude unit-inflated factors in (ZMod 4)[X] that trigger Nat subtraction truncation in s - r1 and r1 - r2
def claim_5 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s →
    ∀ (l f2 g2 h2 q2 : Polynomial (ZMod 4)),
      f2.Monic → g2.Monic →
      g2 ∣ f2 → f2 * h2 = Polynomial.X ^ s - 1 →
      g2 * q2 = Polynomial.X ^ s - 1 →
      (Polynomial.X ^ r - 1) ∣ (q2 * l) →
      let C := dcSpan1 r s l (f2 + 2 * g2)
      let r1 := f2.natDegree
      let r2 := g2.natDegree
      let S3 := genShifts r s l (f2 + 2 * g2) (s - r1)
      let S4 := genShifts r s (h2 * l) (2 * h2 * g2) (r1 - r2)
      isMinGenSet (S3 ∪ S4) C ∧
      Nat.card C = 4 ^ (s - r1) * 2 ^ (r1 - r2)

-- [REPAIR] implicit_domain_guard: include standing odd-length assumption Odd r and Odd s from Section 2, Monic hypotheses on f1, g1, f2, g2 to prevent Nat subtraction truncation, and interpret loose phrasing with degrees m - 1 as degree < (m : WithBot Nat) to cover the zero polynomial and boundary case m = 0
def claim_6 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s →
    (∀ (f1 g1 h1 : Polynomial (ZMod 4)),
      f1.Monic → g1.Monic →
      g1 ∣ f1 → f1 * h1 = Polynomial.X ^ r - 1 →
      ∀ c ∈ dcSpan1 r s (f1 + 2 * g1) 0,
        ∃ (a : Polynomial (ZMod 4)) (b : Polynomial (ZMod 2)),
          a.degree < ((r - f1.natDegree : ℕ) : WithBot ℕ) ∧
          b.degree < ((f1.natDegree - g1.natDegree : ℕ) : WithBot ℕ) ∧
          c = a • dcMk r s (f1 + 2 * g1) 0 +
            (f2ToZ4Poly b) • dcMk r s (2 * h1 * g1) 0) ∧
    (∀ (l f2 g2 h2 q2 : Polynomial (ZMod 4)),
      f2.Monic → g2.Monic →
      g2 ∣ f2 → f2 * h2 = Polynomial.X ^ s - 1 →
      g2 * q2 = Polynomial.X ^ s - 1 →
      (Polynomial.X ^ r - 1) ∣ (q2 * l) →
      ∀ c ∈ dcSpan1 r s l (f2 + 2 * g2),
        ∃ (a : Polynomial (ZMod 4)) (b : Polynomial (ZMod 2)),
          a.degree < ((s - f2.natDegree : ℕ) : WithBot ℕ) ∧
          b.degree < ((f2.natDegree - g2.natDegree : ℕ) : WithBot ℕ) ∧
          c = a • dcMk r s l (f2 + 2 * g2) +
            (f2ToZ4Poly b) • dcMk r s (h2 * l) (2 * h2 * g2)) ∧
    (∀ (f1 g1 l f2 g2 h1 h2 q2 : Polynomial (ZMod 4)),
      f1.Monic → g1.Monic → f2.Monic → g2.Monic →
      g1 ∣ f1 → f1 * h1 = Polynomial.X ^ r - 1 →
      g2 ∣ f2 → f2 * h2 = Polynomial.X ^ s - 1 →
      g2 * q2 = Polynomial.X ^ s - 1 →
      l.degree < (f1 + 2 * g1).degree →
      (f1 + 2 * g1) ∣ (q2 * l) →
      ∀ c ∈ dcSpan2 r s (f1 + 2 * g1) 0 l (f2 + 2 * g2),
        ∃ (a u : Polynomial (ZMod 4)) (b v : Polynomial (ZMod 2)),
          a.degree < ((r - f1.natDegree : ℕ) : WithBot ℕ) ∧
          u.degree < ((s - f2.natDegree : ℕ) : WithBot ℕ) ∧
          b.degree < ((f1.natDegree - g1.natDegree : ℕ) : WithBot ℕ) ∧
          v.degree < ((f2.natDegree - g2.natDegree : ℕ) : WithBot ℕ) ∧
          c = a • dcMk r s (f1 + 2 * g1) 0 +
            (f2ToZ4Poly b) • dcMk r s (2 * h1 * g1) 0 +
            u • dcMk r s l (f2 + 2 * g2) +
            (f2ToZ4Poly v) • dcMk r s (h2 * l) (2 * h2 * g2))

end Audit.A10082
