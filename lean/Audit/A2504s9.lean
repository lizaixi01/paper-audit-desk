import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2504s9

open Polynomial

abbrev qr (r : ℕ) := (ZMod 4)[X] ⧸ Ideal.span {(X : (ZMod 4)[X]) ^ r - 1}

noncomputable def toqr (r : ℕ) (f : (ZMod 4)[X]) : qr r :=
  Ideal.Quotient.mk (Ideal.span {(X : (ZMod 4)[X]) ^ r - 1}) f

noncomputable def pr {r s : ℕ} (f g : (ZMod 4)[X]) : qr r × qr s := (toqr r f, toqr s g)

noncomputable def dshift {r s : ℕ} (v : qr r × qr s) : qr r × qr s :=
  (toqr r X * v.1, toqr s X * v.2)

noncomputable def actP {r s : ℕ} (a : (ZMod 4)[X]) (v : qr r × qr s) : qr r × qr s :=
  ∑ i ∈ Finset.range (a.natDegree + 1), a.coeff i • (dshift^[i] v)

noncomputable def actF {r s : ℕ} (b : (ZMod 2)[X]) (v : qr r × qr s) : qr r × qr s :=
  ∑ i ∈ Finset.range (b.natDegree + 1), ((b.coeff i).val : ZMod 4) • (dshift^[i] v)

noncomputable def cycSpan {r s : ℕ} (v : qr r × qr s) : Submodule (ZMod 4) (qr r × qr s) :=
  Submodule.span (ZMod 4) {w | ∃ i : ℕ, w = dshift^[i] v}

def isDC {r s : ℕ} (C : Submodule (ZMod 4) (qr r × qr s)) : Prop := ∀ v ∈ C, dshift v ∈ C

def claim_1 : Prop :=
  ∀ r s : ℕ, Odd r → Odd s →
    ((∀ f1 g1 : (ZMod 4)[X], g1 ∣ f1 → f1 ∣ (X : (ZMod 4)[X]) ^ r - 1 →
        ∀ t1 t2 : ℕ, f1.natDegree = t1 → g1.natDegree = t2 →
        ∀ h1 : (ZMod 4)[X], h1 * f1 = (X : (ZMod 4)[X]) ^ r - 1 →
        ∀ C : Submodule (ZMod 4) (qr r × qr s), isDC C →
          C = cycSpan (pr (f1 + 2 * g1) 0) →
          ∀ c ∈ C, ∃ a : (ZMod 4)[X], ∃ b : (ZMod 2)[X],
            a.natDegree ≤ r - t1 - 1 ∧ b.natDegree ≤ t1 - t2 - 1 ∧
            c = actP a (pr (f1 + 2 * g1) 0) + actF b (pr (2 * h1 * g1) 0)) ∧
    (∀ l f2 g2 : (ZMod 4)[X], g2 ∣ f2 → f2 ∣ (X : (ZMod 4)[X]) ^ s - 1 →
        ∀ q2 : (ZMod 4)[X], q2 * g2 = (X : (ZMod 4)[X]) ^ s - 1 →
        (X : (ZMod 4)[X]) ^ r - 1 ∣ q2 * l →
        ∀ r1 r2 : ℕ, f2.natDegree = r1 → g2.natDegree = r2 →
        ∀ h2 : (ZMod 4)[X], h2 * f2 = (X : (ZMod 4)[X]) ^ s - 1 →
        ∀ C : Submodule (ZMod 4) (qr r × qr s), isDC C →
          C = cycSpan (pr l (f2 + 2 * g2)) →
          ∀ c ∈ C, ∃ a : (ZMod 4)[X], ∃ b : (ZMod 2)[X],
            a.natDegree ≤ s - r1 - 1 ∧ b.natDegree ≤ r1 - r2 - 1 ∧
            c = actP a (pr l (f2 + 2 * g2)) + actF b (pr (h2 * l) (2 * h2 * g2))) ∧
    (∀ f1 g1 l f2 g2 : (ZMod 4)[X],
        g1 ∣ f1 → f1 ∣ (X : (ZMod 4)[X]) ^ r - 1 →
        l.natDegree < (f1 + 2 * g1).natDegree →
        g2 ∣ f2 → f2 ∣ (X : (ZMod 4)[X]) ^ s - 1 →
        ∀ q2 : (ZMod 4)[X], q2 * g2 = (X : (ZMod 4)[X]) ^ s - 1 →
        f1 + 2 * g1 ∣ q2 * l →
        ∀ t1 t2 r1 r2 : ℕ, f1.natDegree = t1 → g1.natDegree = t2 →
          f2.natDegree = r1 → g2.natDegree = r2 →
        ∀ h1 h2 : (ZMod 4)[X],
          h1 * f1 = (X : (ZMod 4)[X]) ^ r - 1 →
          h2 * f2 = (X : (ZMod 4)[X]) ^ s - 1 →
        ∀ C : Submodule (ZMod 4) (qr r × qr s), isDC C →
          C = cycSpan (pr (f1 + 2 * g1) 0) ⊔ cycSpan (pr l (f2 + 2 * g2)) →
          ∀ c ∈ C, ∃ a u : (ZMod 4)[X], ∃ b vb : (ZMod 2)[X],
            a.natDegree ≤ r - t1 - 1 ∧ u.natDegree ≤ s - r1 - 1 ∧
            b.natDegree ≤ t1 - t2 - 1 ∧ vb.natDegree ≤ r1 - r2 - 1 ∧
            c = actP a (pr (f1 + 2 * g1) 0) + actF b (pr (2 * h1 * g1) 0)
                + actP u (pr l (f2 + 2 * g2)) + actF vb (pr (h2 * l) (2 * h2 * g2))))

end Audit.A2504s9
