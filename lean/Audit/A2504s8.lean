import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2504s8

noncomputable def qrPoly (n : ℕ) : Type :=
  Polynomial (ZMod 4) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 4)) ^ n - 1}

noncomputable instance (n : ℕ) : CommRing (qrPoly n) :=
  Ideal.Quotient.commRing _

noncomputable instance (n : ℕ) : Algebra (Polynomial (ZMod 4)) (qrPoly n) :=
  Ideal.Quotient.algebra _

noncomputable instance (n : ℕ) : Algebra (ZMod 4) (qrPoly n) :=
  Algebra.compHom (qrPoly n) (Polynomial.C : ZMod 4 →+* Polynomial (ZMod 4))

noncomputable def qrMk (n : ℕ) (p : Polynomial (ZMod 4)) : qrPoly n :=
  Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod 4)) ^ n - 1}) p

def claim_1 : Prop :=
  ∀ (r s : ℕ), Odd r → Odd s →
  ∀ (l f₂ g₂ : Polynomial (ZMod 4)),
    g₂ ∣ f₂ →
    f₂ ∣ (Polynomial.X : Polynomial (ZMod 4)) ^ s - 1 →
    ∀ (h₂ q₂ : Polynomial (ZMod 4)),
      (Polynomial.X : Polynomial (ZMod 4)) ^ s - 1 = f₂ * h₂ →
      (Polynomial.X : Polynomial (ZMod 4)) ^ s - 1 = g₂ * q₂ →
      ((Polynomial.X : Polynomial (ZMod 4)) ^ r - 1) ∣ q₂ * l →
      let r₁ := f₂.natDegree
      let r₂ := g₂.natDegree
      let gen : qrPoly r × qrPoly s := (qrMk r l, qrMk s (f₂ + 2 * g₂))
      let C : Submodule (Polynomial (ZMod 4)) (qrPoly r × qrPoly s) :=
        Submodule.span (Polynomial (ZMod 4)) {gen}
      let C_R : Submodule (ZMod 4) (qrPoly r × qrPoly s) :=
        { carrier := C
          add_mem' := fun ha hb => C.add_mem ha hb
          zero_mem' := C.zero_mem
          smul_mem' := fun a _ hx => by
            change (Polynomial.C a) • _ ∈ C
            exact C.smul_mem (Polynomial.C a) hx }
      let S₃ : Set (qrPoly r × qrPoly s) :=
        {x | ∃ i < s - r₁, x = (Polynomial.X : Polynomial (ZMod 4)) ^ i • gen}
      let S₄ : Set (qrPoly r × qrPoly s) :=
        {x | ∃ i < r₁ - r₂,
          x = (Polynomial.X : Polynomial (ZMod 4)) ^ i • (qrMk r (h₂ * l), qrMk s (2 * h₂ * g₂))}
      let S := S₃ ∪ S₄
      Submodule.span (ZMod 4) S = C_R ∧
      (∀ x ∈ S, x ∉ Submodule.span (ZMod 4) (S \ {x})) ∧
      Set.ncard (C : Set (qrPoly r × qrPoly s)) = 4 ^ (s - r₁) * 2 ^ (r₁ - r₂)

end Audit.A2504s8
