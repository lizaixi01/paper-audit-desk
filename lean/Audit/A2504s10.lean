import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2504s10

open scoped BigOperators

abbrev Cyclic (n : ℕ) := Polynomial (ZMod 4) ⧸ Ideal.span ({Polynomial.X^n-1} : Set (Polynomial (ZMod 4)))
abbrev PairCode (r s : ℕ) := Cyclic r × Cyclic s
noncomputable def residue (n : ℕ) (p : Polynomial (ZMod 4)) : Cyclic n :=
  Ideal.Quotient.mk (Ideal.span ({Polynomial.X^n-1} : Set (Polynomial (ZMod 4)))) p
noncomputable def word (r s : ℕ) (p q : Polynomial (ZMod 4)) : PairCode r s := (residue r p,residue s q)
noncomputable def generated (r s : ℕ) (p q : Polynomial (ZMod 4)) : Submodule (Polynomial (ZMod 4)) (PairCode r s) :=
  Submodule.span (Polynomial (ZMod 4)) {word r s p q}
noncomputable def asPoly {n : ℕ} (v : Fin n → ZMod 4) : Polynomial (ZMod 4) :=
  ∑ i : Fin n, Polynomial.C (v i)*Polynomial.X^i.val
noncomputable def toResidues (r s : ℕ) : ((Fin r → ZMod 4) × (Fin s → ZMod 4)) →ₗ[ZMod 4] PairCode r s where
  toFun c := word r s (asPoly c.1) (asPoly c.2)
  map_add' c d := by
    ext <;> simp only [word, residue, Prod.fst_add, Prod.snd_add, asPoly, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    ext
    · simp only [word, residue, Prod.smul_fst, asPoly, Pi.smul_apply, smul_eq_mul,
        map_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
      change Ideal.Quotient.mk _ (Polynomial.C a * ∑ i : Fin r, Polynomial.C (c.1 i)*Polynomial.X^i.val) = _
      rw [← Polynomial.smul_eq_C_mul]
      exact map_smul (Ideal.Quotient.mkₐ (ZMod 4) _) a _
    · simp only [word, residue, Prod.smul_snd, asPoly, Pi.smul_apply, smul_eq_mul,
        map_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
      change Ideal.Quotient.mk _ (Polynomial.C a * ∑ i : Fin s, Polynomial.C (c.2 i)*Polynomial.X^i.val) = _
      rw [← Polynomial.smul_eq_C_mul]
      exact map_smul (Ideal.Quotient.mkₐ (ZMod 4) _) a _
noncomputable def codewords (r s : ℕ) (C : Submodule (Polynomial (ZMod 4)) (PairCode r s)) :=
  Submodule.comap (toResidues r s) (C.restrictScalars (ZMod 4))
def lee (a : ZMod 4) : ℕ := if a=0 then 0 else if a=2 then 2 else 1
def weight {r s : ℕ} (w : (Fin r → ZMod 4) × (Fin s → ZMod 4)) : ℕ :=
  (∑ i : Fin r, lee (w.1 i)) + ∑ j : Fin s, lee (w.2 j)
noncomputable def weightEnum {r s : ℕ} (C : Submodule (ZMod 4) ((Fin r → ZMod 4) × (Fin s → ZMod 4))) : MvPolynomial (Fin 2) ℕ :=
  letI : Fintype C := Fintype.ofFinite C
  ∑ w : C, MvPolynomial.X 0^(2*(r+s)-weight w.1)*MvPolynomial.X 1^(weight w.1)
def claim_1 : Prop :=
  let f : Polynomial (ZMod 4) := Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + Polynomial.X + 3
  let C := codewords 1 7 (generated 1 7 (1) (f+2*f))
  weightEnum C = MvPolynomial.X 0^16 + 112 * MvPolynomial.X 0^2 * MvPolynomial.X 1^6 + 30 * MvPolynomial.X 0^8 * MvPolynomial.X 1^8 + 112 * MvPolynomial.X 0^2 * MvPolynomial.X 1^10 + MvPolynomial.X 1^16

end Audit.A2504s10
