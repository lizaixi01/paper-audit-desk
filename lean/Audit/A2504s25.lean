import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2504s25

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
noncomputable def generatedTwo (r s : ℕ) (a b c d : Polynomial (ZMod 4)) :=
  Submodule.span (Polynomial (ZMod 4)) {word r s a b,word r s c d}
def dot {r s : ℕ} (x y : (Fin r → ZMod 4) × (Fin s → ZMod 4)) : ZMod 4 :=
  (∑ i : Fin r, x.1 i*y.1 i) + ∑ j : Fin s, x.2 j*y.2 j
def claim_1 : Prop :=
  let C := codewords 3 9 (generatedTwo 3 9 (Polynomial.X^2+Polynomial.X+1) 0 (Polynomial.X+1) (Polynomial.X^6+Polynomial.X^3+1))
  let D := codewords 3 9 (generated 3 9 (Polynomial.X^2-1) (Polynomial.X-1))
  ∀ w : (Fin 3 → ZMod 4) × (Fin 9 → ZMod 4), w ∈ D ↔ ∀ z ∈ C, dot z w = 0

end Audit.A2504s25
