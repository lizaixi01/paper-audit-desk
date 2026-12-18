import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s1

open scoped BigOperators Classical

noncomputable def canonical (F : Type) [Field F] [Fintype F] : AddChar F ℂ :=
  let p := ringChar F
  letI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  (AddChar.zmodChar p (by
    rw [← Complex.exp_nat_mul]
    have hn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [mul_comm (p:ℂ), div_mul_cancel₀ _ hn, Complex.exp_two_pi_mul_I] :
      (Complex.exp (2*Real.pi*Complex.I/(p:ℂ)))^p = 1)).compAddMonoidHom
    (Algebra.trace (ZMod p) F).toAddMonoidHom

noncomputable def quadratic {F : Type} [Field F] [Fintype F] [DecidableEq F] : MulChar F ℂ :=
  (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

noncomputable def canonicalGaussian {F : Type} [Field F] [Fintype F] [DecidableEq F] : ℂ :=
  gaussSum (quadratic (F:=F)) (canonical F)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (p s : ℕ), p.Prime → 0 < s →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = p^s → Odd (p^s) →
      ∀ χ : AddChar F ℂ, χ ≠ 1 →
      ∀ a b c : F, a ≠ 0 →
        (∑ x : F, χ (a*x^2+b*x+c)) =
          χ (c-b^2*(4*a)⁻¹) * quadratic (F := F) a * canonicalGaussian (F := F)

end Audit.A3443s1
