import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s14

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

noncomputable def cyclotomicClass {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (α : Fˣ) (N i : ℕ) : Finset F :=
  Finset.univ.filter (fun x : F => ∃ u : Fˣ, (u : F) = x ∧
    ∃ w ∈ Subgroup.zpowers (α^N), u = α^i*w)

noncomputable def period {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (α : Fˣ) (N i : ℕ) : ℂ :=
  ∑ x ∈ cyclotomicClass α N i, canonical F x

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (p s m N : ℕ), p.Prime → 0 < s → 0 < m → 1 < N → N ∣ (p^s)^m-1 →
    ∀ (K F : Type) [Field K] [Fintype K] [DecidableEq K]
      [Field F] [Fintype F] [DecidableEq F] [Algebra K F],
      Fintype.card K = p^s → Fintype.card F = (p^s)^m →
      ∀ α : Fˣ, (∀ u : Fˣ, u ∈ Subgroup.zpowers α) →
      let q := p^s
      let r := q^m
      let level := Nat.gcd ((r-1)/(q-1)) N
      ∀ i < level,
        ‖period α level i + 1/(level:ℂ)‖ ≤
          (⌊((level-1:ℕ):ℝ)*Real.sqrt (r:ℝ)/(level:ℝ)⌋ : ℝ) ∧
        ∃ z : ℤ, period α level i = (z:ℂ) ∧ (level:ℤ)*z+1 ≡ 0 [ZMOD (q:ℤ)]

end Audit.A3443s14
