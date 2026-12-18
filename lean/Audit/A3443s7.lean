import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s7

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
  ∀ (p s m n N : ℕ), p.Prime → 0 < s → 0 < m → 1 < n → 1 < N →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = (p^s)^m →
      (p^s)^m - 1 = n*N →
      ∀ α : Fˣ, (∀ u : Fˣ, u ∈ Subgroup.zpowers α) →
        (∀ k < N,
          let theta : ℂ := if (Even n ∧ k = 0) ∨ (Odd n ∧ 2*k = N) then 1 else 0
          (theta = 1 ↔ (-1:F) ∈ cyclotomicClass α N k) ∧
          ∑ i ∈ Finset.range N, period α N i * period α N (i+k) =
            ((p^s)^m : ℂ)*theta-(n:ℂ)) ∧
        ∑ i ∈ Finset.range N, period α N i = -1

end Audit.A3443s7
