import Mathlib
import Audit.A1759

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8118

open Audit.A1759 Finset

open Matrix
open scoped Kronecker

theorem prove_claim_1 : Audit.A1759.claim_1 := by
  intro n m a h b k _ _ H K diagA diagB
  obtain ⟨d,A⟩ := diagA
  obtain ⟨e,B⟩ := diagB
  refine ⟨⟨?_,?_⟩,⟨fun p => d p.1*e p.2,?_⟩,⟨fun p => d p.1+e p.2,?_⟩⟩
  · rintro ⟨i,j⟩ ⟨u,v⟩
    rw [kronecker_apply,norm_mul,H.1,K.1,one_mul]
  · rw [conjTranspose_kronecker,←mul_kronecker_mul,H.2,K.2,
      natCast_kronecker_natCast,Fintype.card_prod]
  · rw [←mul_kronecker_mul,A,B,mul_kronecker_mul,diagonal_kronecker_diagonal]
  · rw [add_mul,←mul_kronecker_mul,←mul_kronecker_mul,A,B,one_mul,one_mul]
    have first : (h*diagonal d) ⊗ₖ k =
        (h ⊗ₖ k)*diagonal (fun p => d p.1) := by
      rw [←Matrix.mul_one k,mul_kronecker_mul]
      simp only [Matrix.mul_one]
      rw [←diagonal_one,diagonal_kronecker_diagonal]
      simp
    have second : h ⊗ₖ (k*diagonal e) =
        (h ⊗ₖ k)*diagonal (fun p => e p.2) := by
      rw [←Matrix.mul_one h,mul_kronecker_mul]
      simp only [Matrix.mul_one]
      rw [←diagonal_one,diagonal_kronecker_diagonal]
      simp
    rw [first,second,←Matrix.mul_add,←diagonal_add]

end Sub.S8118
