import Mathlib
import Audit.A3132
import Audit.A3132s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3132s11

open Audit.A3132 Audit.A3132s11 Finset

private theorem orbits (d n : ℕ) :
    Nat.card (Quotient (doubleCosetSetoid (Equiv.Perm (Fin d × Fin n))
      (diagEmbed d n).range (diagEmbed d n).range)) = zdNoncol d n := by
  let e : (Fin d × Fin n) ≃ Fin (d*n) := finProdFinEquiv
  have diag (g : Equiv.Perm (Fin n)) :
      e.permCongr (diagEmbed d n g) = diagEmb d n g := rfl
  apply Nat.card_congr
  apply Quotient.congr e.permCongr
  intro a b
  constructor
  · rintro ⟨x,⟨u,rfl⟩,y,⟨v,rfl⟩,rfl⟩
    refine ⟨u,v,?_⟩
    rw [Equiv.permCongr_mul,Equiv.permCongr_mul,diag,diag]
  · rintro ⟨u,v,q⟩
    refine ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,?_⟩
    apply e.permCongr.injective
    rw [Equiv.permCongr_mul,Equiv.permCongr_mul,diag,diag]
    exact q

private theorem splitWeight (d n : ℕ) (hd : 2 ≤ d) (p : Nat.Partition n) :
    (1 / (symmPart p : ℚ) ^ 2) *
        ((∏ i ∈ Icc 1 n, i ^ (d * cntPart p i) * (d * cntPart p i).factorial : ℕ) : ℚ) =
      ∏ i ∈ Icc 1 n, ((i : ℚ) ^ ((d-2) * cntPart p i) *
        ((d * cntPart p i).factorial : ℚ) / ((cntPart p i).factorial : ℚ)^2) := by
  rw [symmPart,Nat.cast_prod,Nat.cast_prod,← Finset.prod_pow,one_div,← div_eq_inv_mul,
    ← Finset.prod_div_distrib]
  apply prod_congr rfl
  intro i hi
  have pos : 0 < i := (mem_Icc.mp hi).1
  have nz : (i : ℚ) ≠ 0 := by positivity
  have ne : ((cntPart p i).factorial : ℚ) ≠ 0 := by positivity
  have ex : d * cntPart p i = (d-2) * cntPart p i + cntPart p i * 2 := by
    rw [mul_comm (cntPart p i),← add_mul,Nat.sub_add_cancel hd]
  simp only [Nat.cast_mul,Nat.cast_pow,mul_pow]
  rw [pow_mul (i:ℚ) (cntPart p i) 2 |>.symm, show (i:ℚ)^(d*cntPart p i) =
      (i:ℚ)^((d-2)*cntPart p i) * (i:ℚ)^(cntPart p i*2) by rw [← pow_add,ex]]
  field_simp

theorem solution : Audit.A3132.claim_11 ↔ Audit.A3132s11.claim_1 := by
  constructor
  · intro h d n N hd _
    have e := h d n hd
    rw [orbits] at e
    refine ⟨?_,e⟩
    simp_rw [splitWeight d n hd]
    exact e
  · intro h d n hd
    rw [orbits]
    exact (h d n (n+1) hd (Nat.lt_succ_self n)).2

end Sub.S3132s11
