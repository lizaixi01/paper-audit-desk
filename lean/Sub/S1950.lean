import Mathlib
import Audit.A1634

set_option autoImplicit false

namespace Sub.S1950

theorem solution : ¬ Audit.A1634.claim_8 := by
  intro h
  have hcop : Nat.Coprime 7 (2 ^ 3) := by decide
  have hfact : (7 - 1).factorization 2 = 1 := by
    have hp2 : Nat.Prime 2 := by norm_num
    have hp3 : Nat.Prime 3 := by norm_num
    have h6 : (7 - 1) = 2 * 3 := rfl
    rw [h6, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization hp2, Nat.Prime.factorization hp3]
    simp
  have hspec := h 7 3 7 1 (by norm_num) (⟨3, by norm_num⟩) (by norm_num) (by norm_num)
    (by norm_num) (⟨1, by norm_num⟩) (by decide) 3 (by norm_num) hcop
  have hlt : (7 - 1).factorization 2 < 3 := by rw [hfact]; norm_num
  have hord := hspec.2 hlt
  rw [hfact] at hord
  have hsq : ((ZMod.unitOfCoprime 7 hcop : ZMod (2 ^ 3))) ^ 2 = 1 := by
    rw [ZMod.coe_unitOfCoprime]
    decide
  have hu2 : (ZMod.unitOfCoprime 7 hcop) ^ 2 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact hsq
  have hdvd : orderOf (ZMod.unitOfCoprime 7 hcop) ∣ 2 :=
    orderOf_dvd_iff_pow_eq_one.mpr hu2
  rw [hord] at hdvd
  norm_num at hdvd

end Sub.S1950
