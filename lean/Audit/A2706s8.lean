import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2706s8

def singerCycle (F E : Type) [Field F] [Field E] [Algebra F E]
    (α : E) (hα : α ≠ 0) : E ≃ₗ[F] E where
  toFun x := α * x
  invFun x := α⁻¹ * x
  left_inv x := by simp [← mul_assoc, inv_mul_cancel₀ hα]
  right_inv x := by simp [← mul_assoc, mul_inv_cancel₀ hα]
  map_add' x y := mul_add α x y
  map_smul' c x := by simp [Algebra.smul_def, mul_left_comm]

def singerSubgroup (F E : Type) [Field F] [Field E] [Algebra F E]
    (α : E) (hα : α ≠ 0) : Subgroup (E ≃ₗ[F] E) :=
  Subgroup.zpowers (singerCycle F E α hα)

noncomputable def rho (n q M x : ℕ) : ℕ :=
  sInf { r : ℕ | ∃ i : ℕ, i < n ∧ r = (x * q ^ i) % M }

noncomputable def invN (F E : Type) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (n : ℕ) (α : E) (X : Submodule F E) : Set ℕ :=
  { r : ℕ | ∃ u ∈ X, ∃ v ∈ X, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧
    ∃ x y : ℕ, x < Fintype.card E - 1 ∧ y < Fintype.card E - 1 ∧
      α ^ x = u ∧ α ^ y = v ∧
      r = rho n (Fintype.card F) (Fintype.card E - 1)
        ((x + (Fintype.card E - 1) - y) % (Fintype.card E - 1)) }

def claim_1 : Prop :=
  ∀ (F E : Type) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (n k : ℕ) (hdim : Module.finrank F E = n)
    (α : E) (hα : IsPrimitiveRoot α (Fintype.card E - 1))
    (X Y : Submodule F E)
    (hX : Module.finrank F X = k) (hY : Module.finrank F Y = k)
    (horb : ∃ g : E ≃ₗ[F] E,
      (∀ h : E ≃ₗ[F] E,
        h ∈ singerSubgroup F E α
          (by
            intro h0
            have hp := hα.pow_eq_one
            rw [h0, zero_pow (Nat.sub_ne_zero_of_lt (Fintype.one_lt_card : 1 < Fintype.card E))] at hp
            exact zero_ne_one hp) ↔
        g * h * g⁻¹ ∈ singerSubgroup F E α
          (by
            intro h0
            have hp := hα.pow_eq_one
            rw [h0, zero_pow (Nat.sub_ne_zero_of_lt (Fintype.one_lt_card : 1 < Fintype.card E))] at hp
            exact zero_ne_one hp)) ∧
      X.map g.toLinearMap = Y),
    invN F E n α X = invN F E n α Y

end Audit.A2706s8
