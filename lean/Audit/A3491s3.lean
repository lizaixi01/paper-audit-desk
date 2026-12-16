import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s3

abbrev AN (F : Type*) [Field F] (p : Polynomial F) :=
  Polynomial F ⧸ Ideal.span ({p} : Set (Polynomial F))

abbrev DualAN (F : Type*) [Field F] (p : Polynomial F) :=
  Additive (AddChar (AN F p) ℂ)

noncomputable instance (F : Type*) [Field F] (p : Polynomial F) :
    AddCommGroup (DualAN F p) where
  neg γ := Additive.ofMul
    { toFun := fun x => (Additive.toMul γ) (-x)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by
        rw [neg_add, AddChar.map_add_eq_mul] }
  zsmul := zsmulRec
  neg_add_cancel γ := by
    apply Additive.toMul.injective
    ext x
    change (Additive.toMul γ) (-x) * (Additive.toMul γ) x = 1
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

noncomputable instance (F : Type*) [Field F] (p : Polynomial F) :
    Module F (DualAN F p) where
  smul c γ := Additive.ofMul
    { toFun := fun x => (Additive.toMul γ) (c • x)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by
        rw [smul_add, AddChar.map_add_eq_mul] }
  one_smul γ := by
    apply Additive.toMul.injective
    ext x
    change (Additive.toMul γ) ((1 : F) • x) = (Additive.toMul γ) x
    rw [one_smul]
  mul_smul a b γ := by
    apply Additive.toMul.injective
    ext x
    change (Additive.toMul γ) ((a * b) • x) = (Additive.toMul γ) (b • (a • x))
    rw [mul_comm, mul_smul]
  smul_zero a := by
    apply Additive.toMul.injective
    ext x
    rfl
  smul_add a γ₁ γ₂ := by
    apply Additive.toMul.injective
    ext x
    rfl
  add_smul a b γ := by
    apply Additive.toMul.injective
    ext x
    change (Additive.toMul γ) ((a + b) • x) = (Additive.toMul γ) (a • x) * (Additive.toMul γ) (b • x)
    rw [add_smul, AddChar.map_add_eq_mul]
  zero_smul γ := by
    apply Additive.toMul.injective
    ext x
    change (Additive.toMul γ) ((0 : F) • x) = 1
    rw [zero_smul, AddChar.map_zero_eq_one]

def bohrSpace {F : Type*} [Field F] {p : Polynomial F}
    (Γ : Set (DualAN F p)) : Set (AN F p) :=
  {x : AN F p | ∀ γ ∈ Γ, (Additive.toMul γ) x = 1}

def isBohrSpace {F : Type*} [Field F] {p : Polynomial F} (B : Set (AN F p)) : Prop :=
  ∃ Γ : Set (DualAN F p), B = bohrSpace Γ

def freqSet {F : Type*} [Field F] {p : Polynomial F}
    (B : Set (AN F p)) : Set (DualAN F p) :=
  {γ : DualAN F p | ∀ x ∈ B, (Additive.toMul γ) x = 1}

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (p : Polynomial F),
    Odd (Fintype.card F) → Irreducible p →
    (∀ B : Set (AN F p), isBohrSpace B ↔ ∃ S : Submodule F (AN F p), (S : Set (AN F p)) = B) ∧
    (∀ B : Set (AN F p), isBohrSpace B →
      ∃ S : Submodule F (DualAN F p), (S : Set (DualAN F p)) = freqSet B ∧
        (Nat.card B : ℝ) = (Fintype.card F : ℝ) ^ (-(Module.finrank F S : ℤ)) * (Nat.card (AN F p) : ℝ))

end Audit.A3491s3
