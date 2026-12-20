import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s3

open scoped BigOperators

abbrev CharGroup (G : Type) [AddCommGroup G] := Additive (AddChar G Circle)
def atChar {G : Type} [AddCommGroup G] (c : CharGroup G) (x : G) : ℂ := ((Additive.toMul c x : Circle):ℂ)
noncomputable def scalarChar (F A : Type) [Field F] [AddCommGroup A] [Module F A] (a : F) (c : CharGroup A) : CharGroup A :=
  Additive.ofMul
    { toFun := fun x => Additive.toMul c (a • x)
      map_zero_eq_one' := by rw [smul_zero, AddChar.map_zero_eq_one]
      map_add_eq_mul' := fun x y => by rw [smul_add, AddChar.map_add_eq_mul] }
noncomputable def characterModule (F A : Type) [Field F] [AddCommGroup A] [Module F A] : Module F (CharGroup A) where
  smul := scalarChar F A
  one_smul := fun c => by
    apply Additive.toMul.injective
    ext x
    change ((Additive.toMul c ((1:F) • x):Circle):ℂ) = ((Additive.toMul c x:Circle):ℂ)
    rw [one_smul]
  mul_smul := fun a b c => by
    apply Additive.toMul.injective
    ext x
    change ((Additive.toMul c ((a*b) • x):Circle):ℂ) = ((Additive.toMul c (b • (a • x)):Circle):ℂ)
    rw [mul_comm a b,mul_smul]
  smul_zero := fun a => by
    apply Additive.toMul.injective
    ext x
    rfl
  smul_add := fun a c d => by
    apply Additive.toMul.injective
    ext x
    rfl
  add_smul := fun a b c => by
    apply Additive.toMul.injective
    ext x
    change ((Additive.toMul c ((a+b) • x):Circle):ℂ) = ((Additive.toMul c (a • x)*Additive.toMul c (b • x):Circle):ℂ)
    rw [add_smul,AddChar.map_add_eq_mul]
  zero_smul := fun c => by
    apply Additive.toMul.injective
    ext x
    change ((Additive.toMul c ((0:F) • x):Circle):ℂ) = ((Additive.toMul (0:CharGroup A) x:Circle):ℂ)
    rw [zero_smul, AddChar.map_zero_eq_one]
    rfl
def bohr {A : Type} [AddCommGroup A] (Γ : Set (CharGroup A)) : Set A := {x | ∀ c ∈ Γ, atChar c x=1}
def freq {A : Type} [AddCommGroup A] (B : Set A) : Set (CharGroup A) := {c | ∀ x ∈ B, atChar c x=1}
def claim_1 : Prop := ∀ (q n : ℕ), Odd q → IsPrimePow q → 1 ≤ n →
  ∀ (F : Type) [Field F] [Fintype F], Fintype.card F=q →
  ∀ (p : Polynomial F), Irreducible p → p.natDegree=n →
  let A := Polynomial F ⧸ Ideal.span {p}
  letI : Module F (CharGroup A) := characterModule F A
  (∀ Γ : Set (CharGroup A), ∃ B : Submodule F A, (B:Set A)=bohr Γ) ∧
  (∀ B : Submodule F A, ∃ Γ, (B:Set A)=bohr Γ) ∧
  (∀ Γ : Set (CharGroup A), ∃ W : Submodule F (CharGroup A), (W:Set (CharGroup A)) = freq (bohr Γ) ∧
    (Nat.card (bohr Γ):ℝ) = (q:ℝ)^(-(Module.finrank F W:ℤ)) * ((q:ℝ)^n))

end Audit.A3491s3
