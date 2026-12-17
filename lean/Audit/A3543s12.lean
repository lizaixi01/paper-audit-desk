import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s12

open CategoryTheory

def IsShortExact {A : Type 1} [Category.{0, 1} A] [Abelian A]
    {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  Mono f ∧ Epi g ∧ f ≫ g = 0 ∧
    ∀ {W : A} (h : W ⟶ Y), h ≫ g = 0 → ∃ k : W ⟶ X, k ≫ f = h

def IsStrict {A : Type 1} [Category.{0, 1} A] (S : A → Prop) : Prop :=
  ∀ {X Y : A}, Nonempty (X ≅ Y) → S X → S Y

def IsTorsionPair {A : Type 1} [Category.{0, 1} A] [Abelian A]
    (X Y : A → Prop) : Prop :=
  IsStrict X ∧ IsStrict Y ∧
  (∀ (a b : A), X a → Y b → ∀ (f : a ⟶ b), f = 0) ∧
  (∀ (M : A), ∃ (x y : A) (f : x ⟶ M) (g : M ⟶ y),
    X x ∧ Y y ∧ IsShortExact f g)

structure TTFTriple (A : Type 1) [Category.{0, 1} A] [Abelian A] where
  X : A → Prop
  Y : A → Prop
  Z : A → Prop
  xy_torsion : IsTorsionPair X Y
  yz_torsion : IsTorsionPair Y Z

structure Recollement (A : Type 1) [Category.{0, 1} A] [Abelian A] where
  B : Type 1
  [catB : Category.{0, 1} B]
  [abelianB : Abelian B]
  C : Type 1
  [catC : Category.{0, 1} C]
  [abelianC : Abelian C]
  i_upper_star : A ⥤ B
  i_star : B ⥤ A
  i_shriek_upper : A ⥤ B
  j_shriek_lower : C ⥤ A
  j_upper_star : A ⥤ C
  j_star : C ⥤ A
  i_upper_star_add : ∀ {X Y : A} (f g : X ⟶ Y),
    i_upper_star.map (f + g) = i_upper_star.map f + i_upper_star.map g
  i_star_add : ∀ {X Y : B} (f g : X ⟶ Y),
    i_star.map (f + g) = i_star.map f + i_star.map g
  i_shriek_upper_add : ∀ {X Y : A} (f g : X ⟶ Y),
    i_shriek_upper.map (f + g) = i_shriek_upper.map f + i_shriek_upper.map g
  j_shriek_lower_add : ∀ {X Y : C} (f g : X ⟶ Y),
    j_shriek_lower.map (f + g) = j_shriek_lower.map f + j_shriek_lower.map g
  j_upper_star_add : ∀ {X Y : A} (f g : X ⟶ Y),
    j_upper_star.map (f + g) = j_upper_star.map f + j_upper_star.map g
  j_star_add : ∀ {X Y : C} (f g : X ⟶ Y),
    j_star.map (f + g) = j_star.map f + j_star.map g
  adj_j_shriek_lower : Nonempty (j_shriek_lower ⊣ j_upper_star)
  adj_j_star : Nonempty (j_upper_star ⊣ j_star)
  adj_i_upper_star : Nonempty (i_upper_star ⊣ i_star)
  adj_i_shriek_upper : Nonempty (i_star ⊣ i_shriek_upper)
  i_star_ff : ∀ (X Y : B), Function.Bijective (fun (f : X ⟶ Y) => i_star.map f)
  j_shriek_lower_ff : ∀ (X Y : C), Function.Bijective (fun (f : X ⟶ Y) => j_shriek_lower.map f)
  j_star_ff : ∀ (X Y : C), Function.Bijective (fun (f : X ⟶ Y) => j_star.map f)
  image_eq_ker : ∀ (X : A), (∃ Y : B, Nonempty (i_star.obj Y ≅ X)) ↔ 𝟙 (j_upper_star.obj X) = 0

def RecollementEquiv (A : Type 1) [Category.{0, 1} A] [Abelian A]
    (R₁ R₂ : Recollement A) : Prop :=
  let _inst₁ : Category.{0, 1} R₁.C := R₁.catC
  let _inst₂ : Category.{0, 1} R₂.C := R₂.catC
  ∃ (Φ : A ≌ A) (Θ : R₁.C ≌ R₂.C),
    Nonempty (R₁.j_upper_star ⋙ Θ.functor ≅ Φ.functor ⋙ R₂.j_upper_star)

structure TwoSidedIdeal' (A : Type) [Ring A] where
  carrier : Set A
  zero_mem' : (0 : A) ∈ carrier
  add_mem' : ∀ {a b : A}, a ∈ carrier → b ∈ carrier → a + b ∈ carrier
  neg_mem' : ∀ {a : A}, a ∈ carrier → -a ∈ carrier
  mul_mem_left' : ∀ (r : A) {x : A}, x ∈ carrier → r * x ∈ carrier
  mul_mem_right' : ∀ {x : A} (r : A), x ∈ carrier → x * r ∈ carrier

def IsIdempotentIdeal {A : Type} [Ring A] (I : TwoSidedIdeal' A) : Prop :=
  ∀ x ∈ I.carrier,
    x ∈ AddSubgroup.closure { z : A | ∃ a ∈ I.carrier, ∃ b ∈ I.carrier, z = a * b }

structure IdempotentIdeal (A : Type) [Ring A] where
  ideal : TwoSidedIdeal' A
  idempotent : IsIdempotentIdeal ideal

def claim_1 : Prop :=
  ∀ (A : Type) [Ring A],
    Nonempty (Quot (RecollementEquiv (ModuleCat.{0, 0} (MulOpposite A))) ≃
      TTFTriple (ModuleCat.{0, 0} (MulOpposite A))) ∧
    Nonempty (TTFTriple (ModuleCat.{0, 0} (MulOpposite A)) ≃ IdempotentIdeal A)

end Audit.A3543s12
