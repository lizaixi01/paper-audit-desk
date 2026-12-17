import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s15

open CategoryTheory

universe u v u₁ v₁ u₂ v₂ u' v' u₁' v₁' u₂' v₂'

def inJacobsonRadical {A : Type u} [Ring A] (x : A) : Prop :=
  ∀ y : A, IsUnit (1 - y * x)

def isNilpotentJacobson (A : Type u) [Ring A] : Prop :=
  ∃ n : ℕ, ∀ l : List A, l.length = n → (∀ x ∈ l, inJacobsonRadical x) → l.prod = 0

def isSemisimpleRing (R : Type u) [Ring R] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M] (N : Submodule Rᵐᵒᵖ M),
    ∃ K : Submodule Rᵐᵒᵖ M, N ⊓ K = ⊥ ∧ N ⊔ K = ⊤

def isSemiprimary (A : Type u) [Ring A] : Prop :=
  isNilpotentJacobson A ∧
  ∃ (Q : Type u) (_ : Ring Q) (π : A →+* Q),
    Function.Surjective π ∧ (∀ x : A, π x = 0 ↔ inJacobsonRadical x) ∧ isSemisimpleRing Q

structure Recollement
    (B : Type u₁) [Category.{v₁, u₁} B] [Abelian B]
    (A : Type u) [Category.{v, u} A] [Abelian A]
    (C : Type u₂) [Category.{v₂, u₂} C] [Abelian C] where
  i_star : B ⥤ A
  i_upper_star : A ⥤ B
  i_shriek : A ⥤ B
  j_upper_star : A ⥤ C
  j_shriek : C ⥤ A
  j_star : C ⥤ A
  i_star_additive : i_star.Additive
  i_upper_star_additive : i_upper_star.Additive
  i_shriek_additive : i_shriek.Additive
  j_upper_star_additive : j_upper_star.Additive
  j_shriek_additive : j_shriek.Additive
  j_star_additive : j_star.Additive
  adj_j_shriek : j_shriek ⊣ j_upper_star
  adj_j_star : j_upper_star ⊣ j_star
  adj_i_upper_star : i_upper_star ⊣ i_star
  adj_i_shriek : i_star ⊣ i_shriek
  i_star_ff : ∀ {X Y : B}, Function.Bijective (fun f : X ⟶ Y => i_star.map f)
  j_shriek_ff : ∀ {X Y : C}, Function.Bijective (fun f : X ⟶ Y => j_shriek.map f)
  j_star_ff : ∀ {X Y : C}, Function.Bijective (fun f : X ⟶ Y => j_star.map f)
  image_eq_ker : ∀ X : A, (∃ Y : B, Nonempty (i_star.obj Y ≅ X)) ↔ Limits.IsZero (j_upper_star.obj X)

def RecollementEquiv
    {B : Type u₁} [Category.{v₁, u₁} B] [Abelian B]
    {A : Type u} [Category.{v, u} A] [Abelian A]
    {C : Type u₂} [Category.{v₂, u₂} C] [Abelian C]
    {B' : Type u₁'} [Category.{v₁', u₁'} B'] [Abelian B']
    {A' : Type u'} [Category.{v', u'} A'] [Abelian A']
    {C' : Type u₂'} [Category.{v₂', u₂'} C'] [Abelian C']
    (R : Recollement B A C) (R' : Recollement B' A' C') : Prop :=
  ∃ (Φ : A ≌ A') (Θ : C ≌ C'),
    Nonempty (R.j_upper_star ⋙ Θ.functor ≅ Φ.functor ⋙ R'.j_upper_star)

def IsQuotientByIdempotent (A : Type u) [Ring A] (e : A) (Q : Type u) [Ring Q] (π : A →+* Q) : Prop :=
  Function.Surjective π ∧ π e = 0 ∧
  ∀ (S : Type u) [Ring S] (f : A →+* S), f e = 0 → ∃ g : Q →+* S, ∀ a : A, g (π a) = f a

def IsCornerRing (A : Type u) [Ring A] (e : A) (R : Type u) [Ring R] (ι : R → A) : Prop :=
  Function.Injective ι ∧ ι 1 = e ∧ ι 0 = 0 ∧
  (∀ x y : R, ι (x + y) = ι x + ι y) ∧
  (∀ x y : R, ι (x * y) = ι x * ι y) ∧
  (∀ a : A, (∃ r : R, ι r = a) ↔ (e * a = a ∧ a * e = a))

def IsInducedByIdempotent
    {B : Type u₁} [Category.{v₁, u₁} B] [Abelian B]
    {A : Type u} [Ring A]
    {C : Type u₂} [Category.{v₂, u₂} C] [Abelian C]
    (R : Recollement B (ModuleCat.{u, u} Aᵐᵒᵖ) C) (e : A) : Prop :=
  e * e = e ∧
  ∃ (Q : Type u) (_ : Ring Q) (π : A →+* Q) (R_e : Type u) (_ : Ring R_e) (ι : R_e → A)
    (R' : Recollement (ModuleCat.{u, u} Qᵐᵒᵖ) (ModuleCat.{u, u} Aᵐᵒᵖ) (ModuleCat.{u, u} R_eᵐᵒᵖ)),
    IsQuotientByIdempotent A e Q π ∧
    IsCornerRing A e R_e ι ∧
    (∃ (α : ∀ M : ModuleCat.{u, u} Qᵐᵒᵖ, M → R'.i_star.obj M),
      (∀ (M : ModuleCat.{u, u} Qᵐᵒᵖ) (x y : M), α M (x + y) = α M x + α M y) ∧
      (∀ (M : ModuleCat.{u, u} Qᵐᵒᵖ), Function.Bijective (α M)) ∧
      (∀ (M : ModuleCat.{u, u} Qᵐᵒᵖ) (m : M) (a : A),
        α M (MulOpposite.op (π a) • m) = MulOpposite.op a • α M m) ∧
      (∀ {M N : ModuleCat.{u, u} Qᵐᵒᵖ} (f : M ⟶ N) (m : M),
        α N (f.hom m) = (R'.i_star.map f).hom (α M m))) ∧
    (∃ (β : ∀ M : ModuleCat.{u, u} Aᵐᵒᵖ, R'.j_upper_star.obj M → M),
      (∀ (M : ModuleCat.{u, u} Aᵐᵒᵖ) (x y : R'.j_upper_star.obj M), β M (x + y) = β M x + β M y) ∧
      (∀ (M : ModuleCat.{u, u} Aᵐᵒᵖ), Function.Injective (β M)) ∧
      (∀ (M : ModuleCat.{u, u} Aᵐᵒᵖ) (m : M),
        (∃ x : R'.j_upper_star.obj M, β M x = m) ↔ MulOpposite.op e • m = m) ∧
      (∀ (M : ModuleCat.{u, u} Aᵐᵒᵖ) (x : R'.j_upper_star.obj M) (r : R_e),
        β M (MulOpposite.op r • x) = MulOpposite.op (ι r) • β M x) ∧
      (∀ {M N : ModuleCat.{u, u} Aᵐᵒᵖ} (f : M ⟶ N) (x : R'.j_upper_star.obj M),
        β N ((R'.j_upper_star.map f).hom x) = f.hom (β M x))) ∧
    RecollementEquiv R R'

def IsRecollementByModuleCategories
    {B : Type u₁} [Category.{v₁, u₁} B] [Abelian B]
    {A : Type u} [Ring A]
    {C : Type u₂} [Category.{v₂, u₂} C] [Abelian C]
    (R : Recollement B (ModuleCat.{u, u} Aᵐᵒᵖ) C) : Prop :=
  ∃ (R₁ : Type u) (_ : Ring R₁) (R₂ : Type u) (_ : Ring R₂) (R₃ : Type u) (_ : Ring R₃)
    (R' : Recollement (ModuleCat.{u, u} R₁ᵐᵒᵖ) (ModuleCat.{u, u} R₂ᵐᵒᵖ) (ModuleCat.{u, u} R₃ᵐᵒᵖ)),
    RecollementEquiv R R'

def claim_1 : Prop :=
  ∀ (A : Type u) [Ring A], isSemiprimary A →
    ∀ (B : Type u₁) [Category.{v₁, u₁} B] [Abelian B]
      (C : Type u₂) [Category.{v₂, u₂} C] [Abelian C]
      (R : Recollement B (ModuleCat.{u, u} Aᵐᵒᵖ) C),
      (∃ e : A, IsInducedByIdempotent R e) ∧ IsRecollementByModuleCategories R

end Audit.A3543s15
