import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s9

open CategoryTheory

structure StrictFullSubcat (A : Type) [Category.{0} A] where
  mem : A → Prop
  iso_closed : ∀ {a b : A}, Nonempty (a ≅ b) → mem a → mem b

def IsShortExact {A : Type} [Category.{0} A] [Abelian A]
    {x a y : A} (f : x ⟶ a) (g : a ⟶ y) : Prop :=
  Mono f ∧ Epi g ∧ f ≫ g = 0 ∧
    ∀ {z : A} (h : z ⟶ a), h ≫ g = 0 → ∃ k : z ⟶ x, k ≫ f = h

def IsTorsionPair {A : Type} [Category.{0} A] [Abelian A]
    (X Y : StrictFullSubcat A) : Prop :=
  (∀ {x y : A}, X.mem x → Y.mem y → ∀ f : x ⟶ y, f = 0) ∧
  (∀ a : A, ∃ (x y : A) (f : x ⟶ a) (g : a ⟶ y),
    X.mem x ∧ Y.mem y ∧ IsShortExact f g)

structure TTFTriple (A : Type) [Category.{0} A] [Abelian A] where
  X : StrictFullSubcat A
  Y : StrictFullSubcat A
  Z : StrictFullSubcat A
  xy_torsion : IsTorsionPair X Y
  yz_torsion : IsTorsionPair Y Z

structure Recollement (A : Type) [Category.{0} A] [Abelian A] where
  B : Type
  [catB : Category.{0} B]
  [abB : Abelian B]
  C : Type
  [catC : Category.{0} C]
  [abC : Abelian C]
  i_upper_star : A ⥤ B
  i_star : B ⥤ A
  i_bang : A ⥤ B
  j_bang : C ⥤ A
  j_star : A ⥤ C
  j_lower_star : C ⥤ A
  i_upper_star_add : ∀ {X Y : A} (f g : X ⟶ Y), i_upper_star.map (f + g) = i_upper_star.map f + i_upper_star.map g
  i_star_add : ∀ {X Y : B} (f g : X ⟶ Y), i_star.map (f + g) = i_star.map f + i_star.map g
  i_bang_add : ∀ {X Y : A} (f g : X ⟶ Y), i_bang.map (f + g) = i_bang.map f + i_bang.map g
  j_bang_add : ∀ {X Y : C} (f g : X ⟶ Y), j_bang.map (f + g) = j_bang.map f + j_bang.map g
  j_star_add : ∀ {X Y : A} (f g : X ⟶ Y), j_star.map (f + g) = j_star.map f + j_star.map g
  j_lower_star_add : ∀ {X Y : C} (f g : X ⟶ Y), j_lower_star.map (f + g) = j_lower_star.map f + j_lower_star.map g
  adj_j1 : Nonempty (j_bang ⊣ j_star)
  adj_j2 : Nonempty (j_star ⊣ j_lower_star)
  adj_i1 : Nonempty (i_upper_star ⊣ i_star)
  adj_i2 : Nonempty (i_star ⊣ i_bang)
  ff_i_star : ∀ (X Y : B), Function.Bijective (fun f : X ⟶ Y => i_star.map f)
  ff_j_bang : ∀ (X Y : C), Function.Bijective (fun f : X ⟶ Y => j_bang.map f)
  ff_j_lower_star : ∀ (X Y : C), Function.Bijective (fun f : X ⟶ Y => j_lower_star.map f)
  im_eq_ker : ∀ (a : A), (∃ (b : B), Nonempty (i_star.obj b ≅ a)) ↔ 𝟙 (j_star.obj a) = 0

def RecollementEquivAux {A : Type} [Category.{0} A]
    {C1 C2 : Type} [Category.{0} C1] [Category.{0} C2]
    (j1 : A ⥤ C1) (j2 : A ⥤ C2) : Prop :=
  ∃ (Φ : A ≌ A) (Θ : C1 ≌ C2),
    Nonempty (j1 ⋙ Θ.functor ≅ Φ.functor ⋙ j2)

def RecollementEquiv (A : Type) [Category.{0} A] [Abelian A]
    (r1 r2 : Recollement A) : Prop :=
  @RecollementEquivAux A _ r1.C r2.C r1.catC r2.catC r1.j_star r2.j_star

def claim_1 : Prop :=
  ∀ (A : Type) [Category.{0} A] [Abelian A]
    [EnoughProjectives A] [EnoughInjectives A],
    Nonempty (Quot (RecollementEquiv A) ≃ TTFTriple A)

end Audit.A3543s9
