import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s5

open CategoryTheory
open CategoryTheory.Limits

universe v u u₁ u₂ v₁ v₂

structure RightMonoidalCat (M : Type u) [Category.{v} M] where
  star : (M × M) ⥤ M
  unit : M
  gamma : ∀ L M' N : M, star.obj (L, star.obj (M', N)) ⟶ star.obj (star.obj (L, M'), N)
  eta : ∀ N : M, N ⟶ star.obj (unit, N)
  eps : ∀ L : M, star.obj (L, unit) ⟶ L
  nat_gamma : ∀ {L L' M' M'' N N' : M} (f : L ⟶ L') (g : M' ⟶ M'') (h : N ⟶ N'),
    star.map ((f, star.map ((g, h) : (M', N) ⟶ (M'', N'))) :
      (L, star.obj (M', N)) ⟶ (L', star.obj (M'', N'))) ≫ gamma L' M'' N' =
    gamma L M' N ≫ star.map ((star.map ((f, g) : (L, M') ⟶ (L', M'')), h) :
      (star.obj (L, M'), N) ⟶ (star.obj (L', M''), N'))
  nat_eta : ∀ {N N' : M} (f : N ⟶ N'),
    f ≫ eta N' = eta N ≫ star.map ((𝟙 unit, f) : (unit, N) ⟶ (unit, N'))
  nat_eps : ∀ {L L' : M} (f : L ⟶ L'),
    eps L ≫ f = star.map ((f, 𝟙 unit) : (L, unit) ⟶ (L', unit)) ≫ eps L'
  smc1 : ∀ K L M' N : M,
    star.map ((𝟙 K, gamma L M' N) :
      (K, star.obj (L, star.obj (M', N))) ⟶ (K, star.obj (star.obj (L, M'), N))) ≫
    gamma K (star.obj (L, M')) N ≫
    star.map ((gamma K L M', 𝟙 N) :
      (star.obj (K, star.obj (L, M')), N) ⟶ (star.obj (star.obj (K, L), M'), N)) =
    gamma K L (star.obj (M', N)) ≫
    gamma (star.obj (K, L)) M' N
  smc2 : ∀ M' N : M,
    eta (star.obj (M', N)) ≫ gamma unit M' N =
    star.map ((eta M', 𝟙 N) : (M', N) ⟶ (star.obj (unit, M'), N))
  smc3 : ∀ M' N : M,
    gamma M' N unit ≫ eps (star.obj (M', N)) =
    star.map ((𝟙 M', eps N) : (M', star.obj (N, unit)) ⟶ (M', N))
  smc4 : ∀ M' N : M,
    star.map ((𝟙 M', eta N) : (M', N) ⟶ (M', star.obj (unit, N))) ≫
    gamma M' unit N ≫
    star.map ((eps M', 𝟙 N) : (star.obj (M', unit), N) ⟶ (M', N)) =
    𝟙 (star.obj (M', N))
  smc5 : eta unit ≫ eps unit = 𝟙 unit

structure IsRightMonoidalFunctor
    {M : Type u₁} [Category.{v₁} M] (SM : RightMonoidalCat M)
    {N : Type u₂} [Category.{v₂} N] (SN : RightMonoidalCat N)
    (F : M ⥤ N)
    (F₀ : SN.unit ⟶ F.obj SM.unit)
    (F₂ : ∀ X Y : M, SN.star.obj (F.obj X, F.obj Y) ⟶ F.obj (SM.star.obj (X, Y))) : Prop where
  nat_F₂ : ∀ {X X' Y Y' : M} (f : X ⟶ X') (g : Y ⟶ Y'),
    SN.star.map ((F.map f, F.map g) : (F.obj X, F.obj Y) ⟶ (F.obj X', F.obj Y')) ≫ F₂ X' Y' =
      F₂ X Y ≫ F.map (SM.star.map ((f, g) : (X, Y) ⟶ (X', Y')))
  smf1 : ∀ X Y Z : M,
    SN.star.map ((𝟙 (F.obj X), F₂ Y Z) :
      (F.obj X, SN.star.obj (F.obj Y, F.obj Z)) ⟶ (F.obj X, F.obj (SM.star.obj (Y, Z)))) ≫
    F₂ X (SM.star.obj (Y, Z)) ≫
    F.map (SM.gamma X Y Z) =
    SN.gamma (F.obj X) (F.obj Y) (F.obj Z) ≫
    SN.star.map ((F₂ X Y, 𝟙 (F.obj Z)) :
      (SN.star.obj (F.obj X, F.obj Y), F.obj Z) ⟶ (F.obj (SM.star.obj (X, Y)), F.obj Z)) ≫
    F₂ (SM.star.obj (X, Y)) Z
  smf2 : ∀ X : M,
    SN.eta (F.obj X) ≫
    SN.star.map ((F₀, 𝟙 (F.obj X)) :
      (SN.unit, F.obj X) ⟶ (F.obj SM.unit, F.obj X)) ≫
    F₂ SM.unit X =
    F.map (SM.eta X)
  smf3 : ∀ X : M,
    SN.star.map ((𝟙 (F.obj X), F₀) :
      (F.obj X, SN.unit) ⟶ (F.obj X, F.obj SM.unit)) ≫
    F₂ X SM.unit ≫
    F.map (SM.eps X) =
    SN.eps (F.obj X)

def leftStarFunctor {M : Type u} [Category.{v} M] (S : RightMonoidalCat M) (L : M) : M ⥤ M where
  obj X := S.star.obj (L, X)
  map {X Y} f := S.star.map ((𝟙 L, f) : (L, X) ⟶ (L, Y))
  map_id X := S.star.map_id (L, X)
  map_comp {X Y Z} f g :=
    Eq.trans
      (congrArg (fun x => S.star.map ((x, f ≫ g) : (L, X) ⟶ (L, Z))) (Category.id_comp (𝟙 L)).symm)
      (S.star.map_comp ((𝟙 L, f) : (L, X) ⟶ (L, Y)) ((𝟙 L, g) : (L, Y) ⟶ (L, Z)))

structure EObj {M : Type u} [Category.{v} M] (R : M) where
  obj : M
  act : (R ⟶ R) → (obj ⟶ obj)
  act_id : act (𝟙 R) = 𝟙 obj
  act_comp : ∀ r s : R ⟶ R, act (r ≫ s) = act r ≫ act s

structure EHom {M : Type u} [Category.{v} M] {R : M} (X Y : EObj R) where
  val : X.obj ⟶ Y.obj
  comm : ∀ r : R ⟶ R, X.act r ≫ val = val ≫ Y.act r

def eHomEq {M : Type u} [Category.{v} M] {R : M} {X Y : EObj R}
    {f g : EHom X Y} (h : f.val = g.val) : f = g :=
  match f, g, h with
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

instance eObjCategory {M : Type u} [Category.{v} M] (R : M) : Category.{v, max u v} (EObj R) where
  Hom X Y := EHom X Y
  id X := ⟨𝟙 X.obj, fun r => (Category.comp_id (X.act r)).trans (Category.id_comp (X.act r)).symm⟩
  comp f g := ⟨f.val ≫ g.val, fun r =>
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g.val) (f.comm r)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (f.val ≫ ·) (g.comm r)).trans
            (Category.assoc _ _ _).symm)))⟩
  id_comp f := eHomEq (Category.id_comp f.val)
  comp_id f := eHomEq (Category.comp_id f.val)
  assoc f g h := eHomEq (Category.assoc f.val g.val h.val)

def forgetE {M : Type u} [Category.{v} M] (R : M) : EObj R ⥤ M where
  obj X := X.obj
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

def unitEObj {M : Type u} [Category.{v} M] (R : M) : EObj R where
  obj := R
  act r := r
  act_id := rfl
  act_comp _ _ := rfl

def lambda1 {M : Type u} [Category.{v} M] (S : RightMonoidalCat M)
    (L M' : EObj S.unit) (r : S.unit ⟶ S.unit) :
    S.star.obj (L.obj, M'.obj) ⟶ S.star.obj (L.obj, M'.obj) :=
  S.star.map ((L.act r, 𝟙 M'.obj) : (L.obj, M'.obj) ⟶ (L.obj, M'.obj))

def lambda2 {M : Type u} [Category.{v} M] (S : RightMonoidalCat M)
    (L M' : EObj S.unit) (r : S.unit ⟶ S.unit) :
    S.star.obj (L.obj, M'.obj) ⟶ S.star.obj (L.obj, M'.obj) :=
  S.star.map ((𝟙 L.obj, M'.act r) : (L.obj, M'.obj) ⟶ (L.obj, M'.obj))

def rho1 {M : Type u} [Category.{v} M] (S : RightMonoidalCat M)
    (L M' : EObj S.unit) (r : S.unit ⟶ S.unit) :
    S.star.obj (L.obj, M'.obj) ⟶ S.star.obj (L.obj, M'.obj) :=
  S.star.map ((𝟙 L.obj, S.eta M'.obj) :
    (L.obj, M'.obj) ⟶ (L.obj, S.star.obj (S.unit, M'.obj))) ≫
  S.star.map ((𝟙 L.obj, S.star.map ((r, 𝟙 M'.obj) :
    (S.unit, M'.obj) ⟶ (S.unit, M'.obj))) :
    (L.obj, S.star.obj (S.unit, M'.obj)) ⟶ (L.obj, S.star.obj (S.unit, M'.obj))) ≫
  S.gamma L.obj S.unit M'.obj ≫
  S.star.map ((S.eps L.obj, 𝟙 M'.obj) :
    (S.star.obj (L.obj, S.unit), M'.obj) ⟶ (L.obj, M'.obj))

def claim_1 : Prop :=
  ∀ {M : Type 1} [Category.{0} M] (S : RightMonoidalCat M),
    HasColimits M →
    (∀ L : M, PreservesFiniteColimits (leftStarFunctor S L)) →
    ∀ (Q : EObj S.unit → EObj S.unit → EObj S.unit)
      (q : ∀ L M' : EObj S.unit, S.star.obj (L.obj, M'.obj) ⟶ (Q L M').obj),
      (∀ L M' : EObj S.unit,
        ∃ (c : Cofan (fun _ : S.unit ⟶ S.unit => S.star.obj (L.obj, M'.obj)))
          (hc : IsColimit c)
          (hw : hc.desc (Cofan.mk (S.star.obj (L.obj, M'.obj)) (rho1 S L M')) ≫ q L M' =
            hc.desc (Cofan.mk (S.star.obj (L.obj, M'.obj)) (lambda2 S L M')) ≫ q L M'),
          Nonempty (IsColimit (Cofork.ofπ (q L M') hw))) →
      (∀ L M' : EObj S.unit, ∀ r : S.unit ⟶ S.unit,
        q L M' ≫ (Q L M').act r = lambda1 S L M' r ≫ q L M') →
      ∃! SQ : RightMonoidalCat (EObj S.unit),
        ∃ (hunit : SQ.unit = unitEObj S.unit)
          (hobj : ∀ L M' : EObj S.unit, SQ.star.obj (L, M') = Q L M'),
          IsRightMonoidalFunctor SQ S (forgetE S.unit)
            (eqToHom (congrArg (forgetE S.unit).obj hunit.symm))
            (fun L M' => q L M' ≫ eqToHom (congrArg (forgetE S.unit).obj (hobj L M').symm))

end Audit.A3451s5
