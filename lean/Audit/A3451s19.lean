import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s19

structure CatD (C : Type) where
  Hom : C → C → Type
  comp : ∀ {A B D : C}, Hom A B → Hom B D → Hom A D
  idd : ∀ A : C, Hom A A
  comp_assoc : ∀ {A B D E : C} (f : Hom A B) (g : Hom B D) (h : Hom D E),
    comp (comp f g) h = comp f (comp g h)
  idd_left : ∀ {A B : C} (f : Hom A B), comp (idd A) f = f
  idd_right : ∀ {A B : C} (f : Hom A B), comp f (idd B) = f

structure RightMon {C : Type} (𝒞 : CatD C) (R : C) where
  tensor : C → C → C
  tmap : ∀ {X Y X' Y' : C}, 𝒞.Hom X X' → 𝒞.Hom Y Y' → 𝒞.Hom (tensor X Y) (tensor X' Y')
  gamma : ∀ L M N : C, 𝒞.Hom (tensor L (tensor M N)) (tensor (tensor L M) N)
  eta : ∀ M : C, 𝒞.Hom M (tensor R M)
  eps : ∀ M : C, 𝒞.Hom (tensor M R) M
  tmap_id : ∀ X Y : C, tmap (𝒞.idd X) (𝒞.idd Y) = 𝒞.idd (tensor X Y)
  tmap_comp : ∀ {X Y Z U V W : C} (f : 𝒞.Hom X Y) (g : 𝒞.Hom Y Z) (h : 𝒞.Hom U V) (k : 𝒞.Hom V W),
    tmap (𝒞.comp f g) (𝒞.comp h k) = 𝒞.comp (tmap f h) (tmap g k)
  gamma_nat : ∀ {L L' M M' N N' : C} (f : 𝒞.Hom L L') (g : 𝒞.Hom M M') (h : 𝒞.Hom N N'),
    𝒞.comp (tmap f (tmap g h)) (gamma L' M' N') = 𝒞.comp (gamma L M N) (tmap (tmap f g) h)
  eta_nat : ∀ {M M' : C} (f : 𝒞.Hom M M'),
    𝒞.comp f (eta M') = 𝒞.comp (eta M) (tmap (𝒞.idd R) f)
  eps_nat : ∀ {M M' : C} (f : 𝒞.Hom M M'),
    𝒞.comp (tmap f (𝒞.idd R)) (eps M') = 𝒞.comp (eps M) f
  pentagon : ∀ K L M N : C,
    𝒞.comp (𝒞.comp (tmap (𝒞.idd K) (gamma L M N)) (gamma K (tensor L M) N)) (tmap (gamma K L M) (𝒞.idd N)) =
      𝒞.comp (gamma K L (tensor M N)) (gamma (tensor K L) M N)
  smc2 : ∀ M N : C,
    𝒞.comp (eta (tensor M N)) (gamma R M N) = tmap (eta M) (𝒞.idd N)
  smc3 : ∀ M N : C,
    𝒞.comp (gamma M N R) (eps (tensor M N)) = tmap (𝒞.idd M) (eps N)
  smc4 : ∀ M N : C,
    𝒞.comp (𝒞.comp (tmap (𝒞.idd M) (eta N)) (gamma M R N)) (tmap (eps M) (𝒞.idd N)) =
      𝒞.idd (tensor M N)
  smc5 : 𝒞.comp (eta R) (eps R) = 𝒞.idd R

def Tobj {C : Type} {𝒞 : CatD C} {R : C} (S : RightMon 𝒞 R) (N : C) : C :=
  S.tensor R N

def Tmap {C : Type} {𝒞 : CatD C} {R : C} (S : RightMon 𝒞 R) {X Y : C} (f : 𝒞.Hom X Y) :
    𝒞.Hom (Tobj S X) (Tobj S Y) :=
  S.tmap (𝒞.idd R) f

def Mu {C : Type} {𝒞 : CatD C} {R : C} (S : RightMon 𝒞 R) (M : C) :
    𝒞.Hom (Tobj S (Tobj S M)) (Tobj S M) :=
  𝒞.comp (S.gamma R R M) (S.tmap (S.eps R) (𝒞.idd M))

structure WStr {C : Type} (𝒞 : CatD C) {R : C} (S : RightMon 𝒞 R) (Ot : RightMon 𝒞 R) where
  fwd : ∀ M N : C, 𝒞.Hom (Ot.tensor M (Tobj S N)) (S.tensor M N)
  inv : ∀ M N : C, 𝒞.Hom (S.tensor M N) (Ot.tensor M (Tobj S N))
  fwd_inv : ∀ M N : C, 𝒞.comp (fwd M N) (inv M N) = 𝒞.idd (Ot.tensor M (Tobj S N))
  inv_fwd : ∀ M N : C, 𝒞.comp (inv M N) (fwd M N) = 𝒞.idd (S.tensor M N)
  nat_fwd : ∀ {M M' N N' : C} (f : 𝒞.Hom M M') (g : 𝒞.Hom N N'),
    𝒞.comp (Ot.tmap f (Tmap S g)) (fwd M' N') = 𝒞.comp (fwd M N) (S.tmap f g)
  nat_inv : ∀ {M M' N N' : C} (f : 𝒞.Hom M M') (g : 𝒞.Hom N N'),
    𝒞.comp (S.tmap f g) (inv M' N') = 𝒞.comp (inv M N) (Ot.tmap f (Tmap S g))

def Hmap {C : Type} {𝒞 : CatD C} {R : C} {S : RightMon 𝒞 R} {Ot : RightMon 𝒞 R}
    (w : WStr 𝒞 S Ot) (M N : C) :
    𝒞.Hom (Tobj S (Ot.tensor M (Tobj S N))) (Ot.tensor (Tobj S M) (Tobj S N)) :=
  𝒞.comp (𝒞.comp (Tmap S (w.fwd M N)) (S.gamma R M N)) (w.inv (Tobj S M) N)

def Pspec {C : Type} {𝒞 : CatD C} {R : C} {S : RightMon 𝒞 R} {Ot : RightMon 𝒞 R}
    (w : WStr 𝒞 S Ot) : Prop :=
  ∀ L M N : C,
    𝒞.comp (𝒞.comp (𝒞.comp (𝒞.comp (Ot.tmap (𝒞.idd L) (S.gamma R M N))
      (Ot.tmap (𝒞.idd L) (w.inv (Tobj S M) N))) (Ot.gamma L (Tobj S M) (Tobj S N)))
      (w.fwd (Ot.tensor L (Tobj S M)) N)) (S.tmap (w.fwd L M) (𝒞.idd N)) =
      𝒞.comp (w.fwd L (S.tensor M N)) (S.gamma L M N)

def TetSpec {C : Type} {𝒞 : CatD C} {R : C} {S : RightMon 𝒞 R} {Ot : RightMon 𝒞 R}
    (w : WStr 𝒞 S Ot) : Prop :=
  ∀ M : C,
    𝒞.comp (w.fwd M R) (S.eps M) =
      𝒞.comp (Ot.tmap (𝒞.idd M) (S.eps R)) (Ot.eps M)

def FusionConditions {C : Type} {𝒞 : CatD C} {R : C} {S : RightMon 𝒞 R} {Ot : RightMon 𝒞 R}
    (w : WStr 𝒞 S Ot) : Prop :=
  (∀ M N : C,
    𝒞.comp (Tmap S (Ot.tmap (𝒞.idd M) (Mu S N))) (Hmap w M N) =
      𝒞.comp (Hmap w M (Tobj S N)) (Ot.tmap (𝒞.idd (Tobj S M)) (Mu S N))) ∧
  (∀ L M N : C,
    𝒞.comp (𝒞.comp (𝒞.comp (Tmap S (Ot.tmap (𝒞.idd L) (Hmap w M N)))
      (Tmap S (Ot.gamma L (Tobj S M) (Tobj S N)))) (Hmap w (Ot.tensor L (Tobj S M)) N))
      (Ot.tmap (Hmap w L M) (𝒞.idd (Tobj S N))) =
      𝒞.comp (𝒞.comp (Hmap w L (Ot.tensor M (Tobj S N)))
        (Ot.tmap (𝒞.idd (Tobj S L)) (Hmap w M N))) (Ot.gamma (Tobj S L) (Tobj S M) (Tobj S N))) ∧
  (∀ M N : C,
    𝒞.comp (S.eta (Ot.tensor M (Tobj S N))) (Hmap w M N) =
      Ot.tmap (S.eta M) (𝒞.idd (Tobj S N))) ∧
  (∀ N : C,
    𝒞.comp (𝒞.comp (Tmap S (Ot.eta (Tobj S N))) (Hmap w R N))
      (Ot.tmap (S.eps R) (𝒞.idd (Tobj S N))) =
      𝒞.comp (Mu S N) (Ot.eta (Tobj S N))) ∧
  (∀ M : C,
    𝒞.comp (𝒞.comp (Hmap w M R) (Ot.tmap (𝒞.idd (Tobj S M)) (S.eps R)))
      (Ot.eps (Tobj S M)) =
      𝒞.comp (Tmap S (Ot.tmap (𝒞.idd M) (S.eps R))) (Tmap S (Ot.eps M))) ∧
  (∀ M N : C,
    𝒞.comp (𝒞.comp (Tmap S (Hmap w M N)) (Hmap w (Tobj S M) N))
      (Ot.tmap (Mu S M) (𝒞.idd (Tobj S N))) =
      𝒞.comp (Mu S (Ot.tensor M (Tobj S N))) (Hmap w M N)) ∧
  𝒞.comp (S.eta R) (S.eps R) = 𝒞.idd R

def claim_1 : Prop :=
  ∀ (C : Type) (𝒞 : CatD C) (R : C) (S : RightMon 𝒞 R) (Ot : RightMon 𝒞 R)
    (w : WStr 𝒞 S Ot), Pspec w → TetSpec w → FusionConditions w

end Audit.A3451s19
