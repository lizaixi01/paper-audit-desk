import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s3

structure RightMonCat where
  Obj : Type
  Hom : Obj -> Obj -> Type
  id_ : forall X : Obj, Hom X X
  comp_ : forall {X Y Z : Obj}, Hom Y Z -> Hom X Y -> Hom X Z
  tensorObj : Obj -> Obj -> Obj
  tensorHom : forall {X Y U V : Obj}, Hom X Y -> Hom U V -> Hom (tensorObj X U) (tensorObj Y V)
  Runit : Obj
  gamma : forall L M N : Obj, Hom (tensorObj L (tensorObj M N)) (tensorObj (tensorObj L M) N)
  eta : forall M : Obj, Hom M (tensorObj Runit M)
  eps : forall M : Obj, Hom (tensorObj M Runit) M
  comp_id_left : forall {X Y : Obj} (f : Hom X Y), comp_ (id_ Y) f = f
  comp_id_right : forall {X Y : Obj} (f : Hom X Y), comp_ f (id_ X) = f
  comp_assoc : forall {W X Y Z : Obj} (f : Hom Y Z) (g : Hom X Y) (h : Hom W X), comp_ f (comp_ g h) = comp_ (comp_ f g) h
  tensorHom_id : forall X Y : Obj, tensorHom (id_ X) (id_ Y) = id_ (tensorObj X Y)
  tensorHom_comp : forall {X Y Z U V W : Obj} (f : Hom Y Z) (g : Hom X Y) (p : Hom V W) (q : Hom U V), tensorHom (comp_ f g) (comp_ p q) = comp_ (tensorHom f p) (tensorHom g q)
  gamma_nat : forall {L L' M M' N N' : Obj} (f : Hom L L') (g : Hom M M') (h : Hom N N'), comp_ (gamma L' M' N') (tensorHom f (tensorHom g h)) = comp_ (tensorHom (tensorHom f g) h) (gamma L M N)
  eta_nat : forall {M M' : Obj} (f : Hom M M'), comp_ (eta M') f = comp_ (tensorHom (id_ Runit) f) (eta M)
  eps_nat : forall {M M' : Obj} (f : Hom M M'), comp_ f (eps M) = comp_ (eps M') (tensorHom f (id_ Runit))
  smc1 : forall K L M N : Obj, comp_ (tensorHom (gamma K L M) (id_ N)) (comp_ (gamma K (tensorObj L M) N) (tensorHom (id_ K) (gamma L M N))) = comp_ (gamma (tensorObj K L) M N) (gamma K L (tensorObj M N))
  smc2 : forall M N : Obj, comp_ (gamma Runit M N) (eta (tensorObj M N)) = tensorHom (eta M) (id_ N)
  smc3 : forall M N : Obj, comp_ (eps (tensorObj M N)) (gamma M N Runit) = tensorHom (id_ M) (eps N)
  smc4 : forall M N : Obj, comp_ (tensorHom (eps M) (id_ N)) (comp_ (gamma M Runit N) (tensorHom (id_ M) (eta N))) = id_ (tensorObj M N)
  smc5 : comp_ (eps Runit) (eta Runit) = id_ Runit

def IsMonoidAction (C : RightMonCat) (M : C.Obj) (a : C.Hom C.Runit C.Runit -> C.Hom M M) : Prop :=
  a (C.id_ C.Runit) = C.id_ M /\ forall r s : C.Hom C.Runit C.Runit, a (C.comp_ r s) = C.comp_ (a r) (a s)

def IsMNType (C : RightMonCat) (M : C.Obj) (m n : Nat) (lam : Fin m -> C.Hom C.Runit C.Runit -> C.Hom M M) (rho : Fin n -> C.Hom C.Runit C.Runit -> C.Hom M M) : Prop :=
  (forall i : Fin m, IsMonoidAction C M (lam i)) /\
  (forall j : Fin n, IsMonoidAction C M (rho j)) /\
  (forall i i' : Fin m, forall r s : C.Hom C.Runit C.Runit, C.comp_ (lam i r) (lam i' s) = C.comp_ (lam i' s) (lam i r)) /\
  (forall i : Fin m, forall j : Fin n, forall r s : C.Hom C.Runit C.Runit, C.comp_ (lam i r) (rho j s) = C.comp_ (rho j s) (lam i r)) /\
  (forall j j' : Fin n, forall r s : C.Hom C.Runit C.Runit, C.comp_ (rho j r) (rho j' s) = C.comp_ (rho j' s) (rho j r))

def claim_1 : Prop :=
  forall C : RightMonCat,
    (forall (K L : C.Obj) (lamK : Fin 1 -> C.Hom C.Runit C.Runit -> C.Hom K K) (rhoK : Fin 0 -> C.Hom C.Runit C.Runit -> C.Hom K K) (lamL : Fin 1 -> C.Hom C.Runit C.Runit -> C.Hom L L) (rhoL : Fin 0 -> C.Hom C.Runit C.Runit -> C.Hom L L),
      IsMNType C K 1 0 lamK rhoK -> IsMNType C L 1 0 lamL rhoL ->
      exists (lam : Fin 2 -> C.Hom C.Runit C.Runit -> C.Hom (C.tensorObj K L) (C.tensorObj K L)) (rho : Fin 1 -> C.Hom C.Runit C.Runit -> C.Hom (C.tensorObj K L) (C.tensorObj K L)),
        lam = ![fun r => C.tensorHom (lamK 0 r) (C.id_ L), fun r => C.tensorHom (C.id_ K) (lamL 0 r)] /\
        rho = ![fun r => C.comp_ (C.tensorHom (C.eps K) (C.id_ L)) (C.comp_ (C.gamma K C.Runit L) (C.comp_ (C.tensorHom (C.id_ K) (C.tensorHom r (C.id_ L))) (C.tensorHom (C.id_ K) (C.eta L))))] /\
        IsMNType C (C.tensorObj K L) 2 1 lam rho) /\
    forall (m1 n1 m2 n2 : Nat) (K L : C.Obj)
      (lamK : Fin m1 -> C.Hom C.Runit C.Runit -> C.Hom K K) (rhoK : Fin n1 -> C.Hom C.Runit C.Runit -> C.Hom K K)
      (lamL : Fin m2 -> C.Hom C.Runit C.Runit -> C.Hom L L) (rhoL : Fin n2 -> C.Hom C.Runit C.Runit -> C.Hom L L),
      IsMNType C K m1 n1 lamK rhoK -> IsMNType C L m2 n2 lamL rhoL ->
      exists (lam : Fin (m1 + m2) -> C.Hom C.Runit C.Runit -> C.Hom (C.tensorObj K L) (C.tensorObj K L)) (rho : Fin (n1 + 1 + n2) -> C.Hom C.Runit C.Runit -> C.Hom (C.tensorObj K L) (C.tensorObj K L)),
        IsMNType C (C.tensorObj K L) (m1 + m2) (n1 + 1 + n2) lam rho

end Audit.A3451s3
