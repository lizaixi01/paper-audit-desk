import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s19

structure CatData where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z

structure TensorData (C : CatData) where
  obj : C.Obj → C.Obj → C.Obj
  map : ∀ {X Y Z W}, C.Hom X Y → C.Hom Z W → C.Hom (obj X Z) (obj Y W)

structure RightMonoidalOver (C : CatData) (unit : C.Obj) where
  tensor : TensorData C
  gamma : ∀ L M N, C.Hom (tensor.obj L (tensor.obj M N)) (tensor.obj (tensor.obj L M) N)
  eta : ∀ M, C.Hom M (tensor.obj unit M)
  eps : ∀ M, C.Hom (tensor.obj M unit) M
  tensor_id : ∀ {X Z}, tensor.map (C.id X) (C.id Z) = C.id (tensor.obj X Z)
  tensor_comp : ∀ {X Y Z W U V} (f : C.Hom Y Z) (g : C.Hom X Y) (h : C.Hom W U) (k : C.Hom V W),
    tensor.map (C.comp f g) (C.comp h k) = C.comp (tensor.map f h) (tensor.map g k)
  gamma_nat : ∀ {L L' M M' N N'} (f : C.Hom L L') (g : C.Hom M M') (h : C.Hom N N'),
    C.comp (gamma L' M' N') (tensor.map f (tensor.map g h)) =
      C.comp (tensor.map (tensor.map f g) h) (gamma L M N)
  eta_nat : ∀ {M N} (f : C.Hom M N),
    C.comp (tensor.map (C.id unit) f) (eta M) = C.comp (eta N) f
  eps_nat : ∀ {M N} (f : C.Hom M N),
    C.comp (eps N) (tensor.map f (C.id unit)) = C.comp f (eps M)
  smc1 : ∀ K L M N,
    C.comp (tensor.map (gamma K L M) (C.id N))
      (C.comp (gamma K (tensor.obj L M) N) (tensor.map (C.id K) (gamma L M N))) =
    C.comp (gamma (tensor.obj K L) M N) (gamma K L (tensor.obj M N))
  smc2 : ∀ M N,
    C.comp (gamma unit M N) (eta (tensor.obj M N)) =
    tensor.map (eta M) (C.id N)
  smc3 : ∀ M N,
    C.comp (eps (tensor.obj M N)) (gamma M N unit) =
    tensor.map (C.id M) (eps N)
  smc4 : ∀ M N,
    C.comp (tensor.map (eps M) (C.id N))
      (C.comp (gamma M unit N) (tensor.map (C.id M) (eta N))) =
    C.id (tensor.obj M N)
  smc5 : C.comp (eps unit) (eta unit) = C.id unit

def claim_1 : Prop :=
  ∀ (C : CatData) (R : C.Obj)
    (ot : RightMonoidalOver C R) (smp : RightMonoidalOver C R)
    (w : ∀ M N, C.Hom (ot.tensor.obj M (smp.tensor.obj R N)) (smp.tensor.obj M N))
    (winv : ∀ M N, C.Hom (smp.tensor.obj M N) (ot.tensor.obj M (smp.tensor.obj R N)))
    (winv_w : ∀ M N, C.comp (winv M N) (w M N) = C.id (ot.tensor.obj M (smp.tensor.obj R N)))
    (w_winv : ∀ M N, C.comp (w M N) (winv M N) = C.id (smp.tensor.obj M N))
    (w_nat : ∀ {M M' N N'} (f : C.Hom M M') (g : C.Hom N N'),
      C.comp (smp.tensor.map f g) (w M N) =
        C.comp (w M' N') (ot.tensor.map f (smp.tensor.map (C.id R) g)))
    (winv_nat : ∀ {M M' N N'} (f : C.Hom M M') (g : C.Hom N N'),
      C.comp (ot.tensor.map f (smp.tensor.map (C.id R) g)) (winv M N) =
        C.comp (winv M' N') (smp.tensor.map f g))
    (heptagon : ∀ L M N,
      C.comp (smp.tensor.map (w L M) (C.id N))
        (C.comp (w (ot.tensor.obj L (smp.tensor.obj R M)) N)
          (C.comp (ot.gamma L (smp.tensor.obj R M) (smp.tensor.obj R N))
            (C.comp (ot.tensor.map (C.id L) (winv (smp.tensor.obj R M) N))
              (ot.tensor.map (C.id L) (smp.gamma R M N))))) =
      C.comp (smp.gamma L M N) (w L (smp.tensor.obj M N)))
    (tetragon : ∀ M,
      C.comp (smp.eps M) (w M R) =
      C.comp (ot.eps M) (ot.tensor.map (C.id M) (smp.eps R))),
    let Tobj : C.Obj → C.Obj := fun X => smp.tensor.obj R X
    let Tmap : ∀ {X Y}, C.Hom X Y → C.Hom (Tobj X) (Tobj Y) :=
      fun f => smp.tensor.map (C.id R) f
    let mu : ∀ M, C.Hom (Tobj (Tobj M)) (Tobj M) :=
      fun M => C.comp (smp.tensor.map (smp.eps R) (C.id M)) (smp.gamma R R M)
    let h : ∀ M N, C.Hom (Tobj (ot.tensor.obj M (Tobj N))) (ot.tensor.obj (Tobj M) (Tobj N)) :=
      fun M N => C.comp (winv (Tobj M) N) (C.comp (smp.gamma R M N) (Tmap (w M N)))
    let T0 : C.Hom (Tobj R) R := smp.eps R
    (∀ M N,
      C.comp (ot.tensor.map (C.id (Tobj M)) (mu N)) (h M (Tobj N)) =
        C.comp (h M N) (Tmap (ot.tensor.map (C.id M) (mu N)))) ∧
    (∀ L M N,
      C.comp (ot.tensor.map (h L M) (C.id (Tobj N)))
        (C.comp (h (ot.tensor.obj L (Tobj M)) N)
          (C.comp (Tmap (ot.gamma L (Tobj M) (Tobj N)))
            (Tmap (ot.tensor.map (C.id L) (h M N))))) =
      C.comp (ot.gamma (Tobj L) (Tobj M) (Tobj N))
        (C.comp (ot.tensor.map (C.id (Tobj L)) (h M N)) (h L (ot.tensor.obj M (Tobj N))))) ∧
    (∀ M N,
      C.comp (h M N) (smp.eta (ot.tensor.obj M (Tobj N))) =
        ot.tensor.map (smp.eta M) (C.id (Tobj N))) ∧
    (∀ N,
      C.comp (ot.tensor.map T0 (C.id (Tobj N)))
        (C.comp (h R N) (Tmap (ot.eta (Tobj N)))) =
      C.comp (ot.eta (Tobj N)) (mu N)) ∧
    (∀ M,
      C.comp (ot.eps (Tobj M))
        (C.comp (ot.tensor.map (C.id (Tobj M)) T0) (h M R)) =
      C.comp (Tmap (ot.eps M)) (Tmap (ot.tensor.map (C.id M) T0))) ∧
    (∀ M N,
      C.comp (ot.tensor.map (mu M) (C.id (Tobj N)))
        (C.comp (h (Tobj M) N) (Tmap (h M N))) =
      C.comp (h M N) (mu (ot.tensor.obj M (Tobj N)))) ∧
    C.comp T0 (smp.eta R) = C.id R

end Audit.A3451s19
