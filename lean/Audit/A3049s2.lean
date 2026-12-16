import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3049s2

structure TensorPairData where
  Obj : Type
  HomA : Obj → Obj → Type
  HomB : Obj → Obj → Type
  idA : ∀ M : Obj, HomA M M
  idB : ∀ M : Obj, HomB M M
  compA : ∀ {M N P : Obj}, HomA N P → HomA M N → HomA M P
  compB : ∀ {M N P : Obj}, HomB N P → HomB M N → HomB M P
  incl : ∀ {M N : Obj}, HomA M N → HomB M N
  unitO : Obj
  tensorO : Obj → Obj → Obj
  tensorA : ∀ {M N M' N' : Obj}, HomA M M' → HomA N N' → HomA (tensorO M N) (tensorO M' N')
  astB : ∀ {M M' N N' : Obj}, HomB M M' → HomA N N' → HomB (tensorO M N) (tensorO M' N')
  assocA : ∀ M N P : Obj, HomA (tensorO (tensorO M N) P) (tensorO M (tensorO N P))
  leftUnitA : ∀ M : Obj, HomA (tensorO unitO M) M
  rightUnitA : ∀ M : Obj, HomA (tensorO M unitO) M
  alphaB : ∀ M N P : Obj, HomB (tensorO (tensorO M N) P) (tensorO M (tensorO N P))
  rhoB : ∀ M : Obj, HomB (tensorO M unitO) M
  braiding : ∀ M N : Obj, HomA (tensorO M N) (tensorO N M)
  t : ∀ M : Obj, HomB M M
  incl_id : ∀ M : Obj, incl (idA M) = idB M
  incl_comp : ∀ {M N P : Obj} (f : HomA N P) (g : HomA M N), incl (compA f g) = compB (incl f) (incl g)
  compA_id_left : ∀ {M N : Obj} (f : HomA M N), compA (idA N) f = f
  compA_id_right : ∀ {M N : Obj} (f : HomA M N), compA f (idA M) = f
  compB_id_left : ∀ {M N : Obj} (f : HomB M N), compB (idB N) f = f
  compB_id_right : ∀ {M N : Obj} (f : HomB M N), compB f (idB M) = f
  compA_assoc : ∀ {M N P Q : Obj} (f : HomA P Q) (g : HomA N P) (h : HomA M N), compA (compA f g) h = compA f (compA g h)
  compB_assoc : ∀ {M N P Q : Obj} (f : HomB P Q) (g : HomB N P) (h : HomB M N), compB (compB f g) h = compB f (compB g h)
  ast_incl : ∀ {M M' N N' : Obj} (f : HomA M M') (g : HomA N N'), astB (incl f) g = incl (tensorA f g)
  alpha_incl : ∀ M N P : Obj, incl (assocA M N P) = alphaB M N P
  rho_incl : ∀ M : Obj, incl (rightUnitA M) = rhoB M
  braiding_nat : ∀ {M M' N N' : Obj} (f : HomA M M') (g : HomA N N'), compA (braiding M' N') (tensorA f g) = compA (tensorA g f) (braiding M N)
  t_nat : ∀ {M N : Obj} (f : HomA M N), compB (t N) (incl f) = compB (incl f) (t M)
  t_auto : ∀ M : Obj, ∃ s : HomB M M, compB (t M) s = idB M ∧ compB s (t M) = idB M
  fusion : ∀ M N : Obj, t (tensorO M N) = compB (astB (t M) (idA N)) (compB (incl (braiding N M)) (compB (astB (t N) (idA M)) (incl (braiding M N))))

def twistFusion (D : TensorPairData) (M N : D.Obj) : D.HomB (D.tensorO M N) (D.tensorO M N) :=
  D.compB (D.astB (D.t M) (D.idA N)) (D.compB (D.incl (D.braiding N M)) (D.compB (D.astB (D.t N) (D.idA M)) (D.incl (D.braiding M N))))

def twistReflectionSide (D : TensorPairData) (M N : D.Obj) : D.HomB (D.tensorO M N) (D.tensorO M N) :=
  D.compB (D.incl (D.braiding N M)) (D.compB (D.astB (D.t N) (D.idA M)) (D.compB (D.incl (D.braiding M N)) (D.astB (D.t M) (D.idA N))))

def claim_1 : Prop :=
  ∀ (D : TensorPairData) (M N : D.Obj), twistFusion D M N = twistReflectionSide D M N

end Audit.A3049s2
