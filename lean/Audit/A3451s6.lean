import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s6

open CategoryTheory CategoryTheory.Limits

structure RightMonoidalCat (M : Type) [Category.{0, 0} M] where
  ast : M ⥤ M ⥤ M
  R : M
  gamma : ∀ L M_1 N : M, (ast.obj L).obj ((ast.obj M_1).obj N) ⟶ (ast.obj ((ast.obj L).obj M_1)).obj N
  gamma_nat : ∀ {L L' M_1 M' N N' : M} (f : L ⟶ L') (g : M_1 ⟶ M') (h : N ⟶ N'),
    (ast.obj L).map ((ast.obj M_1).map h ≫ (ast.map g).app N') ≫ (ast.map f).app ((ast.obj M').obj N') ≫ gamma L' M' N' =
      gamma L M_1 N ≫ (ast.map ((ast.obj L).map g ≫ (ast.map f).app M')).app N ≫ (ast.obj ((ast.obj L').obj M')).map h
  eta : ∀ N : M, N ⟶ (ast.obj R).obj N
  eta_nat : ∀ {N N' : M} (f : N ⟶ N'), f ≫ eta N' = eta N ≫ (ast.obj R).map f
  eps : ∀ L : M, (ast.obj L).obj R ⟶ L
  eps_nat : ∀ {L L' : M} (f : L ⟶ L'), (ast.map f).app R ≫ eps L' = eps L ≫ f
  smc1 : ∀ K L M_1 N : M,
    (ast.obj K).map (gamma L M_1 N) ≫ gamma K ((ast.obj L).obj M_1) N ≫ (ast.map (gamma K L M_1)).app N =
      gamma K L ((ast.obj M_1).obj N) ≫ gamma ((ast.obj K).obj L) M_1 N
  smc2 : ∀ M_1 N : M,
    eta ((ast.obj M_1).obj N) ≫ gamma R M_1 N = (ast.map (eta M_1)).app N
  smc3 : ∀ M_1 N : M,
    gamma M_1 N R ≫ eps ((ast.obj M_1).obj N) = (ast.obj M_1).map (eps N)
  smc4 : ∀ M_1 N : M,
    (ast.obj M_1).map (eta N) ≫ gamma M_1 R N ≫ (ast.map (eps M_1)).app N = 𝟙 ((ast.obj M_1).obj N)
  smc5 : eta R ≫ eps R = 𝟙 R

structure EObj {M : Type} [Category.{0, 0} M] (C : RightMonoidalCat M) where
  obj : M
  lam : (C.R ⟶ C.R) → (obj ⟶ obj)
  lam_id : lam (𝟙 C.R) = 𝟙 obj
  lam_comp : ∀ r s : C.R ⟶ C.R, lam (r ≫ s) = lam r ≫ lam s

def EHom {M : Type} [Category.{0, 0} M] (C : RightMonoidalCat M) (L N : EObj C) : Type :=
  { t : L.obj ⟶ N.obj // ∀ r : C.R ⟶ C.R, L.lam r ≫ t = t ≫ N.lam r }

def R_EObj {M : Type} [Category.{0, 0} M] (C : RightMonoidalCat M) : EObj C where
  obj := C.R
  lam r := r
  lam_id := rfl
  lam_comp _ _ := rfl

def lam1Action {M : Type} [Category.{0, 0} M] (C : RightMonoidalCat M)
    (L N : EObj C) (r : C.R ⟶ C.R) :
    (C.ast.obj L.obj).obj N.obj ⟶ (C.ast.obj L.obj).obj N.obj :=
  (C.ast.map (L.lam r)).app N.obj

def lam2Action {M : Type} [Category.{0, 0} M] (C : RightMonoidalCat M)
    (L N : EObj C) (r : C.R ⟶ C.R) :
    (C.ast.obj L.obj).obj N.obj ⟶ (C.ast.obj L.obj).obj N.obj :=
  (C.ast.obj L.obj).map (N.lam r)

def rho1Action {M : Type} [Category.{0, 0} M] (C : RightMonoidalCat M)
    (L N : EObj C) (r : C.R ⟶ C.R) :
    (C.ast.obj L.obj).obj N.obj ⟶ (C.ast.obj L.obj).obj N.obj :=
  (C.ast.obj L.obj).map (C.eta N.obj) ≫
    (C.ast.obj L.obj).map ((C.ast.map r).app N.obj) ≫
    C.gamma L.obj C.R N.obj ≫
    (C.ast.map (C.eps L.obj)).app N.obj

def IsCenterEqualizer {M : Type} [Category.{0, 0} M] (C : RightMonoidalCat M)
    (L N : EObj C) (centerObj : M) (z : centerObj ⟶ (C.ast.obj L.obj).obj N.obj) : Prop :=
  (∀ r : C.R ⟶ C.R, z ≫ lam1Action C L N r = z ≫ rho1Action C L N r) ∧
  (∀ (X : M) (f : X ⟶ (C.ast.obj L.obj).obj N.obj),
    (∀ r : C.R ⟶ C.R, f ≫ lam1Action C L N r = f ≫ rho1Action C L N r) →
    ∃! g : X ⟶ centerObj, g ≫ z = f)

structure CenterChoice {M : Type} [Category.{0, 0} M] (C : RightMonoidalCat M) where
  center : EObj C → EObj C → EObj C
  z : ∀ L N : EObj C, (center L N).obj ⟶ (C.ast.obj L.obj).obj N.obj
  isEq : ∀ L N : EObj C, IsCenterEqualizer C L N (center L N).obj (z L N)
  lam_compat : ∀ (L N : EObj C) (r : C.R ⟶ C.R),
    (center L N).lam r ≫ z L N = z L N ≫ lam2Action C L N r

structure CenterRightMonoidal {M : Type} [Category.{0, 0} M]
    (C : RightMonoidalCat M) (cc : CenterChoice C) where
  astMap : ∀ {L L' N N' : EObj C}, EHom C L L' → EHom C N N' → EHom C (cc.center L N) (cc.center L' N')
  gammaZ : ∀ L K N : EObj C, EHom C (cc.center L (cc.center K N)) (cc.center (cc.center L K) N)
  etaZ : ∀ N : EObj C, EHom C N (cc.center (R_EObj C) N)
  epsZ : ∀ N : EObj C, EHom C (cc.center N (R_EObj C)) N

def ValidCenterRightMonoidal {M : Type} [Category.{0, 0} M]
    (C : RightMonoidalCat M) (cc : CenterChoice C) (s : CenterRightMonoidal C cc) : Prop :=
  (∀ L N : EObj C,
    (s.astMap ⟨𝟙 L.obj, fun _ => by simp⟩ ⟨𝟙 N.obj, fun _ => by simp⟩).1 = 𝟙 (cc.center L N).obj) ∧
  (∀ {L L' L'' N N' N'' : EObj C}
    (f : EHom C L L') (f' : EHom C L' L'') (g : EHom C N N') (g' : EHom C N' N''),
    (s.astMap ⟨f.1 ≫ f'.1, fun r => by rw [← Category.assoc, f.2 r, Category.assoc, f'.2 r, ← Category.assoc]⟩
      ⟨g.1 ≫ g'.1, fun r => by rw [← Category.assoc, g.2 r, Category.assoc, g'.2 r, ← Category.assoc]⟩).1 =
      (s.astMap f g).1 ≫ (s.astMap f' g').1) ∧
  (∀ {L L' K K' N N' : EObj C} (f : EHom C L L') (g : EHom C K K') (h : EHom C N N'),
    (s.astMap ⟨𝟙 L.obj, fun _ => by simp⟩ (s.astMap g h)).1 ≫ (s.astMap f ⟨𝟙 (cc.center K' N').obj, fun _ => by simp⟩).1 ≫ (s.gammaZ L' K' N').1 =
      (s.gammaZ L K N).1 ≫ (s.astMap (s.astMap f g) ⟨𝟙 N.obj, fun _ => by simp⟩).1 ≫ (s.astMap ⟨𝟙 (cc.center L' K').obj, fun _ => by simp⟩ h).1) ∧
  (∀ {N N' : EObj C} (f : EHom C N N'),
    f.1 ≫ (s.etaZ N').1 = (s.etaZ N).1 ≫ (s.astMap ⟨𝟙 (R_EObj C).obj, fun _ => by simp⟩ f).1) ∧
  (∀ {L L' : EObj C} (f : EHom C L L'),
    (s.astMap f ⟨𝟙 (R_EObj C).obj, fun _ => by simp⟩).1 ≫ (s.epsZ L').1 = (s.epsZ L).1 ≫ f.1) ∧
  (∀ K L P N : EObj C,
    (s.astMap ⟨𝟙 K.obj, fun _ => by simp⟩ (s.gammaZ L P N)).1 ≫
      (s.gammaZ K (cc.center L P) N).1 ≫
      (s.astMap (s.gammaZ K L P) ⟨𝟙 N.obj, fun _ => by simp⟩).1 =
      (s.gammaZ K L (cc.center P N)).1 ≫ (s.gammaZ (cc.center K L) P N).1) ∧
  (∀ K N : EObj C,
    (s.etaZ (cc.center K N)).1 ≫ (s.gammaZ (R_EObj C) K N).1 =
      (s.astMap (s.etaZ K) ⟨𝟙 N.obj, fun _ => by simp⟩).1) ∧
  (∀ K N : EObj C,
    (s.gammaZ K N (R_EObj C)).1 ≫ (s.epsZ (cc.center K N)).1 =
      (s.astMap ⟨𝟙 K.obj, fun _ => by simp⟩ (s.epsZ N)).1) ∧
  (∀ K N : EObj C,
    (s.astMap ⟨𝟙 K.obj, fun _ => by simp⟩ (s.etaZ N)).1 ≫
      (s.gammaZ K (R_EObj C) N).1 ≫
      (s.astMap (s.epsZ K) ⟨𝟙 N.obj, fun _ => by simp⟩).1 =
      𝟙 (cc.center K N).obj) ∧
  ((s.etaZ (R_EObj C)).1 ≫ (s.epsZ (R_EObj C)).1 = 𝟙 (R_EObj C).obj) ∧
  (∀ {L L' N N' : EObj C} (f : EHom C L L') (g : EHom C N N'),
    (s.astMap f g).1 ≫ cc.z L' N' =
      cc.z L N ≫ (C.ast.obj L.obj).map g.1 ≫ (C.ast.map f.1).app N'.obj) ∧
  (∀ L K N : EObj C,
    cc.z L (cc.center K N) ≫ (C.ast.obj L.obj).map (cc.z K N) ≫ C.gamma L.obj K.obj N.obj =
      (s.gammaZ L K N).1 ≫ cc.z (cc.center L K) N ≫ (C.ast.map (cc.z L K)).app N.obj) ∧
  (∀ N : EObj C,
    (s.etaZ N).1 ≫ cc.z (R_EObj C) N = C.eta N.obj) ∧
  (∀ N : EObj C,
    cc.z N (R_EObj C) ≫ C.eps N.obj = (s.epsZ N).1)

def claim_1 : Prop :=
  ∀ (M : Type) [Category.{0, 0} M]
    (C : RightMonoidalCat M)
    (_ : HasLimits M)
    (_ : ∀ X : M, PreservesFiniteLimits (C.ast.flip.obj X))
    (cc : CenterChoice C),
    ∃! s : CenterRightMonoidal C cc, ValidCenterRightMonoidal C cc s

end Audit.A3451s6
