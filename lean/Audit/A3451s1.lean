import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s1

open CategoryTheory

universe u v

structure RM (C : Type u) [Category.{v, u} C] where
  unit : C
  smp : C × C ⥤ C
  gamma : ∀ L M N : C, smp.obj (L, smp.obj (M, N)) ⟶ smp.obj (smp.obj (L, M), N)
  eta : ∀ M : C, M ⟶ smp.obj (unit, M)
  eps : ∀ M : C, smp.obj (M, unit) ⟶ M
  gamma_nat : ∀ {L M N L' M' N' : C} (f : L ⟶ L') (g : M ⟶ M') (h : N ⟶ N'),
    smp.map ⟨f, smp.map ⟨g, h⟩⟩ ≫ gamma L' M' N' =
      gamma L M N ≫ smp.map ⟨smp.map ⟨f, g⟩, h⟩
  eta_nat : ∀ {M N : C} (f : M ⟶ N),
    f ≫ eta N = eta M ≫ smp.map ⟨𝟙 unit, f⟩
  eps_nat : ∀ {M N : C} (f : M ⟶ N),
    smp.map ⟨f, 𝟙 unit⟩ ≫ eps N = eps M ≫ f
  smc1 : ∀ K L M N : C,
    smp.map ⟨𝟙 K, gamma L M N⟩ ≫ gamma K (smp.obj (L, M)) N ≫
        smp.map ⟨gamma K L M, 𝟙 N⟩ =
      gamma K L (smp.obj (M, N)) ≫ gamma (smp.obj (K, L)) M N
  smc2 : ∀ M N : C,
    eta (smp.obj (M, N)) ≫ gamma unit M N = smp.map ⟨eta M, 𝟙 N⟩
  smc3 : ∀ M N : C,
    gamma M N unit ≫ eps (smp.obj (M, N)) = smp.map ⟨𝟙 M, eps N⟩
  smc4 : ∀ M N : C,
    smp.map ⟨𝟙 M, eta N⟩ ≫ gamma M unit N ≫ smp.map ⟨eps M, 𝟙 N⟩ =
      𝟙 (smp.obj (M, N))
  smc5 : eta unit ≫ eps unit = 𝟙 unit

def tobj {C : Type u} [Category.{v, u} C] (S : RM C) (M : C) : C :=
  S.smp.obj (S.unit, M)

def qobj {C : Type u} [Category.{v, u} C] (S : RM C) (M : C) : C :=
  S.smp.obj (M, S.unit)

def tmap {C : Type u} [Category.{v, u} C] (S : RM C) {M N : C} (f : M ⟶ N) :
    tobj S M ⟶ tobj S N :=
  S.smp.map ⟨𝟙 S.unit, f⟩

def qmap {C : Type u} [Category.{v, u} C] (S : RM C) {M N : C} (f : M ⟶ N) :
    qobj S M ⟶ qobj S N :=
  S.smp.map ⟨f, 𝟙 S.unit⟩

def muS {C : Type u} [Category.{v, u} C] (S : RM C) (M : C) :
    tobj S (tobj S M) ⟶ tobj S M :=
  S.gamma S.unit S.unit M ≫ S.smp.map ⟨S.eps S.unit, 𝟙 M⟩

def deltaS {C : Type u} [Category.{v, u} C] (S : RM C) (M : C) :
    qobj S M ⟶ qobj S (qobj S M) :=
  S.smp.map ⟨𝟙 M, S.eta S.unit⟩ ≫ S.gamma M S.unit S.unit

def chiS {C : Type u} [Category.{v, u} C] (S : RM C) (M : C) :
    tobj S (qobj S M) ⟶ qobj S (tobj S M) :=
  S.gamma S.unit M S.unit

def isMonadS {C : Type u} [Category.{v, u} C] (S : RM C) : Prop :=
  (∀ M : C, tmap S (muS S M) ≫ muS S M = muS S (tobj S M) ≫ muS S M) ∧
  (∀ M : C, S.eta (tobj S M) ≫ muS S M = 𝟙 (tobj S M)) ∧
  (∀ M : C, tmap S (S.eta M) ≫ muS S M = 𝟙 (tobj S M)) ∧
  (∀ {M N : C} (f : M ⟶ N), tmap S (tmap S f) ≫ muS S N = muS S M ≫ tmap S f) ∧
  (∀ {M N : C} (f : M ⟶ N), f ≫ S.eta N = S.eta M ≫ tmap S f)

def isComonadS {C : Type u} [Category.{v, u} C] (S : RM C) : Prop :=
  (∀ M : C, deltaS S M ≫ qmap S (deltaS S M) = deltaS S M ≫ deltaS S (qobj S M)) ∧
  (∀ M : C, deltaS S M ≫ qmap S (S.eps M) = 𝟙 (qobj S M)) ∧
  (∀ M : C, deltaS S M ≫ S.eps (qobj S M) = 𝟙 (qobj S M)) ∧
  (∀ {M N : C} (f : M ⟶ N), qmap S f ≫ deltaS S N = deltaS S M ≫ qmap S (qmap S f)) ∧
  (∀ {M N : C} (f : M ⟶ N), qmap S f ≫ S.eps N = S.eps M ≫ f)

def isDistributiveS {C : Type u} [Category.{v, u} C] (S : RM C) : Prop :=
  ∀ M : C,
    (tmap S (chiS S M) ≫ chiS S (tobj S M) ≫ qmap S (muS S M) =
      muS S (qobj S M) ≫ chiS S M) ∧
    (tmap S (deltaS S M) ≫ chiS S (qobj S M) ≫ qmap S (chiS S M) =
      chiS S M ≫ deltaS S (tobj S M)) ∧
    (S.eta (qobj S M) ≫ chiS S M = qmap S (S.eta M)) ∧
    (chiS S M ≫ S.eps (tobj S M) = tmap S (S.eps M))

def claim_1 : Prop :=
  ∀ (C : Type u) [Category.{v, u} C] (S : RM C),
    isMonadS S ∧ isComonadS S ∧ isDistributiveS S

end Audit.A3451s1
