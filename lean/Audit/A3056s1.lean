import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3056s1

structure PaperAlgebra where
  K : Type
  A : Type
  field : Field K
  ring : Ring A
  algebra : Algebra K A
  algClosed : IsAlgClosed K
  finiteDimensional : Module.Finite K A

structure ModuleData (D : PaperAlgebra) where
  Obj : Type
  quotient : Obj → Obj → Prop
  extension : Obj → Obj → Obj → Prop
  finiteDirectSum : List Obj → Obj

structure WideSubcategory {D : PaperAlgebra}
    (M : ModuleData D) where
  objects : Set M.Obj
  full : Prop
  replete : Prop
  exactAbelian : Prop
  extensionClosed : Prop
  fullHolds : full
  repleteHolds : replete
  exactAbelianHolds : exactAbelian
  extensionClosedHolds : extensionClosed

def GeneratedClass {D : PaperAlgebra}
    (M : ModuleData D) (C : Set M.Obj) : Set M.Obj :=
  {Y | ∃ L : List M.Obj, (∀ X ∈ L, X ∈ C) ∧ M.quotient (M.finiteDirectSum L) Y}

inductive Filtration {D : PaperAlgebra}
    (M : ModuleData D) (C : Set M.Obj) : M.Obj → Prop where
  | base : ∀ X ∈ C, Filtration M C X
  | step : ∀ {X Y Z}, Filtration M C X → Filtration M C Y →
      M.extension X Y Z → Filtration M C Z

def TorsionClass {D : PaperAlgebra}
    (M : ModuleData D) (T : Set M.Obj) : Prop :=
  (∀ {X Y}, M.quotient X Y → X ∈ T → Y ∈ T) ∧
  (∀ {X Y Z}, M.extension X Y Z → X ∈ T → Y ∈ T → Z ∈ T)

def torsionOfWide {D : PaperAlgebra}
    (M : ModuleData D) (W : WideSubcategory M) : Set M.Obj :=
  {X | Filtration M (GeneratedClass M W.objects) X}

def claim_1 : Prop :=
  ∀ (D : PaperAlgebra) (M : ModuleData D)
    (W : WideSubcategory M),
    TorsionClass M (torsionOfWide M W)

end Audit.A3056s1
