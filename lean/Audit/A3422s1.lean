import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s1

def IsPaperTopologicalGroup (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  Continuous fun p : G × G => p.1 * p.2⁻¹

structure PaperContinuousAction (G X : Type)
    [Group G] [TopologicalSpace G] [TopologicalSpace X] where
  act : G → X → X
  continuous_act : Continuous fun p : G × X => act p.1 p.2
  act_mul : ∀ (g h : G) (x : X), act (g * h) x = act g (act h x)
  act_one : ∀ x : X, act 1 x = x

def IsExtremelyAmenable (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
    ∀ a : PaperContinuousAction G X,
      ∃ x : X, ∀ g : G, a.act g x = x

def claim_1 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsPaperTopologicalGroup G →
    IsExtremelyAmenable G →
    ∀ H : Subgroup G,
      IsOpen (H : Set G) →
      IsExtremelyAmenable H

end Audit.A3422s1
