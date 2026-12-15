import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2706s16

def rAct {G X : Type*} [Group G] [MulAction G X] (S : Set X) (g : G) : Set X :=
  (fun x => g⁻¹ • x) '' S

def claim_1 : Prop :=
  ∀ (G : Type*) [Group G] (X : Type*) [MulAction G X]
    (g a : G) (dS1 dS2 : Set X),
    rAct dS1 g = dS2 →
    rAct dS1 a = dS1 →
    rAct dS2 (g⁻¹ * a * g) = rAct dS1 (a * g) ∧
    rAct dS1 (a * g) = rAct dS1 g ∧
    rAct dS2 (g⁻¹ * a * g) = dS2

end Audit.A2706s16
