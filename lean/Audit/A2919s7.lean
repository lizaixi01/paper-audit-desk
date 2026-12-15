import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2919s7

universe u

def ModuleType (A : Type u) := Type u

def ModuleClass (A : Type u) := ModuleType A → Prop

structure ModuleTheory (A : Type u) where
  gen : ModuleType A → ModuleClass A
  add : ModuleType A → ModuleClass A
  extProjective : ModuleClass A → ModuleType A → Prop
  quasitilting : ModuleType A → Prop

def claim_1 : Prop :=
  ∀ (A : Type u) [Ring A] (S : ModuleTheory A) (T : ModuleType A),
    S.quasitilting T →
      ∀ X : ModuleType A,
        S.add T X ↔ S.extProjective (S.gen T) X

end Audit.A2919s7
