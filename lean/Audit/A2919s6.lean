import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2919s6

universe u

def ModuleType (A : Type u) := Type u

def ModuleClass (A : Type u) := ModuleType A → Prop

structure ModuleTheory (A : Type u) where
  torsionClass : ModuleClass A → Prop
  gen : ModuleType A → ModuleClass A
  add : ModuleType A → ModuleClass A
  extProjective : ModuleClass A → ModuleType A → Prop
  specialPreenvelope : ModuleClass A → ModuleType A → ModuleType A → Prop
  finendo : ModuleType A → Prop
  quasitilting : ModuleType A → Prop

def claim_1 : Prop :=
  ∀ (A : Type u) [Ring A] (S : ModuleTheory A) (T : ModuleClass A),
    S.torsionClass T →
    ((∀ M : ModuleType A, ∃ C : ModuleType A,
        S.specialPreenvelope T M C ∧ S.extProjective T C) ↔
      ∃ U : ModuleType A,
        S.finendo U ∧ S.quasitilting U ∧ S.gen U = T)

end Audit.A2919s6
