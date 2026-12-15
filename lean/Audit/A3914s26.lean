import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s26

def UniversalBinaryBound (q : ℕ) : Prop :=
  ∀ n : ℕ,
    ∀ C : Set (Submodule (ZMod q) (Fin n → ZMod q)),
      C.Nonempty →
      (⊥ : Submodule (ZMod q) (Fin n → ZMod q)) ∈ C →
      (∃ op : C → C → C, True) →
      Nat.card C ≤ 2 ^ n

def claim_1 : Prop :=
  ∀ q : ℕ, q.Prime → (UniversalBinaryBound q ↔ q = 2)

end Audit.A3914s26
