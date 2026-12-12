import Mathlib

set_option autoImplicit false

namespace Audit.A1998s3

def eVec {L : ℕ} (i : Fin L) : Fin L → ZMod 3 :=
  Pi.single i 1

def translateCode {L : ℕ} (v : Fin L → ZMod 3) (C : ℕ → Fin L → ZMod 3) : ℕ → Fin L → ZMod 3 :=
  fun j => C j + v

def claim_1 : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n) (C : ℕ → Fin (n - 1) → ZMod 3),
    C 0 = 0 →
    C (3 ^ (n - 1) - 1) = eVec ⟨0, by omega⟩ →
    translateCode ((2 : ZMod 3) • eVec ⟨1, by omega⟩) C 0 =
        (2 : ZMod 3) • eVec ⟨0, by omega⟩ ∧
    translateCode ((2 : ZMod 3) • eVec ⟨1, by omega⟩) C (3 ^ (n - 1) - 1) =
        (2 : ZMod 3) • eVec ⟨0, by omega⟩ + eVec ⟨0, by omega⟩ ∧
    translateCode ((2 : ZMod 3) • eVec ⟨1, by omega⟩) C (3 ^ (n - 1) - 1) = 0 ∧
    translateCode ((2 : ZMod 3) • eVec ⟨1, by omega⟩) C (3 ^ (n - 1) - 1) = C 0

end Audit.A1998s3
