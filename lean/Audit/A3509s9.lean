import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3509s9

noncomputable def deltaAux {F : Type*} [Field F] [CharP F 2]
    (d : ℕ → F) (B : ℕ → Polynomial F) :
    ℕ → ℕ → ℕ → Polynomial F
  | 0, _, m => Polynomial.C (d m)
  | fuel + 1, i, m =>
      Polynomial.C (d m) + B i * deltaAux d B fuel (i + 1) (m + 2 ^ i)

noncomputable def delta {F : Type*} [Field F] [CharP F 2]
    (d : ℕ → F) (B : ℕ → Polynomial F) (r i m : ℕ) : Polynomial F :=
  deltaAux d B (r - i) i m

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [CharP F 2]
    (r : ℕ) (d : ℕ → F) (B : ℕ → Polynomial F)
    (i m : ℕ),
    i < r →
    (∀ j < r, (B j).natDegree < 2 ^ j) →
    m < 2 ^ r →
      (delta d B r i m).natDegree < 2 ^ r / 2 ^ i

end Audit.A3509s9
