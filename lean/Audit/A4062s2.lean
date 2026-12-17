import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4062s2

open scoped Classical

noncomputable def eta {F : Type} [Field F] (x : F) : ℤ :=
  if x = 0 then 0 else if (∃ y : F, y * y = x) then 1 else -1

noncomputable def cDelta {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (q : ℕ) (c b : F) : ℕ :=
  let d : ℕ := (q + 1) / 2
  Finset.card (Finset.univ.filter (fun x : F => (x + 1) ^ d - c * x ^ d = b))

noncomputable def cOmega {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (q : ℕ) (c : F) (i : ℕ) : ℕ :=
  Finset.card (Finset.univ.filter (fun b : F => cDelta q c b = i))

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
    let q : ℕ := Fintype.card F
    Odd q →
      let c : F := -1
      (eta (-1 : F) = 1 →
        cOmega q c 0 = (q - 1) / 2 ∧
        cOmega q c 1 = (q - 3) / 2 ∧
        cOmega q c ((q + 3) / 4) = 2 ∧
        ∀ i : ℕ, cOmega q c i ≠ 0 → i = 0 ∨ i = 1 ∨ i = (q + 3) / 4) ∧
      (eta (-1 : F) = -1 →
        cOmega q c 0 = (3 * q - 5) / 4 ∧
        cOmega q c 2 = (q - 3) / 4 ∧
        cOmega q c ((q + 1) / 4) = 1 ∧
        cOmega q c ((q + 5) / 4) = 1 ∧
        ∀ i : ℕ, cOmega q c i ≠ 0 →
          i = 0 ∨ i = 2 ∨ i = (q + 1) / 4 ∨ i = (q + 5) / 4)

end Audit.A4062s2
