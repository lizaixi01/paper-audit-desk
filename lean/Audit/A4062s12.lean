import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4062s12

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

noncomputable def ecard {F : Type} [Field F] [Fintype F] [DecidableEq F] (c : F) : ℤ :=
  1 + ((Finset.univ.product (Finset.univ : Finset F)).filter
    (fun p : F × F => p.2 ^ 2 = p.1 * (p.1 - 1) * (p.1 - c ^ 2))).card

noncomputable def aTrace {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (q : ℕ) (c : F) : ℤ :=
  ecard c - ((q : ℤ) + 1)

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
    let q : ℕ := Fintype.card F
    Odd q →
      ∀ c : F, c ≠ 0 → c ≠ 1 → c ≠ -1 →
        eta (-1 : F) = -1 → eta (1 - c) = -1 → eta (1 + c) = 1 →
          (cOmega q c 0 : ℤ) =
            (3 * (q : ℤ) + aTrace q c + 3 + 4 * eta (2 : F)) / 8 ∧
          (cOmega q c 1 : ℤ) = ((q : ℤ) - aTrace q c + 1) / 4 ∧
          (cOmega q c 2 : ℤ) =
            (3 * (q : ℤ) + aTrace q c - 5 - 4 * eta (2 : F)) / 8

end Audit.A4062s12
