import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4062s6

noncomputable def quadChar {K : Type} [Field K] (a : K) : ℤ := by
  classical
  exact if a = 0 then 0 else if IsSquare a then 1 else -1

noncomputable def cDelta {K : Type} [Field K] [Fintype K] (d : ℕ) (c b : K) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x : K => (x + 1) ^ d - c * x ^ d = b)).card

noncomputable def cOmega {K : Type} [Field K] [Fintype K] (d : ℕ) (c : K) (i : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun b : K => cDelta d c b = i)).card

noncomputable def ellCard {K : Type} [Field K] [Fintype K] (c : K) : ℕ := by
  classical
  exact 1 + (Finset.univ.filter (fun pt : K × K => pt.2 ^ 2 = pt.1 * (pt.1 - 1) * (pt.1 - c ^ 2))).card

noncomputable def aTrace {K : Type} [Field K] [Fintype K] (c : K) : ℤ :=
  (ellCard c : ℤ) - ((Fintype.card K : ℤ) + 1)

def claim_1 : Prop :=
  ∀ (p n : ℕ), p.Prime → p ≠ 2 → 1 ≤ n →
    ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = p ^ n →
      ∀ (c : K), c ≠ 0 → c ≠ 1 → c ≠ -1 →
        quadChar (-1 : K) = 1 →
        quadChar (1 - c) = -1 →
        quadChar (1 + c) = 1 →
        let d : ℕ := (p ^ n + 1) / 2
        let q : ℚ := (p ^ n : ℚ)
        let a : ℚ := (aTrace c : ℚ)
        let e2 : ℤ := quadChar (2 : K)
        let ec : ℤ := quadChar c
        (cOmega d c 1 : ℚ) = (1 / 4 : ℚ) * (q + a + 1) +
          (if e2 = 1 ∧ ec = 1 then (0 : ℚ) else if ec = -1 then (1 : ℚ) else (2 : ℚ)) ∧
        (cOmega d c 2 : ℚ) = (1 / 4 : ℚ) * (q - a - 7) ∧
        (cOmega d c 3 : ℚ) = (if e2 = 1 ∧ ec = 1 then (2 : ℚ) else if ec = -1 then (1 : ℚ) else (0 : ℚ)) ∧
        (cOmega d c 4 : ℚ) = (1 / 16 : ℚ) * (q + a - 3 + 4 * (e2 : ℚ) * (1 + (ec : ℚ))) ∧
        (cOmega d c 0 : ℚ) = q - ((cOmega d c 1 : ℚ) + (cOmega d c 2 : ℚ) + (cOmega d c 3 : ℚ) + (cOmega d c 4 : ℚ))

end Audit.A4062s6
