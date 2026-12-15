import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s5

def eta {K : Type} [Field K] [Fintype K] [DecidableEq K] (a : K) : ℤ :=
  if a = 0 then 0 else if ∃ b : K, b * b = a then 1 else -1

def cDelta {K : Type} [Field K] [Fintype K] [DecidableEq K] (d : ℕ) (c b : K) : ℕ :=
  (Finset.univ.filter fun x : K => (x + 1) ^ d - c * x ^ d = b).card

def cOmega {K : Type} [Field K] [Fintype K] [DecidableEq K] (d i : ℕ) (c : K) : ℕ :=
  (Finset.univ.filter fun b : K => cDelta d c b = i).card

def ellCount {K : Type} [Field K] [Fintype K] [DecidableEq K] (c : K) : ℕ :=
  (Finset.univ.filter fun xy : K × K => xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - c ^ 2)).card

def aTrace {K : Type} [Field K] [Fintype K] [DecidableEq K] (c : K) : ℤ :=
  ((ellCount c : ℤ) + 1) - ((Fintype.card K : ℤ) + 1)

def claim_1 : Prop :=
  ∀ (p n : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Nat.Prime p → Odd p → 1 ≤ n → CharP K p → Fintype.card K = p ^ n →
    ∀ c : K, c ≠ 0 → c ≠ 1 → c ≠ -1 →
    eta (-1 : K) = 1 → eta (1 - c) = 1 → eta (1 + c) = -1 →
    let d : ℕ := (p ^ n + 1) / 2
    let a : ℚ := (aTrace c : ℚ)
    let q : ℚ := (p : ℚ) ^ n
    let w0 : ℚ := (cOmega d 0 c : ℚ)
    let w1 : ℚ := (cOmega d 1 c : ℚ)
    let w2 : ℚ := (cOmega d 2 c : ℚ)
    let w3 : ℚ := (cOmega d 3 c : ℚ)
    let w4 : ℚ := (cOmega d 4 c : ℚ)
    w1 = (1 / 4) * (q + a + 1) +
      (if eta (2 : K) = 1 ∧ eta c = 1 then (2 : ℚ)
       else if eta c = -1 then 1
       else if eta (2 : K) = -1 ∧ eta c = 1 then 0
       else 0) ∧
    w2 = (1 / 4) * (q - a - 7) ∧
    w3 = (if eta c = -1 then (1 : ℚ) else if eta c = 1 then 0 else 0) ∧
    w4 = (1 / 16) * (q + a - 3 - 4 * (eta (2 : K) : ℚ) * (1 + (eta c : ℚ))) ∧
    w0 = q - (w1 + w2 + w3 + w4)

end Audit.A3774s5
