import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s6

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (q : V) (Q L : Matrix V V ℚ),
    Q.mulVec (fun _ => 1) = 0 →
    Q * L * Q = Q →
    Q * L = 1 - Matrix.vecMulVec (fun _ => 1) (Pi.single q 1) →
    ∃ g : V → ℚ,
      (∀ v, ∑ p, Q v p * g p =
        (1 : ℚ) - (Fintype.card V : ℚ) * (if v = q then 1 else 0)) ∧
      g q = 0 ∧
      (∀ h : V → ℚ,
        (∀ v, ∑ p, Q v p * h p =
          (1 : ℚ) - (Fintype.card V : ℚ) * (if v = q then 1 else 0)) →
        h q = 0 → h = g) ∧
      (∀ v, g v = ∑ p, L p v) ∧
      (∀ D : V → ℤ,
        (∑ v, ∑ p, L v p *
          ((D p : ℚ) - ((∑ w, D w : ℤ) : ℚ) *
            (if p = q then 1 else 0))) =
        ∑ v, g v * (D v : ℚ)) ∧
      (∀ D : V → ℤ,
        (∑ v, ∑ p, L v p *
          ((D p : ℚ) - ((∑ w, D w : ℤ) : ℚ) *
            (if p = q then 1 else 0))) =
        ∑ v, ∑ p, L p v * (D v : ℚ)) ∧
      (∀ D : V → ℤ,
        (∀ v, v ≠ q → 0 ≤ D v) →
        0 ≤ ∑ v, ∑ p, L v p *
          ((D p : ℚ) - ((∑ w, D w : ℤ) : ℚ) *
            (if p = q then 1 else 0)))

end Audit.A3560s6
