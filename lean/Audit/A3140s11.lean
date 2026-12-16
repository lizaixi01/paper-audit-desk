import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s11

def traceFun (p m : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] (x : F) : F :=
  ∑ i ∈ Finset.range m, x ^ (p ^ i)

def weightOfCodeword (p m : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (D : Finset F) (b : F) : ℕ :=
  (D.filter (fun d => traceFun p m F (b * d) ≠ 0)).card

def weightCount (p m : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (D : Finset F) (w : ℕ) : ℕ :=
  (Finset.univ.filter (fun b : F => weightOfCodeword p m F D b = w)).card

def claim_1 : Prop :=
  ∀ (p m : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] [Fact (Nat.Prime p)] [CharP F p],
    Odd p → 0 < m → Even m →
    Fintype.card F = p ^ m →
    ∀ (c : F), c + c ^ (p ^ (m / 2)) ≠ 0 →
    let D := Finset.univ.filter (fun x : F => x ≠ 0 ∧ traceFun p m F (c * x ^ (p ^ (m / 2) + 1)) = 0)
    D.card = p ^ (m - 1) - (p - 1) * p ^ ((m - 2) / 2) - 1 ∧
    weightCount p m F D 0 = 1 ∧
    weightCount p m F D ((p - 1) * p ^ (m - 2)) =
      p ^ (m - 1) - (p - 1) * p ^ ((m - 2) / 2) - 1 ∧
    weightCount p m F D ((p - 1) * (p ^ (m - 2) - p ^ ((m - 2) / 2))) =
      (p - 1) * (p ^ (m - 1) + p ^ ((m - 2) / 2)) ∧
    ∀ w : ℕ, w ≠ 0 → w ≠ (p - 1) * p ^ (m - 2) →
      w ≠ (p - 1) * (p ^ (m - 2) - p ^ ((m - 2) / 2)) → weightCount p m F D w = 0

end Audit.A3140s11
