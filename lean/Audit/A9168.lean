import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9168

def mgrsFlexGenerator {F : Type} [Field F] (k n t : ℕ) (alpha : Fin n → F)
    (v : Fin (n + 1) → F) (eta : F) : Matrix (Fin k) (Fin (n + 1)) F :=
  Matrix.of fun i j =>
    if hj : j.val < n then v j * alpha ⟨j.val, hj⟩ ^ i.val
    else if i.val = 0 then v j else if i.val = t then v j * eta else 0

noncomputable def mgrsFlexHermitianHullDim {F : Type} [Field F] {k n : ℕ}
    (q : ℕ) (G : Matrix (Fin k) (Fin (n + 1)) F) : ℕ :=
  k - Matrix.rank (Matrix.of fun i j => ∑ l : Fin (n + 1), G i l * (G j l) ^ q)

def claim_1 : Prop := by
  classical
  exact ∀ (q p r k m δ : ℕ) (F : Type) [Field F] [Fintype F] [CharP F p],
    Nat.Prime p → Odd p → 0 < r → q = p ^ r → Fintype.card F = q ^ 2 →
    0 < k → 0 < m → 1 ≤ δ → δ ≤ k - 1 → δ ≤ m →
    q ≥ 2 * k - 2 * δ + 1 → k - δ ≤ m → m ≤ q - 1 - (k - δ) →
    ∃ (t : ℕ) (alpha : Fin (m * (q + 1)) → F)
      (v : Fin (m * (q + 1) + 1) → F) (eta : F),
      1 ≤ t ∧ t ≤ k - 1 ∧ (∀ i j, i ≠ j → alpha i ≠ alpha j) ∧
      (∀ j, v j ≠ 0) ∧
      let G := mgrsFlexGenerator k (m * (q + 1)) t alpha v eta
      if δ = 1 then mgrsFlexHermitianHullDim q G = 0 ∨ mgrsFlexHermitianHullDim q G = 1
      else mgrsFlexHermitianHullDim q G = δ - 2

end Audit.A9168
