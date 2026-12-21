import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9153

def mgrsGeneratorMany {F : Type} [Field F] (k n t : ℕ) (alpha : Fin n → F)
    (v : Fin (n + 1) → F) (eta : F) : Matrix (Fin k) (Fin (n + 1)) F :=
  Matrix.of fun i j =>
    if hj : j.val < n then v j * alpha ⟨j.val, hj⟩ ^ i.val
    else if i.val = 0 then v j
    else if i.val = t then v j * eta
    else 0

noncomputable def mgrsHullDimensionMany {F : Type} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin (n + 1)) F) : ℕ :=
  k - Matrix.rank (G * G.transpose)

def claim_1 : Prop := by
  classical
  exact ∀ (q p m k s t μ : ℕ) (F : Type) [Field F] [Fintype F] [CharP F p],
    Nat.Prime p → Odd p → 0 < m → q = p ^ m → Fintype.card F = q →
    Nat.Coprime (3 * k) q → k ∣ q - 1 → 2 ≤ k → t ≤ k - 1 →
    1 ≤ μ → μ ≤ q - 1 → 1 ≤ s → s ≤ q - 1 → 1 ≤ t → t ≤ q - 1 → s ≠ t →
    q - 1 ≠ k → q - 1 ≠ 2 * k → q - 1 ≠ 3 * k →
    ∀ (gamma eta : F) (v : Fin (3 * k + 1) → F),
      orderOf gamma = q - 1 → (∀ j, v j ≠ 0) →
      let alpha : Fin (3 * k) → F := fun i =>
        if hi : i.val < k then gamma ^ (μ * k) * gamma ^ (((q - 1) / k) * (i.val + 1))
        else if hi : i.val < 2 * k then
          gamma ^ ((μ + 1) * k) * gamma ^ (((q - 1) / k) * (i.val - k + 1))
        else gamma ^ ((μ + 2) * k) * gamma ^ (((q - 1) / k) * (i.val - 2 * k + 1))
      let G := mgrsGeneratorMany k (3 * k) t alpha v eta
      let deltaMu := (gamma ^ (μ * k) + gamma ^ ((μ + 1) * k) + gamma ^ ((μ + 2) * k)) * (k : F)
      mgrsHullDimensionMany G =
        if (k = 2 * t ∧ ¬ p ∣ 3 * k + 1 ∧ deltaMu + eta ^ 2 ≠ 0 ∧
            deltaMu + (3 * k : F) * eta ^ 2 / (3 * k + 1 : F) = 0) ∨
            (k ≠ 2 * t ∧ ¬ p ∣ 3 * k + 1) then 1
        else if (k = 2 * t ∧ p ∣ 3 * k + 1) ∨
            (k = 2 * t ∧ deltaMu + eta ^ 2 = 0) ∨
            (k = 2 * t ∧ ¬ p ∣ 3 * k + 1 ∧ deltaMu + eta ^ 2 ≠ 0 ∧
              deltaMu + (3 * k : F) * eta ^ 2 / (3 * k + 1 : F) ≠ 0) ∨
            (k ≠ 2 * t ∧ p ∣ 3 * k + 1) then 0 else 0

end Audit.A9153
