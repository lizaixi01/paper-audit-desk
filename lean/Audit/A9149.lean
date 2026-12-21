import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9149

def mgrsGenerator {F : Type} [Field F] (k t : ℕ) (alpha : Fin k → F)
    (v : Fin (k + 1) → F) (eta : F) : Matrix (Fin k) (Fin (k + 1)) F :=
  Matrix.of fun i j =>
    if hj : j.val < k then v j * alpha ⟨j.val, hj⟩ ^ i.val
    else if i.val = 0 then v j
    else if i.val = t then v j * eta
    else 0

noncomputable def mgrsHullDimension {F : Type} [Field F] {k : ℕ}
    (G : Matrix (Fin k) (Fin (k + 1)) F) : ℕ :=
  k - Matrix.rank (G * G.transpose)

def mgrsGeneratorWithZero {F : Type} [Field F] (k t : ℕ) (alpha : Fin (k + 1) → F)
    (v : Fin (k + 2) → F) (eta : F) : Matrix (Fin k) (Fin (k + 2)) F :=
  Matrix.of fun i j =>
    if hj : j.val < k + 1 then v j * alpha ⟨j.val, hj⟩ ^ i.val
    else if i.val = 0 then v j
    else if i.val = t then v j * eta
    else 0

noncomputable def mgrsHullDimensionWithZero {F : Type} [Field F] {k : ℕ}
    (G : Matrix (Fin k) (Fin (k + 2)) F) : ℕ :=
  k - Matrix.rank (G * G.transpose)

def claim_1 : Prop := by
  classical
  exact ∀ (q p m k t : ℕ) (F : Type) [Field F] [Fintype F] [CharP F p],
    Nat.Prime p → Odd p → 0 < m → q = p ^ m → Fintype.card F = q →
    k ∣ q - 1 → 0 < k → 1 ≤ t → t ≤ k - 1 →
    ∀ (gamma eta : F) (v : Fin (k + 2) → F) (delta : ℕ),
      orderOf gamma = q - 1 → (∀ j, v j ≠ 0) → 1 ≤ delta → delta ≤ q - 1 →
      let alpha : Fin (k + 1) → F := fun i =>
        if i.val = 0 then 0 else gamma ^ (delta * k) * gamma ^ ((q - 1) / k * i.val)
      let G := mgrsGeneratorWithZero k t alpha v eta
      let A := gamma ^ (delta * k) * (k : F) + eta ^ 2
      let B := gamma ^ (delta * k) * (k : F) + (k : F) * eta ^ 2 / (k + 2 : F)
      mgrsHullDimensionWithZero G =
        if (k = 2 * t ∧ ¬ p ∣ k + 2 ∧ A ≠ 0 ∧ B = 0) ∨ (k ≠ 2 * t ∧ p ∣ k + 2) then 1
        else if (k = 2 * t ∧ p ∣ k + 2) ∨ (k = 2 * t ∧ A = 0) ∨
            (k = 2 * t ∧ ¬ p ∣ k + 2 ∧ A ≠ 0 ∧ B ≠ 0) ∨
            (k ≠ 2 * t ∧ p ∣ k + 2) then 0
        else 0

end Audit.A9149
