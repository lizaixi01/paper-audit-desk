import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9152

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
  exact ∀ (q p m k s t : ℕ) (F : Type) [Field F] [Fintype F] [CharP F p],
    Nat.Prime p → Odd p → 0 < m → q = p ^ m → Fintype.card F = q →
    k ∣ q - 1 → 0 < k → t < k →
    ∀ (gamma eta : F) (v : Fin (2 * k + 1) → F),
      orderOf gamma = q - 1 → (∀ j, v j ≠ 0) →
      1 ≤ s → s ≤ q - 1 → 1 ≤ t → t ≤ q - 1 → s ≠ t →
      ¬ ((q - 1) / k ∣ Nat.dist s t) →
      padicValNat 2 (Nat.dist s t) + padicValNat 2 k + 1 ≠ padicValNat 2 (q - 1) →
      let alpha : Fin (2 * k) → F := fun i =>
        if hi : i.val < k then gamma ^ (s * k) * gamma ^ (((q - 1) / k) * (i.val + 1))
        else gamma ^ (t * k) * gamma ^ (((q - 1) / k) * (i.val - k + 1))
      let G := mgrsGeneratorMany k (2 * k) t alpha v eta
      let delta2 := (gamma ^ (s * k) + gamma ^ (t * k)) * (k : F)
      let A := delta2 + eta ^ 2
      let B := delta2 + (2 * k : F) * eta ^ 2 / (2 * k + 1 : F)
      mgrsHullDimensionMany G =
        if (k = 2 * t ∧ ¬ p ∣ 2 * k + 1 ∧ A ≠ 0 ∧ B = 0) ∨
            (k ≠ 2 * t ∧ ¬ p ∣ 2 * k + 1) then 1
        else if (k = 2 * t ∧ p ∣ 2 * k + 1) ∨
            (k = 2 * t ∧ A = 0) ∨
            (k = 2 * t ∧ ¬ p ∣ 2 * k + 1 ∧ A ≠ 0 ∧ B ≠ 0) ∨
            (k ≠ 2 * t ∧ p ∣ 2 * k + 1) then 0
        else 0

end Audit.A9152
