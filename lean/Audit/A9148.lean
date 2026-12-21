import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9148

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

noncomputable def claim_1 : Prop := by
  classical
  exact ∀ (q p m k t : ℕ) (F : Type) [Field F] [Fintype F] [CharP F p],
    Nat.Prime p → Odd p → 0 < m → q = p ^ m → Fintype.card F = q →
    k ∣ q - 1 → 0 < k → 1 ≤ t → t ≤ k - 1 →
    ∀ (gamma eta : F) (v : Fin (k + 1) → F) (delta : ℕ),
      orderOf gamma = q - 1 → (∀ j, v j ≠ 0) → 1 ≤ delta → delta ≤ q - 1 →
      let alpha : Fin k → F := fun i => gamma ^ ((q - 1) / k * (i.val + 1))
      let G := mgrsGenerator k t (fun i => gamma ^ (delta * k) * alpha i) v eta
      mgrsHullDimension G =
        if k = 2 * t ∧ ¬ p ∣ k + 1 ∧
            (gamma ^ (delta * k) * (k : F) + eta ^ 2) ≠ 0 ∧
            gamma ^ (delta * k) * (k : F) + (k : F) * eta ^ 2 / (k + 1 : F) = 0 then 1
        else if (k = 2 * t ∧ p ∣ k + 1) ∨
            (k = 2 * t ∧ gamma ^ (delta * k) * (k : F) + eta ^ 2 = 0) ∨
            (k = 2 * t ∧ ¬ p ∣ k + 1 ∧
              (gamma ^ (delta * k) * (k : F) + eta ^ 2) ≠ 0 ∧
              gamma ^ (delta * k) * (k : F) + (k : F) * eta ^ 2 / (k + 1 : F) ≠ 0) ∨
            (k ≠ 2 * t ∧ p ∣ k + 1) then 0 else 0

end Audit.A9148
