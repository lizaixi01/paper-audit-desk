import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s5

noncomputable def claimInputCorr (P N1 : ℕ) (x : Fin P → Fin N1 → ℝ) :
    Matrix (Fin N1) (Fin N1) ℝ :=
  fun i j => (Finset.univ : Finset (Fin P)).sum (fun μ : Fin P => x μ i * x μ j)

noncomputable def claimCrossCorr (P N1 N3 : ℕ)
    (x : Fin P → Fin N1 → ℝ) (y : Fin P → Fin N3 → ℝ) :
    Matrix (Fin N3) (Fin N1) ℝ :=
  fun i j => (Finset.univ : Finset (Fin P)).sum (fun μ : Fin P => y μ i * x μ j)

noncomputable def claimOrthog {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Matrix.transpose Q * Q = 1 ∧ Q * Matrix.transpose Q = 1

noncomputable def claimRectDiag (m n : ℕ) (s : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun i j => if i.val = j.val then s j else 0

def claim_1 : Prop :=
  ∀ (P N1 N3 : ℕ)
    (x : Fin P → Fin N1 → ℝ)
    (y : Fin P → Fin N3 → ℝ),
    claimInputCorr P N1 x = 1 →
    ∃ (U : Matrix (Fin N3) (Fin N3) ℝ)
      (V : Matrix (Fin N1) (Fin N1) ℝ)
      (s : Fin N1 → ℝ),
      claimOrthog U ∧
      claimOrthog V ∧
      (∀ α : Fin N1, 0 ≤ s α) ∧
      (∀ α β : Fin N1, α.val ≤ β.val → s β ≤ s α) ∧
      (∀ α : Fin N1, N3 ≤ α.val → s α = 0) ∧
      claimCrossCorr P N1 N3 x y =
        U * claimRectDiag N3 N1 s * Matrix.transpose V ∧
      (∀ i : Fin N3, ∀ j : Fin N1,
        claimCrossCorr P N1 N3 x y i j =
          (Finset.univ : Finset (Fin N1)).sum
            (fun α : Fin N1 =>
              s α *
                (if h : α.val < N3 then U i ⟨α.val, h⟩ else 0) *
                V j α))

end Audit.A10265s5
