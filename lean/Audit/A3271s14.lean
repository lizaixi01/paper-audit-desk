import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3271s14

noncomputable def larsNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i, v i ^ 2)

noncomputable def larsS {n m : ℕ} (y : Fin n → ℝ)
    (X : (Fin m → ℝ) → (Fin n → ℝ)) (β : Fin m → ℝ) : ℝ :=
  larsNorm (fun i => y i - (X β) i) ^ 2

noncomputable def larsT {m : ℕ} (β : Fin m → ℝ) : ℝ :=
  ∑ j, |β j|

noncomputable def larsR (S T : ℝ → ℝ) : ℝ :=
  -deriv S 0 / deriv T 0

noncomputable def larsL {n m : ℕ} (X : (Fin m → ℝ) → (Fin n → ℝ))
    (d : Fin m → ℝ) (dplus : ℝ) : ℝ :=
  larsNorm (fun i => (X d) i / dplus)

def claim_1 : Prop :=
  ∀ (n m : ℕ) (A1 A0 : Finset (Fin m))
    (y : Fin n → ℝ) (X : (Fin m → ℝ) → (Fin n → ℝ))
    (β d : Fin m → ℝ) (C : ℝ),
    let A2 := (A1 ∪ A0)ᶜ
    let S : ℝ → ℝ := fun γ => larsS y X (fun j => β j + γ * d j)
    let T : ℝ → ℝ := fun γ => larsT (fun j => β j + γ * d j)
    let dplus := ∑ j ∈ A1 ∪ A0, d j
    (deriv T 0 ≠ 0 ∧
      larsR S T ≤ 2 * C ∧
      (larsR S T = 2 * C → ∀ j ∈ A2, d j = 0) ∧
      (∀ j ∈ A2, d j = 0 →
        ∀ γ, S γ - S 0 =
          -2 * C * (T γ - T 0) +
            (larsL X d dplus) ^ 2 * (T γ - T 0) ^ 2))

end Audit.A3271s14
