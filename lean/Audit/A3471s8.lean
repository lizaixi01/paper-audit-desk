import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3471s8

noncomputable def lpn (p : ℝ) {d : ℕ} (v : Fin d → ℝ) : ℝ := (∑ i, |v i| ^ p) ^ (1 / p)

noncomputable def dotp {d : ℕ} (w v : Fin d → ℝ) : ℝ := ∑ i, w i * v i

def coversL {d n : ℕ} (x : Fin n → (Fin d → ℝ)) (a q γ : ℝ)
    (F : Set ((Fin d → ℝ) → ℝ)) : Prop :=
  ∀ w : Fin d → ℝ, lpn q w ≤ a → ∃ f ∈ F, ∀ i, |dotp w (x i) - f (x i)| ≤ γ

noncomputable def Ncov {d n : ℕ} (x : Fin n → (Fin d → ℝ)) (a q γ : ℝ) : ℕ :=
  sInf {k : ℕ | ∃ F : Set ((Fin d → ℝ) → ℝ),
    F.Finite ∧ Nat.card F ≤ k ∧ coversL x a q γ F}

noncomputable def log2 (t : ℝ) : ℝ := Real.log t / Real.log 2

def claim_1 : Prop :=
  ∀ (d n : ℕ) (p q a b : ℝ),
    2 ≤ p →
    1 / p + 1 / q = 1 →
    ∀ x : Fin n → (Fin d → ℝ),
      (∀ i, lpn p (x i) ≤ b) →
      ∀ γ : ℝ, 0 < γ →
        log2 (Ncov x a q γ : ℝ) ≤
          36 * (p - 1) * (a ^ 2 * b ^ 2) / γ ^ 2 *
            log2 (2 * (Nat.ceil (4 * a * b / γ + 2) : ℝ) + 1)

end Audit.A3471s8
