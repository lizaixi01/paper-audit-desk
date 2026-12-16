import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2708s17

open Classical

noncomputable def compSize {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun w => G.Reachable v w)).card

noncomputable def N_eq {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun v => compSize G v = k)).card

noncomputable def N_ge {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun v => k ≤ compSize G v)).card

noncomputable def L1 {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Finset.univ.sup (fun v => compSize G v)

def eventC (ℓ n : ℕ) (G : ℕ → SimpleGraph (Fin n)) (α : ℝ) : Prop :=
  0 < α ∧ α ≤ 1 ∧
  ∀ m : ℕ, m ≤ n ^ 2 →
  ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (α / 16) * ((n : ℝ) / Real.log (n : ℝ)) →
  (N_ge (G m) k : ℝ) ≥ α * (n : ℝ) →
  (L1 (G (m + Nat.ceil ((4 / α ^ (ℓ - 1)) * ((n : ℝ) / (k : ℝ))))) : ℝ) >
    (α / (ℓ : ℝ) ^ 2) * (n : ℝ)

def claim_1 : Prop :=
  ∀ ℓ : ℕ, ℓ ≥ 2 →
  ∃ n0 : ℕ, ∀ n ≥ n0,
  ∀ G : ℕ → SimpleGraph (Fin n),
    G 0 = ⊥ →
    eventC ℓ n G 1 →
    N_eq (G 0) 1 = n ∧ (L1 (G (4 * n)) : ℝ) ≥ (n : ℝ) / (ℓ : ℝ) ^ 2

end Audit.A2708s17
