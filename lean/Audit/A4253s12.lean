import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4253s12

open scoped BigOperators

noncomputable def crossCount {v n : ℕ} (G : SimpleGraph (Fin v × Fin n))
    (i j : Fin v) : ℕ := by
  classical
  exact ((Finset.univ ×ˢ Finset.univ).filter
    (fun p => G.Adj (i, p.1) (j, p.2))).card

noncomputable def crossDensity {v n : ℕ} (G : SimpleGraph (Fin v × Fin n))
    (i j : Fin v) (W₁ W₂ : Finset (Fin n)) : ℝ := by
  classical
  exact (((W₁ ×ˢ W₂).filter (fun p => G.Adj (i, p.1) (j, p.2))).card : ℝ) /
    ((W₁.card : ℝ) * (W₂.card : ℝ))

def regularPair {v n : ℕ} (ε : ℝ) (G : SimpleGraph (Fin v × Fin n))
    (i j : Fin v) : Prop :=
  ∀ W₁ W₂ : Finset (Fin n),
    ε * (n : ℝ) ≤ (W₁.card : ℝ) → ε * (n : ℝ) ≤ (W₂.card : ℝ) →
      crossDensity G i j W₁ W₂ - crossDensity G i j Finset.univ Finset.univ ≤ ε

def blowupClass {v n : ℕ} (H : SimpleGraph (Fin v)) (m : ℕ) (ε : ℝ)
    (G : SimpleGraph (Fin v × Fin n)) : Prop :=
  (∀ x y : Fin v × Fin n, G.Adj x y → x.1 ≠ y.1 ∧ H.Adj x.1 y.1) ∧
  (∀ i j : Fin v, i < j → H.Adj i j → crossCount G i j = m) ∧
  (∀ i j : Fin v, i < j → H.Adj i j → regularPair ε G i j)

def canonicalCopy {v n : ℕ} (H : SimpleGraph (Fin v))
    (G : SimpleGraph (Fin v × Fin n)) : Prop :=
  ∃ f : Fin v → Fin n,
    ∀ i j : Fin v, H.Adj i j → G.Adj (i, f i) (j, f j)

def claim_1 : Prop :=
  ∀ (v : ℕ) (H : SimpleGraph (Fin v)), ∀ d : ℝ, 0 < d →
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀ ≤ n → ∀ m : ℕ, d * (n : ℝ) ^ 2 ≤ (m : ℝ) →
        ∀ G : SimpleGraph (Fin v × Fin n),
          blowupClass H m ε G → canonicalCopy H G

end Audit.A4253s12
