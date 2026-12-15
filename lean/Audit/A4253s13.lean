import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4253s13

open scoped BigOperators

noncomputable def edgesWithin {v : ℕ} (H : SimpleGraph (Fin v))
    (U : Finset (Fin v)) : ℕ := by
  classical
  exact ((U ×ˢ U).filter (fun p => p.1 < p.2 ∧ H.Adj p.1 p.2)).card

noncomputable def twoDensity {v : ℕ} (H : SimpleGraph (Fin v)) : ℝ :=
  sSup {r : ℝ | ∃ U : Finset (Fin v), 3 ≤ U.card ∧
    r = (edgesWithin H U : ℝ) / ((U.card : ℝ) - 2)}

noncomputable def crossCount {v n : ℕ} (E : Finset (Sym2 (Fin v × Fin n)))
    (i j : Fin v) : ℕ := by
  classical
  exact ((Finset.univ ×ˢ Finset.univ).filter
    (fun p => s((i, p.1), (j, p.2)) ∈ E)).card

noncomputable def crossDensity {v n : ℕ} (E : Finset (Sym2 (Fin v × Fin n)))
    (i j : Fin v) (W₁ W₂ : Finset (Fin n)) : ℝ := by
  classical
  exact (((W₁ ×ˢ W₂).filter (fun p => s((i, p.1), (j, p.2)) ∈ E)).card : ℝ) /
    ((W₁.card : ℝ) * (W₂.card : ℝ))

def regularPair {v n : ℕ} (ε p : ℝ) (E : Finset (Sym2 (Fin v × Fin n)))
    (i j : Fin v) : Prop :=
  ∀ W₁ W₂ : Finset (Fin n),
    ε * (n : ℝ) ≤ (W₁.card : ℝ) → ε * (n : ℝ) ≤ (W₂.card : ℝ) →
      crossDensity E i j W₁ W₂ - crossDensity E i j Finset.univ Finset.univ ≤ ε * p

def klrGraph {v n : ℕ} (H : SimpleGraph (Fin v)) (m : ℕ) (p ε : ℝ)
    (E : Finset (Sym2 (Fin v × Fin n))) : Prop :=
  (∀ e ∈ E, ∃ i j : Fin v, i ≠ j ∧ H.Adj i j ∧
    ∃ a b : Fin n, e = s((i, a), (j, b))) ∧
  (∀ i j : Fin v, i < j → H.Adj i j →
    crossCount E i j = m ∧ regularPair ε p E i j)

def canonicalCopy {v n : ℕ} (H : SimpleGraph (Fin v))
    (E : Finset (Sym2 (Fin v × Fin n))) : Prop :=
  ∃ f : Fin v → Fin n,
    ∀ i j : Fin v, H.Adj i j → s((i, f i), (j, f j)) ∈ E

noncomputable def badCount {v n : ℕ} (H : SimpleGraph (Fin v)) (m : ℕ)
    (p ε : ℝ) : ℕ := by
  classical
  exact (((Finset.univ : Finset (Sym2 (Fin v × Fin n))).powerset).filter
    (fun E => klrGraph H m p ε E ∧ ¬ canonicalCopy H E)).card

def claim_1 : Prop :=
  ∀ (v : ℕ) (H : SimpleGraph (Fin v)), ∀ β : ℝ, 0 < β →
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 0 < n₀ ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ n : ℕ, n₀ ≤ n → ∀ m : ℕ,
        C * (n : ℝ) ^ (2 - 1 / twoDensity H) ≤ (m : ℝ) →
        (badCount (n := n) H m ((m : ℝ) / (n : ℝ) ^ 2) ε : ℝ) ≤
          (β : ℝ) ^ m * ((n : ℝ) ^ 2) ^ edgesWithin H Finset.univ

end Audit.A4253s13
