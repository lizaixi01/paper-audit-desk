import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4253s11

open scoped BigOperators

noncomputable def edgesWithin {n : ℕ} (G : SimpleGraph (Fin n))
    (W : Finset (Fin n)) : ℕ := by
  classical
  exact ((W ×ˢ W).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card

noncomputable def densityWithin {n : ℕ} (G : SimpleGraph (Fin n))
    (W : Finset (Fin n)) : ℝ :=
  (edgesWithin G W : ℝ) / (Nat.choose W.card 2 : ℝ)

noncomputable def betweenCount {n : ℕ} (G : SimpleGraph (Fin n))
    (W₁ W₂ : Finset (Fin n)) : ℕ := by
  classical
  exact ((W₁ ×ˢ W₂).filter (fun p => G.Adj p.1 p.2)).card

noncomputable def densityBetween {n : ℕ} (G : SimpleGraph (Fin n))
    (W₁ W₂ : Finset (Fin n)) : ℝ :=
  (betweenCount G W₁ W₂ : ℝ) / ((W₁.card : ℝ) * (W₂.card : ℝ))

def upperUniform {n : ℕ} (η p K : ℝ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ W : Finset (Fin n), η * (n : ℝ) ≤ (W.card : ℝ) →
    densityWithin G W ≤ K * p

def regularPair {n : ℕ} (ε p : ℝ) (G : SimpleGraph (Fin n))
    (V₁ V₂ : Finset (Fin n)) : Prop :=
  ∀ W₁ W₂ : Finset (Fin n), W₁ ⊆ V₁ → W₂ ⊆ V₂ →
    ε * (V₁.card : ℝ) ≤ (W₁.card : ℝ) →
    ε * (V₂.card : ℝ) ≤ (W₂.card : ℝ) →
      densityBetween G W₁ W₂ - densityBetween G V₁ V₂ ≤ ε * p

noncomputable def irregularCount {n r : ℕ} (ε p : ℝ)
    (G : SimpleGraph (Fin n)) (c : Fin n → Fin r) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin r × Fin r)).filter (fun ij =>
    ij.1 < ij.2 ∧ ¬ regularPair ε p G
      (Finset.univ.filter (fun x => c x = ij.1))
      (Finset.univ.filter (fun x => c x = ij.2)))).card

def regularPartition {n r : ℕ} (ε p : ℝ) (G : SimpleGraph (Fin n))
    (c : Fin n → Fin r) : Prop :=
  (∀ i j : Fin r,
    ((Finset.univ.filter (fun x => c x = i)).card : ℤ) -
      ((Finset.univ.filter (fun x => c x = j)).card : ℤ) ≤ 1 ∧
    ((Finset.univ.filter (fun x => c x = j)).card : ℤ) -
      ((Finset.univ.filter (fun x => c x = i)).card : ℤ) ≤ 1) ∧
  (irregularCount ε p G c : ℝ) ≤ ε * (r : ℝ) ^ 2

def claim_1 : Prop :=
  ∀ ε K : ℝ, 0 < ε → 0 < K → ∀ r₀ : ℕ, 0 < r₀ →
    ∃ η : ℝ, 0 < η ∧ ∃ R : ℕ,
      ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ n : ℕ, r₀ ≤ n →
        ∀ G : SimpleGraph (Fin n), upperUniform ε p K G →
          ∃ r : ℕ, r₀ ≤ r → r ≤ R →
            ∃ c : Fin n → Fin r, regularPartition ε p G c

end Audit.A4253s11
