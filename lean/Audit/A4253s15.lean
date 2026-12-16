import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4253s15

open scoped BigOperators

noncomputable def edgesWithin {v : ℕ} (H : SimpleGraph (Fin v))
    (U : Finset (Fin v)) : ℕ := by
  classical
  exact ((U ×ˢ U).filter (fun p => p.1 < p.2 ∧ H.Adj p.1 p.2)).card

noncomputable def twoDensity {v : ℕ} (H : SimpleGraph (Fin v)) : ℝ :=
  sSup {r : ℝ | ∃ U : Finset (Fin v), 3 ≤ U.card ∧
    r = (edgesWithin H U : ℝ) / ((U.card : ℝ) - 2)}

noncomputable def asymmetricDensity {v₁ v₂ : ℕ}
    (H₁ : SimpleGraph (Fin v₁)) (H₂ : SimpleGraph (Fin v₂)) : ℝ :=
  sSup {r : ℝ | ∃ U : Finset (Fin v₁), 3 ≤ U.card ∧
    r = (edgesWithin H₁ U : ℝ) /
      ((U.card : ℝ) - 2 + 1 / twoDensity H₂)}

def asymmetricRamseyProperty {r n : ℕ} {v : Fin r → ℕ}
    (H : (i : Fin r) → SimpleGraph (Fin (v i)))
    (E : Finset (Sym2 (Fin n))) : Prop :=
  ∀ color : Sym2 (Fin n) → Fin r,
    ∃ i : Fin r, ∃ f : Fin (v i) ↪ Fin n,
      ∀ a b : Fin (v i), (H i).Adj a b →
        color (s(f a, f b)) = i ∧ s(f a, f b) ∈ E

noncomputable def graphProb (n : ℕ) (p : ℝ)
    (E : Finset (Sym2 (Fin n)) → Prop) : ℝ := by
  classical
  exact ∑ G ∈ (Finset.univ : Finset (Sym2 (Fin n))).powerset,
    if E G then p ^ G.card * (1 - p) ^ ((Finset.univ : Finset (Sym2 (Fin n))).card - G.card)
    else 0

def claim_1 : Prop :=
  ∀ r : ℕ, ∀ hr : 2 ≤ r, ∀ v : Fin r → ℕ,
    ∀ H : (i : Fin r) → SimpleGraph (Fin (v i)),
      (∀ i : Fin r, 1 < twoDensity (H i)) →
      (∀ i j : Fin r, i ≤ j → twoDensity (H j) ≤ twoDensity (H i)) →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        (∀ p : ℕ → ℝ,
          (∀ n : ℕ, 0 ≤ p n ∧ p n ≤ 1) →
          (∀ᶠ n : ℕ in Filter.atTop,
            C * (n : ℝ) ^ (-1 / asymmetricDensity
              (H ⟨0, by omega⟩) (H ⟨1, by omega⟩)) ≤ p n) →
          Filter.Tendsto
            (fun n : ℕ => graphProb n (p n) (fun E => asymmetricRamseyProperty H E))
            Filter.atTop (nhds 1)) ∧
        (∀ p : ℕ → ℝ,
          (∀ n : ℕ, 0 ≤ p n ∧ p n ≤ 1) →
          (∀ᶠ n : ℕ in Filter.atTop,
            p n ≤ c * (n : ℝ) ^ (-1 / asymmetricDensity
              (H ⟨0, by omega⟩) (H ⟨1, by omega⟩))) →
          Filter.Tendsto
            (fun n : ℕ => graphProb n (p n) (fun E => asymmetricRamseyProperty H E))
            Filter.atTop (nhds 0))

end Audit.A4253s15
