import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4253s14

open scoped BigOperators

noncomputable def edgesWithin {v : ℕ} (H : SimpleGraph (Fin v))
    (U : Finset (Fin v)) : ℕ := by
  classical
  exact ((U ×ˢ U).filter (fun p => p.1 < p.2 ∧ H.Adj p.1 p.2)).card

noncomputable def twoDensity {v : ℕ} (H : SimpleGraph (Fin v)) : ℝ :=
  sSup {r : ℝ | ∃ U : Finset (Fin v), 3 ≤ U.card ∧
    r = (edgesWithin H U : ℝ) / ((U.card : ℝ) - 2)}

def ramseyProperty {v n r : ℕ} (H : SimpleGraph (Fin v))
    (E : Finset (Sym2 (Fin n))) : Prop :=
  ∀ color : Sym2 (Fin n) → Fin r,
    ∃ f : Fin v ↪ Fin n, ∃ c : Fin r,
      ∀ i j : Fin v, H.Adj i j →
        color (s(f i, f j)) = c ∧ s(f i, f j) ∈ E

noncomputable def graphProb (n : ℕ) (p : ℝ)
    (E : Finset (Sym2 (Fin n)) → Prop) : ℝ := by
  classical
  exact ∑ G ∈ (Finset.univ : Finset (Sym2 (Fin n))).powerset,
    if E G then p ^ G.card * (1 - p) ^ ((Finset.univ : Finset (Sym2 (Fin n))).card - G.card)
    else 0

def claim_1 : Prop :=
  ∀ (v : ℕ) (H : SimpleGraph (Fin v)), ¬ H.IsAcyclic →
    ∀ r : ℕ, 0 < r →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        (∀ p : ℕ → ℝ,
          (∀ n : ℕ, 0 ≤ p n ∧ p n ≤ 1) →
          (∀ᶠ n : ℕ in Filter.atTop,
            C * (n : ℝ) ^ (-1 / twoDensity H) ≤ p n) →
          Filter.Tendsto
            (fun n : ℕ => graphProb n (p n) (fun E => ramseyProperty (r := r) H E))
            Filter.atTop (nhds 1)) ∧
        (∀ p : ℕ → ℝ,
          (∀ n : ℕ, 0 ≤ p n ∧ p n ≤ 1) →
          (∀ᶠ n : ℕ in Filter.atTop,
            p n ≤ c * (n : ℝ) ^ (-1 / twoDensity H)) →
          Filter.Tendsto
            (fun n : ℕ => graphProb n (p n) (fun E => ramseyProperty (r := r) H E))
            Filter.atTop (nhds 0))

end Audit.A4253s14
