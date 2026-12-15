import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4253s10

open scoped BigOperators

noncomputable def chromaticNat {v : ℕ} (H : SimpleGraph (Fin v)) : ℕ :=
  H.chromaticNumber.toNat

noncomputable def edgesWithin {v : ℕ} (H : SimpleGraph (Fin v))
    (U : Finset (Fin v)) : ℕ := by
  classical
  exact ((U ×ˢ U).filter (fun p => p.1 < p.2 ∧ H.Adj p.1 p.2)).card

noncomputable def twoDensity {v : ℕ} (H : SimpleGraph (Fin v)) : ℝ :=
  sSup {r : ℝ | ∃ U : Finset (Fin v), 3 ≤ U.card ∧
    r = (edgesWithin H U : ℝ) / ((U.card : ℝ) - 2)}

def containsCopy {v n : ℕ} (H : SimpleGraph (Fin v))
    (E : Finset (Sym2 (Fin n))) : Prop :=
  ∃ f : Fin v → Fin n, Function.Injective f ∧
    ∀ i j : Fin v, H.Adj i j → s(f i, f j) ∈ E

noncomputable def hFreeCount {v n : ℕ} (H : SimpleGraph (Fin v)) (m : ℕ) : ℕ := by
  classical
  exact (((Finset.univ : Finset (Sym2 (Fin n))).powersetCard m).filter
    (fun E => ¬ containsCopy H E)).card

noncomputable def uniformHFreeProb {v n : ℕ} (H : SimpleGraph (Fin v)) (m : ℕ) : ℝ :=
  (hFreeCount (n := n) H m : ℝ) / (Nat.choose (n.choose 2) m : ℝ)

def claim_1 : Prop :=
  ∀ (v : ℕ) (H : SimpleGraph (Fin v)), 3 ≤ chromaticNat H →
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 0 < n₀ ∧
        ∀ n : ℕ, n₀ ≤ n → ∀ m : ℕ,
          C * (n : ℝ) ^ (2 - 1 / twoDensity H) ≤ (m : ℝ) →
          (m : ℝ) ≤ (n : ℝ) ^ 2 / C →
          let q : ℝ := (m : ℝ) / (Nat.choose (n.choose 2) m : ℝ)
          let center : ℝ := q ^ (((chromaticNat H : ℝ) - 2) /
            ((chromaticNat H : ℝ) - 1))
          center - ε ≤ uniformHFreeProb (n := n) H m ∧
            uniformHFreeProb (n := n) H m ≤ center + ε

end Audit.A4253s10
