import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3791s9

def HasLocalityAtMost {𝕜 : Type} [Field 𝕜] {n k r : ℕ}
    (c : Fin n → (Fin k → 𝕜)) : Prop :=
  ∀ i : Fin n,
    ∃ R : Finset (Fin n),
      i ∉ R ∧ R.card ≤ r ∧
      ∃ lam : Fin n → 𝕜,
        c i = ∑ j ∈ R, lam j • c j

def HasFullRank {𝕜 : Type} [Field 𝕜] {n k : ℕ}
    (c : Fin n → (Fin k → 𝕜)) : Prop :=
  Submodule.span 𝕜 (Set.range c) = ⊤

def HasDistanceAtLeast {𝕜 : Type} [Field 𝕜] {n k d : ℕ}
    (c : Fin n → (Fin k → 𝕜)) : Prop :=
  ∀ S : Finset (Fin n),
    (Module.finrank 𝕜
      (Submodule.span 𝕜 (c '' (S : Set (Fin n)))) : ℤ) ≤ (k : ℤ) - 1 →
    (S.card : ℤ) ≤ (n : ℤ) - (d : ℤ)

def claim_1 : Prop :=
  ∀ n k d r : ℕ,
    ∀ 𝕜 : Type,
      ∀ [Field 𝕜] [Fintype 𝕜] [DecidableEq 𝕜],
        ∀ c : Fin n → (Fin k → 𝕜),
          2 < d →
          d < r + 3 →
          r ∣ k →
          (n : ℤ) = (k : ℤ) + (k : ℤ) / (r : ℤ) + (d : ℤ) - 2 →
          HasFullRank c →
          HasDistanceAtLeast (n := n) (k := k) (d := d) c →
          HasLocalityAtMost (n := n) (k := k) (r := r) c →
          False

end Audit.A3791s9
