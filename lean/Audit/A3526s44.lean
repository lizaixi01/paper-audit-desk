import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s44

noncomputable def bracket (n : ℕ) : Finset ℕ := Finset.Icc 1 n

noncomputable def nu (ℱ : Finset (Finset ℕ)) : ℕ :=
  sSup {m : ℕ | ∃ M : Finset (Finset ℕ), M ⊆ ℱ ∧
    (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧ M.card = m}

def fracMatch (n : ℕ) (ℱ : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) : Prop :=
  (∀ F ∈ ℱ, w F ∈ Set.Icc 0 1) ∧
    ∀ i ∈ bracket n, ∑ F ∈ ℱ.filter (fun F => i ∈ F), w F ≤ 1

noncomputable def nuStar (n : ℕ) (ℱ : Finset (Finset ℕ)) : ℝ :=
  sSup {r : ℝ | ∃ w : Finset ℕ → ℝ, fracMatch n ℱ w ∧ r = ∑ F ∈ ℱ, w F}

def claim_1 : Prop :=
  ∀ (n k : ℕ) (ℱ : Finset (Finset ℕ)),
    ℱ ⊆ Finset.powersetCard k (bracket n) →
      (nu ℱ : ℝ) ≤ nuStar n ℱ

end Audit.A3526s44
