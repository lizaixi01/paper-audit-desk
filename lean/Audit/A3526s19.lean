import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s19

noncomputable def nuStar {n : ℕ} (Fam : Finset (Finset (Fin n))) : ℝ :=
  sSup {x : ℝ | ∃ w : Finset (Fin n) → ℝ,
    (∀ F ∈ Fam, 0 ≤ w F ∧ w F ≤ 1) ∧
    (∀ v : Fin n, ∑ F ∈ Fam.filter (fun F => v ∈ F), w F ≤ 1) ∧
    x = ∑ F ∈ Fam, w F}

noncomputable def deltaD {n : ℕ} (d : ℕ) (Fam : Finset (Finset (Fin n))) : ℕ :=
  sInf {c : ℕ | ∃ S : Finset (Fin n), S.card = d ∧
    c = (Fam.filter (fun F => S ⊆ F)).card}

noncomputable def mStarD (n k s d : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ Fam : Finset (Finset (Fin n)),
    (∀ F ∈ Fam, F.card = k) ∧ nuStar Fam < (s : ℝ) + 1 ∧
    c = deltaD d Fam}

def claim_1 : Prop :=
  ∃ s0 : ℕ, ∀ s : ℕ, s0 ≤ s → ∀ n k d : ℕ,
    1 ≤ d → d ≤ k - 1 →
    (s : ℝ) ≤ (n : ℝ) / (k : ℝ) →
    (5 : ℝ) / 3 * ((k : ℝ) - (d : ℝ)) * (s : ℝ) - (2 : ℝ) / 3 * (s : ℝ) ≤ (n : ℝ) - (d : ℝ) →
    mStarD n k s d = Nat.choose (n - d) (k - d) - Nat.choose (n - s - d) (k - d)

end Audit.A3526s19
