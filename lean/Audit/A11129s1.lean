import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11129s1

-- Each coordinate indexes its own part, so a pair specifies one undirected edge.
noncomputable def klrDensity {n : ℕ} (G : Finset (Fin n × Fin n))
    (A B : Finset (Fin n)) : ℝ :=
  ((G.filter fun e => e.1 ∈ A ∧ e.2 ∈ B).card : ℝ) / ((A.card : ℝ) * B.card)

def klrRegular {n : ℕ} (G : Finset (Fin n × Fin n)) (ε p : ℝ) : Prop :=
  ∀ U V : Finset (Fin n), ε * n ≤ (U.card : ℝ) → ε * n ≤ (V.card : ℝ) →
    |klrDensity G U V - (G.card : ℝ) / (n : ℝ) ^ 2| ≤ ε * p

-- [REPAIR] Use the displayed formula (1802) for every positive β of Lemma 9.2.
noncomputable def klrDelta (β x : ℝ) : ℝ :=
  (1 / (4 * Real.exp 1)) * (β / 2) ^ (2 / x ^ 2 : ℝ)

def klrHasHole {n : ℕ} (host : Finset (Fin n × Fin n)) (α₀ β : ℝ) : Prop :=
  ∃ α : ℝ, α₀ ≤ α ∧ α ≤ 1 ∧ ∃ A B : Finset (Fin n),
    α * n ≤ (A.card : ℝ) ∧ α * n ≤ (B.card : ℝ) ∧
    -- [REPAIR] The unbound G in line 1809 is the host, as in lines 1804 and 1819.
    klrDensity host A B < klrDelta β α

noncomputable def klrExtensions {n : ℕ} (host S : Finset (Fin n × Fin n))
    (m : ℕ) (ε : ℝ) : Finset (Finset (Fin n × Fin n)) :=
  letI := Classical.propDecidable
  (host.powersetCard m).filter fun G =>
    S ⊆ G ∧ klrRegular G ε ((m : ℝ) / (n : ℝ) ^ 2)

def klrBinomial (n m s : ℕ) : ℕ :=
  if s ≤ m then Nat.choose (n ^ 2) (m - s) else 0

def claim_1 : Prop :=
  ∀ α₀ β : ℝ, 0 < α₀ → 0 < β →
    ∃ ε : ℝ, 0 < ε ∧
      ∀ n : ℕ, 0 < n → ∀ host : Finset (Fin n × Fin n), klrHasHole host α₀ β →
        ∀ S : Finset (Fin n × Fin n), S ⊆ host →
          ∀ m : ℕ, (S.card : ℝ) / ε ≤ (m : ℝ) → m ≤ n ^ 2 →
            ((klrExtensions host S m ε).card : ℝ) ≤ β ^ m * (klrBinomial n m S.card : ℝ)

end Audit.A11129s1
