import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s7

def FolnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧
  ∀ m : ℕ, Filter.Tendsto
    (fun N => ((((Φ N).image (fun x => x + m) \ (Φ N)) ∪
                ((Φ N) \ (Φ N).image (fun x => x + m))).card : ℝ) /
               ((Φ N).card : ℝ))
    Filter.atTop (nhds 0)

noncomputable def densFrac (Φ : ℕ → Finset ℕ) (A : Set ℕ) (N : ℕ) : ℝ :=
  (((Φ N : Set ℕ) ∩ A).ncard : ℝ) / ((Φ N).card : ℝ)

noncomputable def upperdens (Φ : ℕ → Finset ℕ) (A : Set ℕ) : ℝ :=
  Filter.limsup (densFrac Φ A) Filter.atTop

def DensExists (Φ : ℕ → Finset ℕ) (A : Set ℕ) : Prop :=
  ∃ L, Filter.Tendsto (densFrac Φ A) Filter.atTop (nhds L)

def claim_1 : Prop :=
  ∀ (Φ : ℕ → Finset ℕ), FolnerSeq Φ →
  ∀ (A : ℕ → Set ℕ),
  (∀ n : ℕ, DensExists Φ (A n)) →
  (∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ∀ L : ℝ, Filter.Tendsto (densFrac Φ (A n)) Filter.atTop (nhds L) → ε ≤ L) →
  ∃ σ : ℕ → ℕ, Function.Injective σ ∧
  ∀ n : ℕ, 0 < n → 0 < upperdens Φ (⋂ k ∈ Finset.Icc 1 n, A (σ k))

end Audit.A3307s7
