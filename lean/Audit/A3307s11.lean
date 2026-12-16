import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s11

def folnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧
  ∀ m : ℕ, Filter.Tendsto
    (fun N =>
      ((symmDiff (((Φ N).image (fun n => n + m) : Finset ℕ) : Set ℕ)
        ((Φ N : Set ℕ))).ncard : ℝ) / ((Φ N).card : ℝ))
    Filter.atTop (nhds 0)

noncomputable def besAvg (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  (∑ n ∈ Φ N, ‖f n‖ ^ 2) / ((Φ N).card : ℝ)

noncomputable def besSeminorm (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (fun N => besAvg Φ f N) Filter.atTop)

def inL2 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  BddAbove (Set.range (fun N => besAvg Φ f N))

def isSubseq (Ψ Φ : ℕ → Finset ℕ) : Prop :=
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ Ψ = Φ ∘ σ

def cauchyBes (Φ : ℕ → Finset ℕ) (fs : ℕ → ℕ → ℂ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, besSeminorm Φ (fs k - fs j) ≤ ε

def claim_1 : Prop :=
  ∀ (Φ : ℕ → Finset ℕ), folnerSeq Φ →
  ∀ (fs : ℕ → ℕ → ℂ), (∀ j, inL2 Φ (fs j)) → cauchyBes Φ fs →
  ∃ (Ψ : ℕ → Finset ℕ) (f : ℕ → ℂ),
    isSubseq Ψ Φ ∧ inL2 Ψ f ∧
    Filter.Tendsto (fun j => besSeminorm Ψ (f - fs j)) Filter.atTop (nhds 0) ∧
    ∀ a b : ℝ, (∀ j n, ∃ r ∈ Set.Icc a b, fs j n = (r : ℂ)) →
      ∀ n, ∃ r ∈ Set.Icc a b, f n = (r : ℂ)

end Audit.A3307s11
