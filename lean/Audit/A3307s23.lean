import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s23

open Filter Topology

noncomputable def besAvg (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  (∑ n ∈ Φ N, ‖f n‖ ^ 2) / ((Φ N).card : ℝ)

noncomputable def besSeminorm (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (limsup (besAvg Φ f) atTop)

noncomputable def IsFolnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧
  ∀ m : ℕ, Tendsto
    (fun N =>
      ((((Φ N).image (fun n => n + m) \ Φ N) ∪
        (Φ N \ (Φ N).image (fun n => n + m))).card : ℝ) / ((Φ N).card : ℝ))
    atTop (nhds 0)

noncomputable def InL2 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ N, besAvg Φ f N ≤ C

noncomputable def shiftF (m : ℕ) (f : ℕ → ℂ) : ℕ → ℂ := fun n => f (n + m)

noncomputable def IsCompactAlong (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, 1 ≤ K ∧ ∀ m : ℕ,
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧ besSeminorm Φ (shiftF m f - shiftF k f) < ε

noncomputable def innerProdTendsto (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) (z : ℂ) : Prop :=
  Tendsto
    (fun N => (∑ n ∈ Φ N, f n * (starRingEnd ℂ) (h n)) / ((Φ N).card : ℂ))
    atTop (nhds z)

noncomputable def upperDensity (Φ : ℕ → Finset ℕ) (A : Set ℕ) : ℝ :=
  limsup (fun N => ((A ∩ (Φ N : Set ℕ)).ncard : ℝ) / ((Φ N).card : ℝ)) atTop

noncomputable def IsSubseq (Ψ Φ : ℕ → Finset ℕ) : Prop :=
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ Ψ = Φ ∘ σ

noncomputable def IsWeakMixingAlong (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ h : ℕ → ℂ, (∃ C : ℝ, ∀ n, ‖h n‖ ≤ C) →
  ∀ Ψ : ℕ → Finset ℕ, IsSubseq Ψ Φ →
  ∀ a : ℕ → ℂ, (∀ n : ℕ, innerProdTendsto Ψ (shiftF n f) h (a n)) →
  ∀ ε : ℝ, 0 < ε → upperDensity Ψ {n : ℕ | ε < ‖a n‖} = 0

noncomputable def claim_1 : Prop :=
  ∀ Φ : ℕ → Finset ℕ, IsFolnerSeq Φ →
  ∀ f h : ℕ → ℂ, InL2 Φ f → InL2 Φ h →
  IsCompactAlong Φ f → IsWeakMixingAlong Φ h →
  innerProdTendsto Φ f h 0

end Audit.A3307s23
