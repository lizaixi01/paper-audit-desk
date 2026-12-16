import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s22

open Filter Topology

noncomputable def FolnerSeqN (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧
    ∀ m : ℕ, Tendsto
      (fun N => ((((Φ N).image (fun n => n + m)) \ (Φ N)) ∪
        ((Φ N) \ ((Φ N).image (fun n => n + m)))).card / ((Φ N).card : ℝ))
      atTop (nhds (0 : ℝ))

noncomputable def SubseqN (Ψ Φ : ℕ → Finset ℕ) : Prop :=
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ N, Ψ N = Φ (σ N)

noncomputable def besAvgSq (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  (∑ n ∈ Φ N, ‖f n‖ ^ 2) / ((Φ N).card : ℝ)

noncomputable def besSeminorm (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (fun N => besAvgSq Φ f N) atTop)

noncomputable def memL2N (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ N, besAvgSq Φ f N ≤ C

noncomputable def avgProd (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Φ N, f n * (starRingEnd ℂ) (h n)) / ((Φ N).card : ℂ)

noncomputable def innerExistsN (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) : Prop :=
  ∃ z : ℂ, Tendsto (avgProd Φ f h) atTop (nhds z)

open Classical in
noncomputable def innerProdN (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) : ℂ :=
  if h' : innerExistsN Φ f h then Classical.choose h' else 0

noncomputable def shiftR (f : ℕ → ℂ) (m : ℕ) : ℕ → ℂ := fun n => f (n + m)

noncomputable def upperDensN (Φ : ℕ → Finset ℕ) (A : Set ℕ) : ℝ :=
  Filter.limsup (fun N => ((A ∩ ((Φ N : Set ℕ))).ncard : ℝ) / ((Φ N).card : ℝ)) atTop

noncomputable def boundedFunN (h : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ n, ‖h n‖ ≤ C

noncomputable def weakMixingAlongN (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  memL2N Φ f ∧
    ∀ h : ℕ → ℂ, boundedFunN h →
      ∀ Ψ : ℕ → Finset ℕ, SubseqN Ψ Φ → (∀ n : ℕ, innerExistsN Ψ (shiftR f n) h) →
        ∀ ε : ℝ, 0 < ε →
          upperDensN Ψ {n : ℕ | ε < ‖innerProdN Ψ (shiftR f n) h‖} = 0

noncomputable def claim_1 : Prop :=
  ∀ (Φ : ℕ → Finset ℕ), FolnerSeqN Φ →
    ∀ f : ℕ → ℂ, weakMixingAlongN Φ f →
      ∀ Ψ : ℕ → Finset ℕ, SubseqN Ψ Φ →
        ∀ h : ℕ → ℂ, memL2N Ψ h → (∀ n : ℕ, innerExistsN Ψ (shiftR f n) h) →
          Tendsto (fun N => (∑ n ∈ Ψ N, ‖innerProdN Ψ (shiftR f n) h‖) / ((Ψ N).card : ℝ))
            atTop (nhds (0 : ℝ))

end Audit.A3307s22
