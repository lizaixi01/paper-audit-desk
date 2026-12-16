import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s61

def symDiff (s t : Finset ℕ) : Finset ℕ := (s \ t) ∪ (t \ s)

noncomputable def FolnerSeq (Phi : ℕ → Finset ℕ) : Prop :=
  (∀ N : ℕ, (Phi N).Nonempty) ∧
  ∀ m : ℕ, Filter.Tendsto
    (fun N : ℕ => ((symDiff ((Phi N).image (· + m)) (Phi N)).card : ℝ) / ((Phi N).card : ℝ))
    Filter.atTop (nhds 0)

noncomputable def besSeminormSq (Phi : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Filter.limsup (fun N : ℕ => (∑ n ∈ Phi N, ‖f n‖ ^ 2) / ((Phi N).card : ℝ)) Filter.atTop

def seminormFinite (Phi : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  0 ≤ besSeminormSq Phi f

noncomputable def innerTerm (Phi : ℕ → Finset ℕ) (f h : ℕ → ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Phi N, f n * star (h n)) / ((Phi N).card : ℂ)

def innerExists (Phi : ℕ → Finset ℕ) (f h : ℕ → ℂ) : Prop :=
  ∃ z : ℂ, Filter.Tendsto (innerTerm Phi f h) Filter.atTop (nhds z)

def isSubsequence (Psi Phi : ℕ → Finset ℕ) : Prop :=
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ N : ℕ, Psi N = Phi (σ N)

def claim_1 : Prop :=
  ∀ (Phi : ℕ → Finset ℕ) (f h : ℕ → ℂ),
    FolnerSeq Phi →
    seminormFinite Phi f →
    seminormFinite Phi h →
    ∃ Psi : ℕ → Finset ℕ, isSubsequence Psi Phi ∧ innerExists Psi f h

end Audit.A3307s61
