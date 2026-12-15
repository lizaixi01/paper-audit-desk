import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s23

open Filter

def FolnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧
  ∀ m : ℕ, Tendsto
    (fun N => (((((Φ N).image (fun n => n + m)) \ (Φ N)) ∪
        ((Φ N) \ ((Φ N).image (fun n => n + m)))).card : ℝ) /
      ((Φ N).card : ℝ)) atTop (nhds 0)

def IsSubsequence (Ψ Φ : ℕ → Finset ℕ) : Prop :=
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ N, Ψ N = Φ (σ N)

noncomputable def limsupReal (u : ℕ → ℝ) : ℝ :=
  ⨅ N : ℕ, ⨆ n : ℕ, ⨆ _ : n ≥ N, u n

noncomputable def AvgAbsSq (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  (∑ n ∈ Φ N, ‖f n‖ ^ 2) / ((Φ N).card : ℝ)

def InBesicovitchL2 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, AvgAbsSq Φ f N ≤ C

def BoundedFunction (f : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ‖f n‖ ≤ C

noncomputable def BesicovitchSeminorm (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (limsupReal (fun N => AvgAbsSq Φ f N))

noncomputable def InnerAverage (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Φ N, f n * starRingEnd ℂ (h n)) / ((Φ N).card : ℂ)

def InnerProductExists (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) : Prop :=
  ∃ L : ℂ, Tendsto (fun N => InnerAverage Φ f h N) atTop (nhds L)

open Classical in
noncomputable def InnerProduct (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) : ℂ :=
  if H : InnerProductExists Φ f h then Classical.choose H else 0

noncomputable def UpperDensity (Φ : ℕ → Finset ℕ) (E : Set ℕ) : ℝ :=
  limsupReal (fun N =>
    (∑ n ∈ Φ N, Set.indicator E (fun _ => (1 : ℝ)) n) / ((Φ N).card : ℝ))

def ShiftFunction (m : ℕ) (f : ℕ → ℂ) : ℕ → ℂ :=
  fun n => f (n + m)

def CompactAlong (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ m : ℕ,
    ∃ k ∈ Finset.Icc 1 K,
      BesicovitchSeminorm Φ (ShiftFunction m f - ShiftFunction k f) < ε

def WeakMixingAlong (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ h : ℕ → ℂ, BoundedFunction h →
    ∀ Ψ : ℕ → Finset ℕ, IsSubsequence Ψ Φ →
      (∀ n : ℕ, InnerProductExists Ψ (ShiftFunction n f) h) →
      ∀ ε : ℝ, 0 < ε →
        UpperDensity Ψ
          {n : ℕ | ε < ‖InnerProduct Ψ (ShiftFunction n f) h‖} = 0

def claim_1 : Prop :=
  ∀ Φ : ℕ → Finset ℕ, FolnerSeq Φ →
    ∀ f h : ℕ → ℂ,
      InBesicovitchL2 Φ f → InBesicovitchL2 Φ h →
        CompactAlong Φ f → WeakMixingAlong Φ h →
          Tendsto (fun N => InnerAverage Φ f h N) atTop (nhds 0)

end Audit.A3307s23
