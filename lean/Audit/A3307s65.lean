import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s65

noncomputable def avgSq (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  (1 / (Φ N).card : ℝ) * ∑ n ∈ Φ N, ‖f n‖ ^ 2

noncomputable def besNorm (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (fun N => avgSq Φ f N) Filter.atTop)

def FolnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧
    ∀ m : ℕ, Filter.Tendsto
      (fun N => ((((Φ N).image (fun x => x + m) \ Φ N) ∪ (Φ N \ (Φ N).image (fun x => x + m))).card : ℝ) / (Φ N).card)
      Filter.atTop (nhds 0)

def TrigPoly (a : ℕ → ℂ) : Prop :=
  ∃ J : ℕ, ∃ c : Fin J → ℂ, ∃ θ : Fin J → ℝ,
    (∀ j, 0 ≤ θ j ∧ θ j < 1) ∧
    ∀ n : ℕ, a n = ∑ j : Fin J, c j * Complex.exp (2 * Real.pi * Complex.I * (θ j : ℂ) * (n : ℂ))

def InL2 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ B : ℝ, ∀ N : ℕ, avgSq Φ f N ≤ B

def BesAP (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : ℕ → ℂ, TrigPoly a ∧ besNorm Φ (f - a) < ε

def shiftR (m : ℕ) (f : ℕ → ℂ) : ℕ → ℂ :=
  fun n => f (n + m)

def CompactAlong (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  InL2 Φ f ∧ ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ m : ℕ,
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧ besNorm Φ (shiftR m f - shiftR k f) < ε

def ClosedCompact (Φ : ℕ → Finset ℕ) : Prop :=
  ∀ (u : ℕ → ℕ → ℂ) (f : ℕ → ℂ),
    (∀ j, CompactAlong Φ (u j)) →
    InL2 Φ f →
    Filter.Tendsto (fun j => besNorm Φ (f - u j)) Filter.atTop (nhds 0) →
    CompactAlong Φ f

def SubspaceCompact (Φ : ℕ → Finset ℕ) : Prop :=
  CompactAlong Φ 0 ∧
    (∀ f g : ℕ → ℂ, CompactAlong Φ f → CompactAlong Φ g → CompactAlong Φ (f + g)) ∧
    (∀ (c : ℂ) (f : ℕ → ℂ), CompactAlong Φ f → CompactAlong Φ (fun n => c * f n))

def claim_1 : Prop :=
  (∀ Φ : ℕ → Finset ℕ, FolnerSeq Φ → ∀ a : ℕ → ℂ, TrigPoly a → CompactAlong Φ a) ∧
    (∀ Φ : ℕ → Finset ℕ, FolnerSeq Φ → ClosedCompact Φ) ∧
    (∀ Φ : ℕ → Finset ℕ, FolnerSeq Φ → ∀ f : ℕ → ℂ, BesAP Φ f → CompactAlong Φ f) ∧
    (∀ Φ : ℕ → Finset ℕ, FolnerSeq Φ → SubspaceCompact Φ)

end Audit.A3307s65
