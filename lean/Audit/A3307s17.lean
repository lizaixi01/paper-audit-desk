import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s17

def IsFolner (Φ : ℕ+ → Finset ℕ+) : Prop :=
  (∀ N : ℕ+, (Φ N).Nonempty) ∧
  ∀ m : ℕ+, Filter.Tendsto
    (fun N : ℕ+ =>
      ((symmDiff ((Φ N).image (fun n => n + m)) (Φ N)).card : ℝ) / ((Φ N).card : ℝ))
    Filter.atTop (nhds 0)

def IsSubsequence (Ψ Φ : ℕ+ → Finset ℕ+) : Prop :=
  ∃ φ : ℕ+ → ℕ+, StrictMono φ ∧ ∀ N : ℕ+, Ψ N = Φ (φ N)

def EventuallyAgreesSubseq (Ψ Φ : ℕ+ → Finset ℕ+) : Prop :=
  ∃ Ξ : ℕ+ → Finset ℕ+, IsSubsequence Ξ Φ ∧ ∃ N₀ : ℕ+, ∀ N : ℕ+, N₀ ≤ N → Ψ N = Ξ N

noncomputable def besNormSq (Φ : ℕ+ → Finset ℕ+) (f : ℕ+ → ℂ) : ENNReal :=
  sInf { c : ENNReal | ∃ N₀ : ℕ+, ∀ N : ℕ+, N₀ ≤ N →
    ENNReal.ofReal (((1 : ℝ) / ((Φ N).card : ℝ)) * (∑ n ∈ Φ N, ‖f n‖ ^ 2)) ≤ c }

noncomputable def besNorm (Φ : ℕ+ → Finset ℕ+) (f : ℕ+ → ℂ) : ENNReal :=
  (besNormSq Φ f) ^ ((1 : ℝ) / 2)

def L2 (Φ : ℕ+ → Finset ℕ+) : Set (ℕ+ → ℂ) :=
  { f : ℕ+ → ℂ | besNorm Φ f < ⊤ }

def HasInnerProd (Φ : ℕ+ → Finset ℕ+) (f h : ℕ+ → ℂ) (c : ℂ) : Prop :=
  Filter.Tendsto
    (fun N : ℕ+ => ((1 : ℂ) / ((Φ N).card : ℂ)) * (∑ n ∈ Φ N, f n * star (h n)))
    Filter.atTop (nhds c)

def IsProjectionFamily (U : (ℕ+ → Finset ℕ+) → Set (ℕ+ → ℂ)) : Prop :=
  ∀ Φ : ℕ+ → Finset ℕ+, IsFolner Φ →
    (U Φ ⊆ L2 Φ) ∧
    ((0 : ℕ+ → ℂ) ∈ U Φ) ∧
    (∀ u ∈ U Φ, ∀ v ∈ U Φ, u + v ∈ U Φ) ∧
    (∀ c : ℂ, ∀ u ∈ U Φ, c • u ∈ U Φ) ∧
    (∀ c : ℂ, (fun _ : ℕ+ => c) ∈ U Φ) ∧
    (∀ u ∈ U Φ, (fun n : ℕ+ => star (u n)) ∈ U Φ) ∧
    (∀ u ∈ U Φ, ∀ v ∈ U Φ, ∃ c : ℂ, HasInnerProd Φ u v c) ∧
    (∀ u ∈ U Φ, ∀ v ∈ U Φ, (∀ n : ℕ+, (u n).im = 0) → (∀ n : ℕ+, (v n).im = 0) →
      (fun n : ℕ+ => ((max (u n).re (v n).re : ℝ) : ℂ)) ∈ U Φ) ∧
    (∀ f ∈ L2 Φ, (∀ ε : ℝ, 0 < ε → ∃ g ∈ U Φ, besNorm Φ (f - g) < ENNReal.ofReal ε) → f ∈ U Φ) ∧
    (∀ Ψ : ℕ+ → Finset ℕ+, IsFolner Ψ → EventuallyAgreesSubseq Ψ Φ → U Φ ⊆ U Ψ)

def projPerp (U : (ℕ+ → Finset ℕ+) → Set (ℕ+ → ℂ)) (Φ : ℕ+ → Finset ℕ+) : Set (ℕ+ → ℂ) :=
  { v : ℕ+ → ℂ | v ∈ L2 Φ ∧ ∀ u ∈ U Φ, HasInnerProd Φ u v 0 }

def claim_1 : Prop :=
  ∀ U : (ℕ+ → Finset ℕ+) → Set (ℕ+ → ℂ), IsProjectionFamily U →
  ∀ Φ : ℕ+ → Finset ℕ+, IsFolner Φ →
  ∀ f : ℕ+ → ℂ, f ∈ L2 Φ →
    ∃ Ψ : ℕ+ → Finset ℕ+, IsSubsequence Ψ Φ ∧
    ∃ f_U : ℕ+ → ℂ, f_U ∈ U Ψ ∧
      (f - f_U) ∈ projPerp U Ψ ∧
      besNorm Ψ (f - f_U) = sInf { d : ENNReal | ∃ g : ℕ+ → ℂ, g ∈ U Ψ ∧ d = besNorm Ψ (f - g) } ∧
      (∀ a b : ℝ,
        (∀ n : ℕ+, ∃ x ∈ Set.Icc a b, f n = (x : ℂ)) →
        (∀ n : ℕ+, ∃ x ∈ Set.Icc a b, f_U n = (x : ℂ)))

end Audit.A3307s17
