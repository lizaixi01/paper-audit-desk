import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s23

open Filter Set
open scoped BigOperators Classical ENNReal Topology

abbrev Positive := ℕ+
abbrev Windows := ℕ → Finset Positive
abbrev Sequence := Positive → ℂ

noncomputable def relativeDifference {V : Type} (B : Finset V) (move : V → V) : ℝ :=
  (((B \ B.image move) ∪ (B.image move \ B)).card : ℝ) / B.card

def folner (F : Windows) : Prop :=
  (∀ N, (F N).Nonempty) ∧
  ∀ m, Tendsto (fun N => relativeDifference (F N) (· + m)) atTop (𝓝 0)

noncomputable def squaredMean (F : Windows) (f : Sequence) (N : ℕ) : ℝ :=
  (∑ n ∈ F N, ‖f n‖ ^ 2) / (F N).card

noncomputable def besNorm (F : Windows) (f : Sequence) : ℝ≥0∞ :=
  limsup (fun N => ENNReal.ofReal (Real.sqrt (squaredMean F f N))) atTop

def squareIntegrable (F : Windows) (f : Sequence) : Prop :=
  besNorm F f < ⊤

def translate (m : Positive) (f : Sequence) : Sequence := fun n => f (n + m)

def compactAlong (F : Windows) (f : Sequence) : Prop :=
  squareIntegrable F f ∧
  ∀ ε : ℝ, 0 < ε → ∃ K : Positive, ∀ m : Positive,
    ∃ k : Positive, k ≤ K ∧
      besNorm F (translate m f - translate k f) < ENNReal.ofReal ε

noncomputable def meanProduct (F : Windows) (f g : Sequence) (N : ℕ) : ℂ :=
  (∑ n ∈ F N, f n * star (g n)) / (F N).card

def correlation (F : Windows) (f g : Sequence) (z : ℂ) : Prop :=
  Tendsto (meanProduct F f g) atTop (𝓝 z)

def bounded (g : Sequence) : Prop := ∃ C : ℝ, ∀ n, ‖g n‖ ≤ C

def subsequence (G F : Windows) : Prop :=
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ G = F ∘ σ

noncomputable def density {V : Type} (F : ℕ → Finset V) (B : Set V) : ℝ :=
  limsup (fun N => (((F N).filter fun n => n ∈ B).card : ℝ) / (F N).card) atTop

def weakMixing (F : Windows) (f : Sequence) : Prop :=
  squareIntegrable F f ∧
  ∀ g : Sequence, bounded g → ∀ G : Windows, subsequence G F →
    ∀ c : Positive → ℂ, (∀ m, correlation G (translate m f) g (c m)) →
      ∀ ε : ℝ, 0 < ε →
        density G {m | ε < ‖c m‖} = 0

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (F : Windows), folner F → ∀ (f h : Sequence),
    compactAlong F f → weakMixing F h → correlation F f h 0

end Audit.A3307s23
