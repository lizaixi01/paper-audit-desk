import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s65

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

def trigPolynomial (f : Sequence) : Prop :=
  ∃ (J : ℕ) (c : Fin J → ℂ) (θ : Fin J → ℝ),
    (∀ j, 0 ≤ θ j ∧ θ j < 1) ∧
    ∀ n, f n = ∑ j, c j * Complex.exp (2 * Real.pi * Complex.I * (n.val : ℂ) * θ j)

def besicovitch (F : Windows) (f : Sequence) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : Sequence,
    trigPolynomial a ∧ besNorm F (f - a) < ENNReal.ofReal ε

def closedCompact (F : Windows) : Prop :=
  ∀ f : Sequence, squareIntegrable F f →
    (∀ ε : ℝ, 0 < ε → ∃ a : Sequence,
      compactAlong F a ∧ besNorm F (f - a) < ENNReal.ofReal ε) → compactAlong F f

def compactSubspace (F : Windows) : Prop :=
  compactAlong F 0 ∧ (∀ f, compactAlong F f → squareIntegrable F f) ∧
    (∀ f, compactAlong F f → ∀ g, compactAlong F g → compactAlong F (f + g)) ∧
    (∀ (c : ℂ) f, compactAlong F f → compactAlong F (c • f))

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ F : Windows, folner F →
    (∀ f : Sequence, trigPolynomial f → compactAlong F f) ∧
    (∀ f : Sequence, besicovitch F f → compactAlong F f) ∧
    closedCompact F ∧ compactSubspace F

end Audit.A3307s65
