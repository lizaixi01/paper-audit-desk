import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7286

open MeasureTheory
open Classical
open scoped ENNReal BigOperators

/-! Shared combinatorial notions for the branching argument. -/

/-- Closed neighborhood of an event in the dependency graph: the event itself
together with all events adjacent to it. This is the paper's Gamma-bar. -/
noncomputable def closedNeighborhood {E : Type} [Fintype E] (Adj : E → E → Prop) (A : E) :
    Finset E :=
  Finset.univ.filter (fun B => B = A ∨ Adj A B)

/-- An independent set of events: no two distinct members are adjacent. -/
def IsIndependentSet {E : Type} (Adj : E → E → Prop) (I : Finset E) : Prop :=
  ∀ A ∈ I, ∀ B ∈ I, A ≠ B → ¬ Adj A B

/-- The independent-set sum that appears in the denominator of condition
(l.icond) and of the Improved Branching Lemma. The empty set is independent,
so the sum is at least 1 when the weights are positive. -/
noncomputable def indepSum {E : Type} [Fintype E] (Adj : E → E → Prop) (mu : E → ℝ)
    (A : E) : ℝ :=
  ∑ I ∈ (closedNeighborhood Adj A).powerset, if IsIndependentSet Adj I then ∏ B ∈ I, mu B else 0

/-- The branching parameter x_A = mu_A / (mu_A + 1). -/
noncomputable def branchParam {E : Type} (mu : E → ℝ) (A : E) : ℝ := mu A / (mu A + 1)

/-- Weight w(I) of a child set I of a vertex labeled A in the modified
branching process. -/
noncomputable def branchWeight {E : Type} [Fintype E] (Adj : E → E → Prop) (mu : E → ℝ)
    (A : E) (I : Finset E) : ℝ :=
  (∏ u ∈ I, branchParam mu u) * ∏ B ∈ (closedNeighborhood Adj A \ I), (1 - branchParam mu B)

/-- Normalizer of the modified branching process at a vertex labeled A. -/
noncomputable def branchNormalizer {E : Type} [Fintype E] (Adj : E → E → Prop) (mu : E → ℝ)
    (A : E) : ℝ :=
  ∑ I ∈ (closedNeighborhood Adj A).powerset,
    if IsIndependentSet Adj I then branchWeight Adj mu A I else 0

/-- Rooted trees whose vertices are labeled by events. -/
inductive WTree (E : Type) where
  | node : E → List (WTree E) → WTree E

def WTree.label {E : Type} : WTree E → E
  | .node A _ => A

def WTree.children {E : Type} : WTree E → List (WTree E)
  | .node _ cs => cs

noncomputable def WTree.childLabels {E : Type} (t : WTree E) : Finset E :=
  (t.children.map WTree.label).toFinset

/-- Proper witness tree: every child overlaps its parent and siblings have
distinct labels. -/
def WTree.proper {E : Type} (Adj : E → E → Prop) : WTree E → Prop
  | .node A cs => (∀ c ∈ cs, Adj A c.label ∧ WTree.proper Adj c) ∧ (cs.map WTree.label).Nodup

/-- Strongly proper witness tree: siblings are pairwise non-adjacent in the
dependency graph. -/
def WTree.strong {E : Type} (Adj : E → E → Prop) : WTree E → Prop
  | .node A cs => (∀ c ∈ cs, Adj A c.label ∧ WTree.strong Adj c) ∧ (cs.map WTree.label).Nodup ∧
      (∀ c ∈ cs, ∀ c' ∈ cs, c ≠ c' → ¬ Adj c.label c'.label)

/-- Probability that the modified branching process produces exactly the tree T:
the subprocesses at distinct vertices are independent, and at a vertex labeled A
a fixed independent child set I is produced with probability w(I) / Z(A). -/
noncomputable def WTree.probability {E : Type} [Fintype E] (Adj : E → E → Prop) (mu : E → ℝ) :
    WTree E → ℝ
  | .node A cs =>
      branchWeight Adj mu A (WTree.childLabels (.node A cs)) / branchNormalizer Adj mu A *
        (cs.map (WTree.probability Adj mu)).prod

/-- Product over all vertices of the tree of f applied to the label. -/
noncomputable def WTree.labelProduct {E : Type} (f : E → ℝ) : WTree E → ℝ
  | .node A cs => f A * (cs.map (WTree.labelProduct f)).prod

/-- Lemma 2.2 (Improved Branching Lemma): for a strongly proper witness tree T
with root A_0, p'_T equals mu_{A_0}^{-1} times the product over vertices v of T of
mu_{A_v} divided by the independent-set sum at A_v. The printed formula uses an
unbound u in the numerator; it is read as the product index v, which is the only
reading consistent with the proof. -/
noncomputable def improvedBranchingLemma : Prop :=
  ∀ (E : Type) [Fintype E] (Adj : E → E → Prop) (mu : E → ℝ), (∀ A, 0 < mu A) →
    ∀ (T : WTree E) (A0 : E), T.label = A0 → WTree.strong Adj T →
      WTree.probability Adj mu T =
        (mu A0)⁻¹ * WTree.labelProduct (fun A => mu A / indepSum Adj mu A) T

noncomputable def claim_2 : Prop := improvedBranchingLemma

/-! The Moser-Tardos framework and the statement of Theorem 1.4. -/

/-- The Moser-Tardos framework: finitely many mutually independent variables
with values in measurable spaces carrying probability measures, and a finite
family of events, each determined by the variables it overlaps.
The probability space is the product of the variable spaces with the product
measure, which is exactly the setting of mutually independent variables. -/
structure MTSetup where
  P : Type
  [finP : Fintype P]
  X : P → Type
  [measX : ∀ p, MeasurableSpace (X p)]
  ν : ∀ p, Measure (X p)
  [probν : ∀ p, IsProbabilityMeasure (ν p)]
  E : Type
  [finE : Fintype E]
  event : E → Set ((p : P) → X p)
  measEvent : ∀ A, MeasurableSet (event A)
  vbl : E → Finset P
  depends : ∀ (A : E) (ω ω' : (p : P) → X p),
    (∀ p ∈ vbl A, ω p = ω' p) → (ω ∈ event A ↔ ω' ∈ event A)
  mu : E → ℝ
  muPos : ∀ A, 0 < mu A

instance (D : MTSetup) : Fintype D.P := D.finP
instance (D : MTSetup) : Fintype D.E := D.finE
instance (D : MTSetup) (p : D.P) : MeasurableSpace (D.X p) := D.measX p
instance (D : MTSetup) (p : D.P) : IsProbabilityMeasure (D.ν p) := D.probν p

abbrev MTSetup.Ω (D : MTSetup) : Type := (p : D.P) → D.X p

noncomputable def MTSetup.prob (D : MTSetup) : Measure D.Ω := Measure.pi D.ν

/-- The Moser-Tardos dependency graph: two events are adjacent when they share a
variable. -/
def MTSetup.adj (D : MTSetup) (A B : D.E) : Prop := ∃ p, p ∈ D.vbl A ∧ p ∈ D.vbl B

/-- One step of the Moser-Tardos algorithm: pick a violated event, if any. -/
noncomputable def MTSetup.step (D : MTSetup) (ω : D.Ω) : Option D.E :=
  if h : ∃ A : D.E, ω ∈ D.event A then some (Classical.choose h) else none

/-- Resample the variables of A, taking their new values from a fresh evaluation. -/
noncomputable def MTSetup.resample (D : MTSetup) (ω fresh : D.Ω) (A : D.E) : D.Ω :=
  Function.updateFinset ω (D.vbl A) (fun p => fresh p.1)

/-- The state of the algorithm after t resampling steps, driven by an infinite
sequence of independent fresh evaluations. -/
noncomputable def MTSetup.run (D : MTSetup) (rand : ℕ → D.Ω) : ℕ → Option D.Ω
  | 0 => some (rand 0)
  | t + 1 =>
    match MTSetup.run D rand t with
    | none => none
    | some ω =>
      match D.step ω with
      | none => none
      | some A => some (D.resample ω (rand (t + 1)) A)

/-- The event resampled at step t+1 of the run, if the run is still going. -/
noncomputable def MTSetup.resampledAt (D : MTSetup) (rand : ℕ → D.Ω) : ℕ → Option D.E
  | 0 => none
  | t + 1 =>
    match MTSetup.run D rand t with
    | none => none
    | some ω => D.step ω

/-- Number of resamplings of A in the run. -/
noncomputable def MTSetup.countA (D : MTSetup) (rand : ℕ → D.Ω) (A : D.E) : ℝ≥0∞ :=
  ∑' t : ℕ, if D.resampledAt rand t = some A then 1 else 0

/-- Total number of resampling steps in the run. -/
noncomputable def MTSetup.totalCount (D : MTSetup) (rand : ℕ → D.Ω) : ℝ≥0∞ :=
  ∑' t : ℕ, if (D.resampledAt rand t).isSome then 1 else 0

/-- The law of the randomness driving the algorithm: independent evaluations of
all variables, one per step. -/
noncomputable def MTSetup.randMeasure (D : MTSetup) : Measure (ℕ → D.Ω) :=
  Measure.infinitePi (fun _ : ℕ => D.prob)

noncomputable def MTSetup.expectedCount (D : MTSetup) (A : D.E) : ℝ≥0∞ :=
  ∫⁻ rand, D.countA rand A ∂D.randMeasure

noncomputable def MTSetup.expectedTotal (D : MTSetup) : ℝ≥0∞ :=
  ∫⁻ rand, D.totalCount rand ∂D.randMeasure

/-- Theorem 1.4: if the weights dominate the event probabilities through the
independent-set sum, then some evaluation avoids all events, and the
Moser-Tardos algorithm resamples each A at most mu_A times in expectation, so
the total number of steps is at most the sum of the mu_A in expectation. -/
noncomputable def MTSetup.main (D : MTSetup) : Prop :=
  (∀ A : D.E, (D.prob (D.event A)).toReal ≤ D.mu A / indepSum D.adj D.mu A) →
    (∃ ω : D.Ω, ∀ A : D.E, ω ∉ D.event A) ∧
    (∀ A : D.E, D.expectedCount A ≤ ENNReal.ofReal (D.mu A)) ∧
    (D.expectedTotal ≤ ∑ A : D.E, ENNReal.ofReal (D.mu A))

noncomputable def claim_1 : Prop := ∀ D : MTSetup, D.main

end Audit.A7286
