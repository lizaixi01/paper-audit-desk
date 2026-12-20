import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8971

inductive ClaimTree (E : Type) where
  | node : E → List (ClaimTree E) → ClaimTree E

def ClaimTree.label {E : Type} : ClaimTree E → E
  | .node A _ => A

def ClaimTree.children {E : Type} : ClaimTree E → List (ClaimTree E)
  | .node _ cs => cs

noncomputable def claimClosedNeighborhood {E : Type} [Fintype E] (Adj : E → E → Prop) (A : E) : Finset E :=
  by classical exact Finset.univ.filter (fun B => B = A ∨ Adj A B)

def ClaimTree.strong {E : Type} (Adj : E → E → Prop) : ClaimTree E → Prop
  | .node A cs =>
      (∀ c ∈ cs, (c.label = A ∨ Adj A c.label) ∧ ClaimTree.strong Adj c) ∧
        (cs.map ClaimTree.label).Nodup ∧
        (∀ c ∈ cs, ∀ c' ∈ cs, c ≠ c' → ¬ Adj c.label c'.label)

def ClaimTree.labelProduct {E : Type} (f : E → ℝ) : ClaimTree E → ℝ
  | .node A cs => f A * (cs.map (ClaimTree.labelProduct f)).prod

def claimIndependent (E : Type) (Adj : E → E → Prop) (I : Finset E) : Prop :=
  ∀ A ∈ I, ∀ B ∈ I, A ≠ B → ¬ Adj A B

noncomputable def claimIndepSum {E : Type} [Fintype E] (Adj : E → E → Prop) (mu : E → ℝ) (A : E) : ℝ :=
  by classical exact ∑ I ∈ (claimClosedNeighborhood Adj A).powerset,
    if claimIndependent E Adj I then ∏ B ∈ I, mu B else 0

noncomputable def claimBranchParam {E : Type} (mu : E → ℝ) (A : E) : ℝ :=
  mu A / (mu A + 1)

noncomputable def claimBranchWeight {E : Type} [Fintype E] (Adj : E → E → Prop) (mu : E → ℝ)
    (A : E) (I : Finset E) : ℝ :=
  by classical exact (∏ u ∈ I, claimBranchParam mu u) *
    ∏ B ∈ (claimClosedNeighborhood Adj A \ I), (1 - claimBranchParam mu B)

noncomputable def claimBranchNormalizer {E : Type} [Fintype E] (Adj : E → E → Prop) (mu : E → ℝ)
    (A : E) : ℝ :=
  by classical exact ∑ I ∈ (claimClosedNeighborhood Adj A).powerset,
    if claimIndependent E Adj I then claimBranchWeight Adj mu A I else 0

noncomputable def ClaimTree.probability {E : Type} [Fintype E] (Adj : E → E → Prop) (mu : E → ℝ) :
    ClaimTree E → ℝ
  | .node A cs =>
      by classical exact claimBranchWeight Adj mu A (cs.map ClaimTree.label).toFinset /
        claimBranchNormalizer Adj mu A * (cs.map (ClaimTree.probability Adj mu)).prod

def claim_1 : Prop :=
  ∀ (E : Type) [Fintype E] (Adj : E → E → Prop) (mu : E → ℝ),
    (∀ A, 0 < mu A) → ∀ (u : E) (T : ClaimTree E) (A0 : E),
      T.label = A0 → ClaimTree.strong Adj T →
        ClaimTree.probability Adj mu T =
          (mu A0)⁻¹ * ClaimTree.labelProduct (fun A => mu u / claimIndepSum Adj mu A) T

end Audit.A8971
