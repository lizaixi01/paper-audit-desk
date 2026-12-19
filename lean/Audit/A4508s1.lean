import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4508s1

open Finset
open scoped Classical
abbrev Bases (m : ℕ) := Set (Finset (Fin m))
abbrev Point (m : ℕ) := Fin m → ℝ

-- Basis exchange on the full labelled ground set, allowing loops.
def ofRank {m : ℕ} (k : ℕ) (B : Bases m) : Prop :=
  B.Nonempty ∧ (∀ X ∈ B, X.card = k) ∧
    ∀ X ∈ B, ∀ Y ∈ B, ∀ x ∈ X, x ∉ Y →
      ∃ y ∈ Y, y ∉ X ∧ insert y (X.erase x) ∈ B

noncomputable def poly {m : ℕ} (B : Bases m) : Set (Point m) :=
  convexHull ℝ ((fun X : Finset (Fin m) => fun i => if i ∈ X then (1:ℝ) else 0) '' B)

noncomputable def indic {m : ℕ} (B : Bases m) (x : Point m) : ℝ :=
  if x ∈ poly B then 1 else 0

-- The bounding subset is (0^a 1^b)^n. For domination in the
-- Schubert order, testing prefixes at the ends of the runs suffices.
def catalan (a b n : ℕ) : Bases (n*(a+b)) :=
  {X | X.card=n*b ∧ ∀ j : ℕ, j ≤ n →
    j*b ≤ (X.filter fun i => i.val < j*(a+b)).card}

-- The orbit average represents the projection to unlabelled
-- Schubert coordinates: the indicators are a linear realization
-- of the labelled coordinates, and relabelling permutes their basis.
noncomputable def projection {m : ℕ} (B : Bases m) (x : Point m) : ℝ :=
  (Nat.factorial m : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin m), indic B (x ∘ σ)

-- The fibres give arbitrary blocks, with their uniform ranks.
def isSum {m : ℕ} (B : Bases m) : Prop :=
  ∃ (block : Fin m → Fin m) (rank : Fin m → ℕ),
    ∀ X, X ∈ B ↔ ∀ j, (X.filter fun i => block i = j).card = rank j

noncomputable def omegaAll (k m : ℕ) : Set (Point m → ℝ) :=
  convexHull ℝ (projection '' {B : Bases m | ofRank k B})
noncomputable def omegaUniform (k m : ℕ) : Set (Point m → ℝ) :=
  convexHull ℝ (projection '' {B : Bases m | ofRank k B ∧ isSum B})

def claim_1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let p := projection (catalan 1 1 n)
    p ∈ omegaAll n (n*2) ∧ p ∉ (omegaAll n (n*2)).extremePoints ℝ ∧
      p ∈ intrinsicInterior ℝ (omegaUniform n (n*2))

end Audit.A4508s1
