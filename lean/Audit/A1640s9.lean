import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1640s9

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

-- Labelled coordinates are represented by the actual indicator
-- functions of the base polytopes, as in the introduction.
noncomputable def labelled (k m : ℕ) : Set (Point m → ℝ) :=
  convexHull ℝ (indic '' {B : Bases m | ofRank k B})

def orderedParts {n : ℕ} (part : Nat.Partition n) : List ℕ :=
  part.parts.sort (· ≥ ·)

def sumUniform (a b : ℕ) {n : ℕ} (part : Nat.Partition n) : Bases (n*(a+b)) :=
  let sizes := orderedParts part
  {X | ∀ j : Fin sizes.length,
    let beginAt := (sizes.take j.val).sum * (a+b)
    let w := sizes[j]
    (X.filter (fun i => beginAt ≤ i.val ∧ i.val < beginAt+w*(a+b))).card = w*b}

def zFactor {n : ℕ} (part : Nat.Partition n) : ℕ :=
  ∏ i ∈ range n, (i+1)^(part.parts.count (i+1)) * Nat.factorial (part.parts.count (i+1))

-- The overlined indicator in the paper is pointwise, without taking
-- an average over permutations. Interior is relative to the affine span.
def assertion (a b n : ℕ) : Prop :=
  (∀ x : Point (n*(a+b)), indic (catalan a b n) x =
    ∑ part : Nat.Partition n, (zFactor part : ℝ)⁻¹ * indic (sumUniform a b part) x) ∧
  indic (catalan a b n) ∈ intrinsicInterior ℝ (labelled (n*b) (n*(a+b)))

def claim_1 : Prop := ∀ a b n : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ n → assertion a b n

end Audit.A1640s9
