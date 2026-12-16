import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4421s7

open Filter
open scoped Classical Topology

abbrev Fam (n : ℕ) := Finset (Finset (Fin n))

def vertices (n r : ℕ) : Fam n :=
  Finset.powersetCard r Finset.univ

noncomputable def edges {n : ℕ} (A : Fam n) : Finset (Fam n) :=
  (A.powersetCard 2).filter fun B => (B : Set (Finset (Fin n))).Pairwise Disjoint

def starSize (n r : ℕ) := (n-1).choose (r-1)

noncomputable def threshold (n r : ℕ) : ℝ :=
  (((r : ℝ)+1) * Real.log n - r * Real.log r) / starSize n r

def degree {n : ℕ} (A : Fam n) (x : Fin n) : ℕ :=
  (A.filter fun S => x ∈ S).card

noncomputable def heavy {n : ℕ} (r : ℕ) (A : Fam n) : Finset (Fin n) :=
  Finset.univ.filter fun x => 1 / (Real.log n)^2 ≤ (degree A x : ℝ) / starSize n r

noncomputable def limitDeg (n r : ℕ) (ε : ℝ) : ℝ :=
  (1-ε/2) * starSize n r / ((r : ℝ)+1)

noncomputable def countMean {n : ℕ} (r : ℕ) (ε : ℝ) (A : Fam n) : ℝ :=
  let p := (1+ε) * threshold n r
  let D := heavy r A
  let candidates := ((vertices n r).powersetCard (starSize n r)).filter fun B =>
    (∀ x, (degree B x : ℝ) ≤ limitDeg n r ε) ∧ heavy r B = D ∧
    (∀ x ∈ D, degree B x = degree A x)
  ∑ B ∈ candidates, (1-p) ^ (edges B).card

def claim_1 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ε < 1/2 → ∀ r : ℕ → ℕ,
    (∀ᶠ n in atTop, 2 ≤ r n ∧ (r n : ℝ) ≤ Real.log n) →
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ A ⊆ vertices n (r n), A.card = starSize n (r n) →
      (∀ x, (degree A x : ℝ) < limitDeg n (r n) ε) →
      countMean (r n) ε A ≤ ((r n : ℝ) / n) ^ (((3:ℝ)/10 + u n) * starSize n (r n))

end Audit.A4421s7
