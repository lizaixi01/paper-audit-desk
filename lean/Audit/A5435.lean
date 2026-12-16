import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5435

open scoped BigOperators

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def dset (P : Finset Plane) : Finset ℝ :=
  P.offDiag.image (fun pq => dist pq.1 pq.2)

noncomputable def fibers (P : Finset Plane) (r : ℝ) : Finset (Plane × Plane) :=
  P.offDiag.filter (fun pq => dist pq.1 pq.2 = r)

noncomputable def qset (P : Finset Plane) : Finset ((Plane × Plane) × (Plane × Plane)) :=
  ((P.product P).product (P.product P)).filter
    (fun q => dist q.1.1 q.1.2 = dist q.2.1 q.2.2 ∧ dist q.1.1 q.1.2 ≠ 0)

noncomputable def qsetC (P : Finset ℂ) : Finset ((ℂ × ℂ) × (ℂ × ℂ)) :=
  ((P.product P).product (P.product P)).filter
    (fun q => dist q.1.1 q.1.2 = dist q.2.1 q.2.2 ∧ dist q.1.1 q.1.2 ≠ 0)

noncomputable def transQuadCount (P : Finset ℂ) : ℕ := by
  classical
  exact ((qsetC P).filter
    (fun q : (ℂ × ℂ) × (ℂ × ℂ) => q.2.1 - q.1.1 = q.2.2 - q.1.2)).card

def GkTransSet (P : Finset ℂ) (k : ℕ) : Set ℂ :=
  {b | k ≤ (P.filter (fun y => y + b ∈ P)).card}

def IsLineN (n : ℕ) (L : AffineSubspace ℝ (Fin n → ℝ)) : Prop :=
  Module.finrank ℝ L.direction = 1

noncomputable def richPoints (n : ℕ) (L : Finset (AffineSubspace ℝ (Fin n → ℝ)))
    (k : ℕ) : Set (Fin n → ℝ) := by
  classical
  exact {x | k ≤ (L.filter (fun l => x ∈ l)).card}

noncomputable def linesThroughCount (n : ℕ) (L : Finset (AffineSubspace ℝ (Fin n → ℝ)))
    (x : Fin n → ℝ) : ℕ := by
  classical
  exact (L.filter (fun l => x ∈ l)).card

noncomputable def linesInPlaneCount (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ)))
    (H : AffineSubspace ℝ (Fin 3 → ℝ)) : ℕ := by
  classical
  exact (L.filter (fun l => l ≤ H)).card

def IsPlane3 (H : AffineSubspace ℝ (Fin 3 → ℝ)) : Prop :=
  Module.finrank ℝ H.direction = 2

noncomputable def jointsSet (n : ℕ) (L : Finset (AffineSubspace ℝ (Fin n → ℝ)))
    : Set (Fin n → ℝ) := by
  classical
  exact {x | ∃ T ⊆ L, T.card = n ∧ (∀ l ∈ T, x ∈ l)
    ∧ Module.finrank ℝ (Finset.sup (α := Submodule ℝ (Fin n → ℝ)) T (fun l => l.direction)) = n}

/-- Theorem 1.3: the higher-dimensional joints estimate. -/
def claim_1 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∃ C : ℝ, 0 < C ∧ ∀ L : Finset (AffineSubspace ℝ (Fin n → ℝ)),
      (∀ l ∈ L, IsLineN n l) →
      ((jointsSet n L).ncard : ℝ) ≤ C * (L.card : ℝ) ^ (((n : ℝ) + 1) / (n : ℝ))

/-- Theorem 1.4: the planar Szemerédi--Trotter estimate. -/
def claim_2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (L : Finset (AffineSubspace ℝ (Fin 2 → ℝ))) (k : ℕ),
    (∀ l ∈ L, IsLineN 2 l) → 1 ≤ k →
    ((richPoints 2 L k).ncard : ℝ)
      ≤ C * ((L.card : ℝ) ^ 2 / (k : ℝ) ^ 3 + (L.card : ℝ) / (k : ℝ))

/-- Theorem 2.11: the plane-only incidence estimate for N^2 lines in R^3. -/
def claim_3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))),
    L.card = N ^ 2 →
    (∀ l ∈ L, IsLineN 3 l) →
    (∀ H : AffineSubspace ℝ (Fin 3 → ℝ), IsPlane3 H → linesInPlaneCount L H ≤ N) →
    ∀ k : ℕ, 3 ≤ k → k ≤ N →
      ((richPoints 3 L k).ncard : ℝ) ≤ C * (N : ℝ) ^ 3 / (k : ℝ) ^ 2

/-- Lemma 2.12: translation quadruples and translation symmetries. -/
def claim_4 : Prop :=
  (∀ P : Finset ℂ, transQuadCount P ≤ P.card ^ 3) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℂ) (k : ℕ), 2 ≤ k → k ≤ P.card →
    ((GkTransSet P k).ncard : ℝ) ≤ C * (P.card : ℝ) ^ 3 / (k : ℝ) ^ 2)

/-- Theorem 4.2: the ham sandwich theorem. -/
def claim_5 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (U : Fin n → Set (Fin n → ℝ)),
    (∀ i, IsOpen (U i)) → (∀ i, MeasureTheory.MeasureSpace.volume (U i) < ⊤) →
    ∃ (a : Fin n → ℝ) (b : ℝ), a ≠ 0 ∧
      ∀ i, MeasureTheory.MeasureSpace.volume (U i ∩ {x | ∑ j, a j * x j < b})
        = MeasureTheory.MeasureSpace.volume (U i ∩ {x | ∑ j, a j * x j > b})

/-- Theorem 4.3: the Stone--Tukey polynomial ham sandwich theorem. -/
def claim_6 : Prop :=
  ∀ (n d M : ℕ), 1 ≤ d → M = Nat.choose (n + d) n - 1 →
    ∀ U : Fin M → Set (Fin n → ℝ),
      (∀ i, IsOpen (U i)) → (∀ i, MeasureTheory.MeasureSpace.volume (U i) < ⊤) →
      ∃ p : MvPolynomial (Fin n) ℝ, p ≠ 0 ∧ p.totalDegree ≤ d ∧
        ∀ i, MeasureTheory.MeasureSpace.volume (U i ∩ {x | MvPolynomial.eval x p < 0})
          = MeasureTheory.MeasureSpace.volume (U i ∩ {x | MvPolynomial.eval x p > 0})

/-- Lemma 4.20: a sufficiently large constant in (4.1) gives
    d <= 10^(-4) L^(1/2), using the degree bound from Lemma 4.8. -/
def claim_7 : Prop :=
  ∀ θ : ℝ, 0 < θ →
    ∃ A0 : ℝ, 0 < A0 ∧
      ∀ A : ℝ, A0 ≤ A →
        ∀ L S k d : ℕ, 0 < L → 0 < S → 3 ≤ k →
          A * (L : ℝ) * Real.sqrt (L : ℝ) / (k : ℝ) ^ 2 + (L : ℝ) / (k : ℝ) ≤ (S : ℝ) →
          (d : ℝ) ≤ θ * (L : ℝ) ^ 2 / ((S : ℝ) * (k : ℝ) ^ 3) →
          (d : ℝ) ≤ (1 / 10000 : ℝ) * Real.sqrt (L : ℝ)

/-- Proposition 4.22: the two-sided incidence range implies the same bound
    as Theorem 4.5. -/
def claim_8 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ)))
    (S : Finset (Fin 3 → ℝ)) (B k : ℕ),
    (∀ l ∈ L, IsLineN 3 l) → 3 ≤ k →
    (∀ H : AffineSubspace ℝ (Fin 3 → ℝ), IsPlane3 H → linesInPlaneCount L H ≤ B) →
    (∀ x ∈ S, k ≤ linesThroughCount 3 L x ∧ linesThroughCount 3 L x ≤ 2 * k) →
    (S.card : ℝ) ≤ C * ((L.card : ℝ) ^ ((3 : ℝ) / 2) / (k : ℝ) ^ 2
      + (L.card : ℝ) * (B : ℝ) / (k : ℝ) ^ 3 + (L.card : ℝ) / (k : ℝ))

end Audit.A5435
