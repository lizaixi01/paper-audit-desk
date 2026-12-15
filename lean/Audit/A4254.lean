import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4254

open scoped BigOperators
open scoped Classical

abbrev Vec3 := Fin 3 → ℝ

abbrev GeoLine :=
  {l : AffineSubspace ℝ Vec3 // Module.finrank ℝ l.direction = 1}

noncomputable def linesThrough (L : Finset GeoLine) (x : Vec3) : ℕ := by
  classical
  exact (L.filter fun l => x ∈ l.val).card

noncomputable def pointsOn (l : GeoLine) (S : Finset Vec3) : ℕ := by
  classical
  exact (S.filter fun x => x ∈ l.val).card

noncomputable def surfacePoints (S : Finset Vec3)
    (p : MvPolynomial (Fin 3) ℝ) : Finset Vec3 := by
  classical
  exact S.filter fun x => MvPolynomial.eval x p = 0

noncomputable def surfaceLines (L : Finset GeoLine)
    (p : MvPolynomial (Fin 3) ℝ) : Finset GeoLine := by
  classical
  exact L.filter fun l => ∀ x, x ∈ l.val → MvPolynomial.eval x p = 0

noncomputable def primePoints (S : Finset Vec3) (L : Finset GeoLine)
    (p : MvPolynomial (Fin 3) ℝ) : Finset Vec3 := by
  classical
  exact (surfacePoints S p).filter fun x => 3 ≤ linesThrough (surfaceLines L p) x

noncomputable def primeLines (L : Finset GeoLine) (S : Finset Vec3)
    (p : MvPolynomial (Fin 3) ℝ) (k : ℕ) : Finset GeoLine := by
  classical
  exact (surfaceLines L p).filter fun l =>
    (1 / 200 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) ≤
      (pointsOn l (primePoints S L p) : ℝ)

def claim_1 : Prop :=
  ∀ (L S k d : ℕ) (θ : ℝ),
    0 < L → 0 < S → 0 < k → 0 < θ →
    (d : ℝ) ≤ θ * (L : ℝ)^2 * (k : ℝ)^3 / (S : ℝ) →
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      (S : ℝ) ≥ A * (L : ℝ)^(3 / 2 : ℝ) / (k : ℝ)^2 + (L : ℝ) / (k : ℝ) →
      (d : ℝ) < (1 / 100000000 : ℝ) * (S : ℝ) * (k : ℝ) / (L : ℝ)

def claim_2 : Prop :=
  ∀ (L : Finset GeoLine) (S : Finset Vec3)
    (p : MvPolynomial (Fin 3) ℝ) (k : ℕ),
    0 < L.card → 0 < S.card →
    (∀ x ∈ S, linesThrough L x ≤ 2 * k) →
    (L.card : ℝ) / 100 ≤
      ((L.filter fun l =>
        (1 / 100 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) ≤
          (pointsOn l S : ℝ)).card : ℝ) →
    ((S \ surfacePoints S p).card : ℝ) ≤
      (1 / 100000000 : ℝ) * (S.card : ℝ) →
    (∀ l ∈ L, l ∉ surfaceLines L p →
      (pointsOn l (surfacePoints S p) : ℝ) <
        (1 / 100000000 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ)) →
    (L.card : ℝ) / 200 ≤ ((surfaceLines L p).card : ℝ)

def claim_3 : Prop :=
  ∀ (L : Finset GeoLine) (S : Finset Vec3)
    (p : MvPolynomial (Fin 3) ℝ) (k : ℕ),
    3 ≤ k → 0 < S.card →
    (∀ x ∈ S, k ≤ linesThrough L x) →
    (∀ l ∈ L, l ∉ surfaceLines L p →
      (pointsOn l (surfacePoints S p) : ℝ) ≤
        (1 / 100000000 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ)) →
    ((surfacePoints S p \ primePoints S L p).card : ℝ) ≤
      (1 / 10000000 : ℝ) * (S.card : ℝ)

def claim_4 : Prop :=
  ∀ (L : Finset GeoLine) (S : Finset Vec3)
    (p : MvPolynomial (Fin 3) ℝ) (k : ℕ),
    0 < L.card → 0 < S.card →
    (L.card : ℝ) / 100 ≤
      ((L.filter fun l =>
        (1 / 100 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) ≤
          (pointsOn l S : ℝ)).card : ℝ) →
    (∀ x ∈ S, linesThrough L x ≤ 2 * k) →
    ((S \ primePoints S L p).card : ℝ) ≤
      (1 / 10000000 : ℝ) * (S.card : ℝ) →
    (L.card : ℝ) / 200 ≤ ((primeLines L S p k).card : ℝ)

def claim_5 : Prop :=
  ∀ (L S k d : ℕ) (θ : ℝ),
    0 < L → 0 < S → 0 < k → 0 < θ →
    (d : ℝ) ≤ θ * (L : ℝ)^2 * (k : ℝ)^3 / (S : ℝ) →
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      (S : ℝ) ≥ A * (L : ℝ)^(3 / 2 : ℝ) / (k : ℝ)^2 + (L : ℝ) / (k : ℝ) →
      (d : ℝ) ≤ (1 / 10000 : ℝ) * Real.sqrt (L : ℝ)

end Audit.A4254
