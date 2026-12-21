import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9084

open scoped BigOperators

abbrev Vec (n : ℕ) := Fin n → ℝ

abbrev GeoLine (n : ℕ) :=
  {l : AffineSubspace ℝ (Vec n) // Module.finrank ℝ l.direction = 1}

abbrev GeoPlane :=
  {π : AffineSubspace ℝ (Vec 3) // Module.finrank ℝ π.direction = 2}

abbrev Poly3 := MvPolynomial (Fin 3) ℝ

noncomputable def linesThrough {n : ℕ} (L : Finset (GeoLine n)) (x : Vec n) : ℕ := by
  classical
  exact (L.filter fun l => x ∈ l.val).card

noncomputable def richPointSet {n : ℕ} (L : Finset (GeoLine n)) (k : ℕ) : Set (Vec n) := by
  classical
  exact {x | k ≤ linesThrough L x}

noncomputable def richCount {n : ℕ} (L : Finset (GeoLine n)) (k : ℕ) : ℝ :=
  (Set.ncard (richPointSet L k) : ℝ)

noncomputable def intersectionPointSet {n : ℕ} (L : Finset (GeoLine n)) : Set (Vec n) := by
  classical
  exact {x | 2 ≤ linesThrough L x}

noncomputable def intersectionCount {n : ℕ} (L : Finset (GeoLine n)) : ℝ :=
  (Set.ncard (intersectionPointSet L) : ℝ)

noncomputable def linesInPlane (L : Finset (GeoLine 3)) (π : GeoPlane) : ℕ := by
  classical
  exact (L.filter fun l => l.val ≤ π.val).card

def lineInSet (l : GeoLine 3) (S : Set (Vec 3)) : Prop :=
  ∀ x, x ∈ l.val → x ∈ S

def lineIntersects (l₁ l₂ : GeoLine 3) : Prop :=
  ∃ x, x ∈ l₁.val ∧ x ∈ l₂.val

def skewLines (l₁ l₂ : GeoLine 3) : Prop :=
  ¬ lineIntersects l₁ l₂ ∧ l₁.val.direction ≠ l₂.val.direction

noncomputable def regulusSurface (l₁ l₂ l₃ : GeoLine 3) : Set (Vec 3) :=
  {x | ∃ l : GeoLine 3,
    lineIntersects l l₁ ∧ lineIntersects l l₂ ∧ lineIntersects l l₃ ∧ x ∈ l.val}

def IsRegulus (S : Set (Vec 3)) : Prop :=
  ∃ l₁ l₂ l₃ : GeoLine 3,
    skewLines l₁ l₂ ∧ skewLines l₁ l₃ ∧ skewLines l₂ l₃ ∧
      S = regulusSurface l₁ l₂ l₃

noncomputable def linesInRegulus (L : Finset (GeoLine 3)) (R : Set (Vec 3)) : ℕ := by
  classical
  exact (L.filter fun l => lineInSet l R).card

def IsJoint {n : ℕ} (L : Finset (GeoLine n)) (x : Vec n) : Prop :=
  ∃ ls : Fin n → GeoLine n,
    (∀ i, ls i ∈ L) ∧ (∀ i, x ∈ (ls i).val) ∧
    ∃ vs : Fin n → Vec n,
      (∀ i, vs i ∈ (ls i).val.direction) ∧ LinearIndependent ℝ vs

noncomputable def jointSet {n : ℕ} (L : Finset (GeoLine n)) : Set (Vec n) :=
  {x | IsJoint L x}

noncomputable def rhoParam (a b : ℂ) : Vec 3 :=
  let c := b / (1 - a)
  let θ := Complex.arg a
  ![c.re, c.im, Real.cos (θ / 2) / Real.sin (θ / 2)]

noncomputable def Srho (p q : ℂ) : Set (Vec 3) :=
  {r | ∃ a b : ℂ, ‖a‖ = 1 ∧ a ≠ 1 ∧ a * p + b = q ∧ r = rhoParam a b}

noncomputable def ekLinesInPlane (P : Finset ℂ) (π : GeoPlane) : ℕ := by
  classical
  exact ((P.product P).filter fun pq => Srho pq.1 pq.2 ⊆ π.val).card

noncomputable def ekLinesInRegulus (P : Finset ℂ) (R : Set (Vec 3)) : ℕ := by
  classical
  exact ((P.product P).filter fun pq => Srho pq.1 pq.2 ⊆ R).card

noncomputable def polyZeroSet {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Set (Vec n) :=
  {x | MvPolynomial.eval x p = 0}

def lineSubsetZero {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (l : GeoLine n) : Prop :=
  ∀ x ∈ l.val, MvPolynomial.eval x p = 0

noncomputable def CellDecomposition {n : ℕ} (S : Finset (Vec n)) (J : ℕ)
    (p : MvPolynomial (Fin n) ℝ) (cells : Fin (2 ^ J) → Set (Vec n)) : Prop := by
  classical
  exact (∀ i, IsOpen (cells i)) ∧
    (∀ i j, i ≠ j → Disjoint (cells i) (cells j)) ∧
    (⋃ i, cells i) = (polyZeroSet p)ᶜ ∧
    ∀ i, ((S.filter fun x => x ∈ cells i).card : ℝ) ≤
      (2 : ℝ) ^ (-(J : ℤ)) * (S.card : ℝ)

noncomputable def pointsOnLine (S : Finset (Vec 3)) (l : GeoLine 3) : ℕ := by
  classical
  exact (S.filter fun x => x ∈ l.val).card

noncomputable def surfacePoints (p : Poly3) (S : Finset (Vec 3)) : Finset (Vec 3) := by
  classical
  exact S.filter fun x => MvPolynomial.eval x p = 0

noncomputable def surfaceLines (p : Poly3) (L : Finset (GeoLine 3)) : Finset (GeoLine 3) := by
  classical
  exact L.filter fun l => lineSubsetZero p l

noncomputable def primeSurfacePoints (p : Poly3) (L : Finset (GeoLine 3))
    (S : Finset (Vec 3)) : Finset (Vec 3) := by
  classical
  exact (surfacePoints p S).filter fun x => 3 ≤ linesThrough (surfaceLines p L) x

noncomputable def primeLines (p : Poly3) (L : Finset (GeoLine 3))
    (S : Finset (Vec 3)) (k : ℕ) : Finset (GeoLine 3) := by
  classical
  exact (surfaceLines p L).filter fun l =>
    (1 / 200 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) ≤
      (pointsOnLine (primeSurfacePoints p L S) l : ℝ)

noncomputable def gradComponent (p : Poly3) (i : Fin 3) (x : Vec 3) : ℝ :=
  MvPolynomial.eval x (MvPolynomial.pderiv i p)

noncomputable def polyGradient (p : Poly3) (x : Vec 3) : Vec 3 :=
  ![gradComponent p 0 x, gradComponent p 1 x, gradComponent p 2 x]

def CriticalPoint (p : Poly3) (x : Vec 3) : Prop :=
  MvPolynomial.eval x p = 0 ∧ polyGradient p x = 0

def CriticalLine (p : Poly3) (l : GeoLine 3) : Prop :=
  lineSubsetZero p l ∧ ∀ x ∈ l.val, CriticalPoint p x

noncomputable def gridPoints (S : ℕ) : Finset ℂ := by
  classical
  exact ((Finset.Icc (-(2 * S : ℤ)) (2 * S)).product
    (Finset.Icc (-(2 * S : ℤ)) (2 * S))).image
      (fun z => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I)

noncomputable def ekLineFamily (P : Finset ℂ) : Set (Set (Vec 3)) :=
  {l | ∃ p ∈ P, ∃ q ∈ P, l = Srho p q}

noncomputable def lineThrough (x y : Vec 3) : Set (Vec 3) :=
  {z | ∃ t : ℝ, z = (1 - t) • x + t • y}

/-- Theorem 1.2: Incidence bound for N^2 lines in R^3 with O(N) lines in any plane or regulus. -/
def claim_1 : Prop :=
  ∀ Cp Cr : ℝ, 0 < Cp → 0 < Cr →
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (L : Finset (GeoLine 3)) (k : ℕ),
        L.card = N ^ 2 → 2 ≤ k → k ≤ N →
        (∀ π : GeoPlane, (linesInPlane L π : ℝ) ≤ Cp * (N : ℝ)) →
        (∀ R : Set (Vec 3), IsRegulus R → (linesInRegulus L R : ℝ) ≤ Cr * (N : ℝ)) →
        richCount L k ≤ C * (N : ℝ) ^ 3 / (k : ℝ) ^ 2

/-- Theorem 1.3: Higher-dimensional joints estimate for n >= 3. -/
def claim_2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∃ C : ℝ, 0 < C ∧
      ∀ L : Finset (GeoLine n),
        (Set.ncard (jointSet L) : ℝ) ≤
          C * (L.card : ℝ) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ))

/-- Theorem 1.4: Planar Szemeredi-Trotter estimate for k >= 2. -/
def claim_3 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (L : Finset (GeoLine 2)) (k : ℕ), 2 ≤ k →
      richCount L k ≤
        C * ((L.card : ℝ) ^ 2 / (k : ℝ) ^ 3 + (L.card : ℝ) / (k : ℝ))

/-- Proposition 2.8: Genericity of Elekes-Sharir lines L_{pq} = rho(S_{pq} cap G')
    in planes and reguli, with a universal constant C > 0 independent of P. -/
def claim_4 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ P : Finset ℂ,
      (∀ π : GeoPlane, ekLinesInPlane P π ≤ P.card) ∧
      (∀ R : Set (Vec 3), IsRegulus R → (ekLinesInRegulus P R : ℝ) ≤ C * (P.card : ℝ))

/-- Theorem 2.10: Intersection bound for N^2 lines in R^3 with <= N lines per plane
    and <= Cr * N lines per regulus, universally quantified over Cr > 0. -/
def claim_5 : Prop :=
  ∀ Cr : ℝ, 0 < Cr →
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (L : Finset (GeoLine 3)),
        L.card = N ^ 2 →
        (∀ π : GeoPlane, linesInPlane L π ≤ N) →
        (∀ R : Set (Vec 3), IsRegulus R → (linesInRegulus L R : ℝ) ≤ Cr * (N : ℝ)) →
        intersectionCount L ≤ C * (N : ℝ) ^ 3

/-- Theorem 4.1: Polynomial cell decomposition in R^n for n >= 1 with nonzero polynomial p. -/
def claim_6 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Finset (Vec n)) (J : ℕ), 1 ≤ J →
        ∃ (p : MvPolynomial (Fin n) ℝ) (cells : Fin (2 ^ J) → Set (Vec n)),
          p ≠ 0 ∧
          (p.totalDegree : ℝ) ≤ C * (2 : ℝ) ^ ((J : ℝ) / (n : ℝ)) ∧
          CellDecomposition S J p cells

/-- Theorem 4.6: Higher-dimensional Szemeredi-Trotter estimate for k >= 2. -/
def claim_7 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (L : Finset (GeoLine n)) (k : ℕ), 2 ≤ k →
      richCount L k ≤
        C * ((L.card : ℝ) ^ 2 / (k : ℝ) ^ 3 + (L.card : ℝ) / (k : ℝ))

/-- Lemma 4.9: For sufficiently large A (uniform in L, S, k, d), the degree bound
    d <= theta * L^2 / (S * k^3) implies d < 10^(-8) * S * k / L. -/
def claim_8 : Prop :=
  ∀ θ : ℝ, 0 < θ →
    ∃ A₀ : ℝ, 0 < A₀ ∧
      ∀ A : ℝ, A₀ ≤ A →
        ∀ (L S k d : ℕ), 0 < L → 0 < S → 3 ≤ k →
          A * (L : ℝ) ^ ((3 : ℝ) / 2) / (k : ℝ) ^ 2 + (L : ℝ) / (k : ℝ) ≤ (S : ℝ) →
          (d : ℝ) ≤ θ * (L : ℝ) ^ 2 / ((S : ℝ) * (k : ℝ) ^ 3) →
          (d : ℝ) < (1 / 100000000 : ℝ) * (S : ℝ) * (k : ℝ) / (L : ℝ)

/-- Lemma 4.10: A line of L with at least 10^(-8) * S * k / L points of S_Z lies in Z
    when deg(p) < 10^(-8) * S * k / L and k >= 3. -/
def claim_9 : Prop :=
  ∀ (p : Poly3) (L : Finset (GeoLine 3)) (S : Finset (Vec 3)) (k : ℕ) (l : GeoLine 3),
    0 < L.card → 0 < S.card → 3 ≤ k → l ∈ L →
    (p.totalDegree : ℝ) < (1 / 100000000 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) →
    (1 / 100000000 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) ≤
      (pointsOnLine (surfacePoints p S) l : ℝ) →
    lineSubsetZero p l

/-- Lemma 4.11: Under Proposition 4.7, Lemma 4.8, and Lemma 4.10 hypotheses,
    L_Z contains at least (1 / 200) * |L| lines. -/
def claim_10 : Prop :=
  ∀ (L : Finset (GeoLine 3)) (S : Finset (Vec 3)) (p : Poly3) (k : ℕ),
    0 < L.card → 0 < S.card → 3 ≤ k →
    (∀ x ∈ S, k ≤ linesThrough L x ∧ linesThrough L x ≤ 2 * k) →
    (L.card : ℝ) / 100 ≤
      ((L.filter fun l =>
        (1 / 100 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) ≤
          (pointsOnLine S l : ℝ)).card : ℝ) →
    ((S \ surfacePoints p S).card : ℝ) ≤
      (1 / 100000000 : ℝ) * (S.card : ℝ) →
    (∀ l ∈ L, l ∉ surfaceLines p L →
      (pointsOnLine (surfacePoints p S) l : ℝ) <
        (1 / 100000000 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ)) →
    (L.card : ℝ) / 200 ≤ ((surfaceLines p L).card : ℝ)

/-- Lemma 4.13: Under Proposition 4.7, Lemma 4.8, and Lemma 4.10 hypotheses,
    S \ S_Z' contains at most 10^(-7) * |S| points. -/
def claim_11 : Prop :=
  ∀ (L : Finset (GeoLine 3)) (S : Finset (Vec 3)) (p : Poly3) (k : ℕ),
    0 < L.card → 0 < S.card → 3 ≤ k →
    (∀ x ∈ S, k ≤ linesThrough L x ∧ linesThrough L x ≤ 2 * k) →
    ((S \ surfacePoints p S).card : ℝ) ≤
      (1 / 100000000 : ℝ) * (S.card : ℝ) →
    (∀ l ∈ L, l ∉ surfaceLines p L →
      (pointsOnLine (surfacePoints p S) l : ℝ) <
        (1 / 100000000 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ)) →
    ((S \ primeSurfacePoints p L S).card : ℝ) ≤
      (1 / 10000000 : ℝ) * (S.card : ℝ)

/-- Lemma 4.15: If a line contains more than deg(p) distinct critical points of Z
    (points where both p and grad p vanish), then it is a critical line of Z. -/
def claim_12 : Prop :=
  ∀ (p : Poly3) (l : GeoLine 3),
    (∃ T : Finset (Vec 3),
      p.totalDegree < T.card ∧ ∀ x ∈ T, x ∈ l.val ∧ CriticalPoint p x) →
    CriticalLine p l

/-- Lemma 4.18: Under Proposition 4.7, Lemma 4.10, and Lemma 4.13 hypotheses,
    L_Z' contains at least (1 / 200) * |L| lines. -/
def claim_13 : Prop :=
  ∀ (L : Finset (GeoLine 3)) (S : Finset (Vec 3)) (p : Poly3) (k : ℕ),
    0 < L.card → 0 < S.card → 3 ≤ k →
    (∀ x ∈ S, k ≤ linesThrough L x ∧ linesThrough L x ≤ 2 * k) →
    (L.card : ℝ) / 100 ≤
      ((L.filter fun l =>
        (1 / 100 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) ≤
          (pointsOnLine S l : ℝ)).card : ℝ) →
    ((S \ primeSurfacePoints p L S).card : ℝ) ≤
      (1 / 10000000 : ℝ) * (S.card : ℝ) →
    (∀ l ∈ L, l ∉ surfaceLines p L →
      (pointsOnLine (surfacePoints p S) l : ℝ) <
        (1 / 100000000 : ℝ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ)) →
    (L.card : ℝ) / 200 ≤ ((primeLines p L S k).card : ℝ)

/-- Lemma 4.19: A squarefree nonzero polynomial surface Z of degree d contains
    at most d^2 critical lines (stated via arbitrary finite sets to avoid ncard junk values). -/
def claim_14 : Prop :=
  ∀ p : Poly3, p ≠ 0 → Squarefree p →
    ∀ L : Finset (GeoLine 3),
      (∀ l ∈ L, CriticalLine p l) → L.card ≤ p.totalDegree ^ 2

/-- Lemma 5.1: For positive integers a, b, c, d <= S, the line from (a, b, 0) to (c, d, 1)
    belongs to the Elekes-Sharir line family {rho(S_{pq} cap G')} of the 2S-grid. -/
def claim_15 : Prop :=
  ∀ S : ℕ, 1 ≤ S →
    ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
      a ≤ S → b ≤ S → c ≤ S → d ≤ S →
      lineThrough ![(a : ℝ), (b : ℝ), 0] ![(c : ℝ), (d : ℝ), 1] ∈
        ekLineFamily (gridPoints S)

end Audit.A9084
