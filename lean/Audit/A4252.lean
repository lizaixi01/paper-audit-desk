import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4252

open scoped BigOperators

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def dset (P : Finset Plane) : Finset ℝ :=
  P.offDiag.image (fun pq => dist pq.1 pq.2)

noncomputable def qset (P : Finset Plane) : Finset ((Plane × Plane) × (Plane × Plane)) :=
  ((P.product P).product (P.product P)).filter
    (fun q => dist q.1.1 q.1.2 = dist q.2.1 q.2.2 ∧ dist q.1.1 q.1.2 ≠ 0)

abbrev Mot := { f : ℂ → ℂ // ∃ (a b : ℂ), ‖a‖ = 1 ∧ ∀ z, f z = a * z + b }

def claim_1 : Prop :=
  ∀ P : Finset Plane,
    ((dset P).card : ℝ) ≥
      (((P.card : ℝ)^4 - 2 * (P.card : ℝ)^3) / ((qset P).card : ℝ))

def claim_2 : Prop :=
  ∀ (P : Finset ℂ) (p1 p2 p3 p4 : ℂ),
    p1 ∈ P → p2 ∈ P → p3 ∈ P → p4 ∈ P →
    ‖p2 - p1‖ = ‖p4 - p3‖ → p1 ≠ p2 →
    ∃! g : Mot, g.1 p1 = p3 ∧ g.1 p2 = p4

def claim_3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ P : Finset Plane, 2 ≤ P.card →
    ((dset P).card : ℝ) > C * (P.card : ℝ) / Real.log (P.card : ℝ)

abbrev Vec (n : ℕ) := Fin n → ℝ

abbrev GeoLine (n : ℕ) :=
  {l : AffineSubspace ℝ (Vec n) // Module.finrank ℝ l.direction = 1}

abbrev GeoPlane :=
  {π : AffineSubspace ℝ (Vec 3) // Module.finrank ℝ π.direction = 2}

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

def claim_4 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∃ C : ℝ, 0 < C ∧
      ∀ L : Finset (GeoLine n),
        (Set.ncard (jointSet L) : ℝ) ≤
          C * (L.card : ℝ) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ))

def claim_5 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (L : Finset (GeoLine 2)) (k : ℕ), 1 ≤ k →
      richCount L k ≤
        C * ((L.card : ℝ)^2 / (k : ℝ)^3 + (L.card : ℝ) / (k : ℝ))

def claim_6 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ P : Finset Plane,
      ((qset P).card : ℝ) ≤ C * (P.card : ℝ)^3 * Real.log (P.card : ℝ)

noncomputable def cQset (P : Finset ℂ) : Finset ((ℂ × ℂ) × (ℂ × ℂ)) := by
  classical
  exact ((P.product P).product (P.product P)).filter
    (fun q => dist q.1.1 q.1.2 = dist q.2.1 q.2.2 ∧ dist q.1.1 q.1.2 ≠ 0)

noncomputable def motionImage (P : Finset ℂ) (g : Mot) : Finset ℂ := by
  classical
  exact P.image g.1

noncomputable def overlapCard (P : Finset ℂ) (g : Mot) : ℕ := by
  classical
  exact (P ∩ motionImage P g).card

noncomputable def elekesFiber (P : Finset ℂ) (g : Mot) : Finset ((ℂ × ℂ) × (ℂ × ℂ)) := by
  classical
  exact (cQset P).filter fun q => g.1 q.1.1 = q.2.1 ∧ g.1 q.1.2 = q.2.2

noncomputable def partialSymmetries (P : Finset ℂ) (k : ℕ) : Set Mot :=
  {g | k ≤ overlapCard P g}

def claim_7 : Prop :=
  ∀ (P : Finset ℂ) (g : Mot) (k : ℕ),
    overlapCard P g = k → (elekesFiber P g).card = 2 * k.choose 2

def claim_8 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (P : Finset ℂ) (k : ℕ), 2 ≤ k → k ≤ P.card →
      (Set.ncard (partialSymmetries P k) : ℝ) ≤
        C * (P.card : ℝ)^3 / (k : ℝ)^2

noncomputable def curveIncidence (P : Finset ℂ) (g : Mot) : ℕ := by
  classical
  exact ((P.product P).filter fun pq => g.1 pq.1 = pq.2).card

def claim_9 : Prop :=
  ∀ (P : Finset ℂ) (g : Mot) (k : ℕ),
    k ≤ overlapCard P g ↔ k ≤ curveIncidence P g

noncomputable def rhoParam (a b : ℂ) : Vec 3 :=
  let c := b / (1 - a)
  let θ := Complex.arg a
  ![c.re, c.im, Real.cos (θ / 2) / Real.sin (θ / 2)]

noncomputable def Srho (p q : ℂ) : Set (Vec 3) :=
  {r | ∃ a b : ℂ, ‖a‖ = 1 ∧ a ≠ 1 ∧ a * p + b = q ∧ r = rhoParam a b}

def IsAffineLine (S : Set (Vec 3)) : Prop :=
  ∃ l : GeoLine 3, S = {x | x ∈ l.val}

def claim_10 : Prop :=
  ∀ p q : ℂ, IsAffineLine (Srho p q)

def claim_11 : Prop :=
  ∃ Cr C : ℝ, 0 < Cr ∧ 0 < C ∧
    ∀ (N : ℕ) (L : Finset (GeoLine 3)),
      L.card = N^2 →
      (∀ π : GeoPlane, (linesInPlane L π : ℝ) ≤ (N : ℝ)) →
      (∀ R : Set (Vec 3), IsRegulus R → (linesInRegulus L R : ℝ) ≤ Cr * (N : ℝ)) →
      intersectionCount L ≤ C * (N : ℝ)^3

def claim_12 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (L : Finset (GeoLine 3)) (k : ℕ),
      L.card = N^2 → 3 ≤ k → k ≤ N →
      (∀ π : GeoPlane, (linesInPlane L π : ℝ) ≤ (N : ℝ)) →
      richCount L k ≤ C * (N : ℝ)^3 / (k : ℝ)^2

def IsTranslation (g : Mot) : Prop :=
  ∃ b : ℂ, ∀ z : ℂ, g.1 z = z + b

noncomputable def translationFiber (P : Finset ℂ) : Finset ((ℂ × ℂ) × (ℂ × ℂ)) := by
  classical
  exact (cQset P).filter fun q => q.2.1 - q.1.1 = q.2.2 - q.1.2

noncomputable def translationPartialSymmetries (P : Finset ℂ) (k : ℕ) : Set Mot :=
  {g | IsTranslation g ∧ k ≤ overlapCard P g}

def claim_13 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ P : Finset ℂ,
      (translationFiber P).card ≤ P.card^3 ∧
      ∀ k : ℕ, 2 ≤ k → k ≤ P.card →
        (Set.ncard (translationPartialSymmetries P k) : ℝ) ≤
          C * (P.card : ℝ)^3 / (k : ℝ)^2

def claim_14 : Prop :=
  ∃ Cr C : ℝ, 0 < Cr ∧ 0 < C ∧
    ∀ (N : ℕ) (L : Finset (GeoLine 3)) (k : ℕ),
      L.card = N^2 → 2 ≤ k → k ≤ N →
      (∀ π : GeoPlane, (linesInPlane L π : ℝ) ≤ (N : ℝ)) →
      (∀ R : Set (Vec 3), IsRegulus R → (linesInRegulus L R : ℝ) ≤ Cr * (N : ℝ)) →
      richCount L k ≤ C * (N : ℝ)^3 / (k : ℝ)^2

noncomputable def Lpq (p q : ℂ) : Set (Vec 3) :=
  {x | ∃ t : ℝ,
    x = ![(p.re + q.re) / 2, (p.im + q.im) / 2, 0] +
      t • ![(q.im - p.im) / 2, (p.re - q.re) / 2, 1]}

noncomputable def ekLinesInPlane (P : Finset ℂ) (π : GeoPlane) : ℕ := by
  classical
  exact ((P.product P).filter fun pq => Lpq pq.1 pq.2 ⊆ π.val).card

noncomputable def ekLinesInRegulus (P : Finset ℂ) (R : Set (Vec 3)) : ℕ := by
  classical
  exact ((P.product P).filter fun pq => Lpq pq.1 pq.2 ⊆ R).card

def claim_15 : Prop :=
  ∀ P : Finset ℂ,
    (∀ π : GeoPlane, ekLinesInPlane P π ≤ P.card) ∧
    ∃ C : ℝ, 0 < C ∧
      ∀ R : Set (Vec 3), IsRegulus R → (ekLinesInRegulus P R : ℝ) ≤ C * (P.card : ℝ)

def IsRuling (R : Set (Vec 3)) (S : Set (Set (Vec 3))) : Prop :=
  (∀ l ∈ S, l ⊆ R) ∧
    ∀ x ∈ R, ∃! l : Set (Vec 3), l ∈ S ∧ x ∈ l

def claim_16 : Prop :=
  ∀ (p : ℂ) (R : Set (Vec 3)), IsRegulus R →
    (∃ qs : Fin 5 → ℂ, Function.Injective qs ∧ ∀ i, Lpq p (qs i) ⊆ R) →
    ∃ S : Set (Set (Vec 3)), IsRuling R S ∧
      ∀ l ∈ S, ∃ q : ℂ, l = Lpq p q

abbrev Poly3 := MvPolynomial (Fin 3) ℝ

noncomputable def polyZeroSet {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Set (Vec n) :=
  {x | MvPolynomial.eval x p = 0}

def lineSubsetZero {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (l : GeoLine n) : Prop :=
  ∀ x ∈ l.val, MvPolynomial.eval x p = 0

def CommonFactor (p q : Poly3) : Prop :=
  ∃ r : Poly3, ¬ IsUnit r ∧ r ∣ p ∧ r ∣ q

def claim_17 : Prop :=
  ∀ (p q : Poly3) (m n : ℕ),
    p.totalDegree = m → q.totalDegree = n →
    ∀ lines : Finset (GeoLine 3),
      lines.card = m * n + 1 →
      (∀ l ∈ lines, lineSubsetZero p l ∧ lineSubsetZero q l) →
      CommonFactor p q

noncomputable def CellDecomposition {n : ℕ} (S : Finset (Vec n)) (J : ℕ)
    (p : MvPolynomial (Fin n) ℝ) (cells : Fin (2^J) → Set (Vec n)) : Prop := by
  classical
  exact (∀ i, IsOpen (cells i)) ∧
    (∀ i j, i ≠ j → Disjoint (cells i) (cells j)) ∧
    (⋃ i, cells i) = (polyZeroSet p)ᶜ ∧
    ∀ i, ((S.filter fun x => x ∈ cells i).card : ℝ) ≤
      (2 : ℝ)^(-(J : ℤ)) * (S.card : ℝ)

def claim_18 : Prop :=
  ∀ n : ℕ,
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Finset (Vec n)) (J : ℕ), 1 ≤ J →
        ∃ (p : MvPolynomial (Fin n) ℝ) (cells : Fin (2^J) → Set (Vec n)),
          (p.totalDegree : ℝ) ≤ C * (2 : ℝ)^((J : ℝ) / (n : ℝ)) ∧
          CellDecomposition S J p cells

def claim_19 : Prop :=
  ∀ n : ℕ,
    ∀ U : Fin n → Set (Vec n),
      (∀ i, IsOpen (U i)) →
      (∀ i, MeasureTheory.volume (U i) < ⊤) →
      ∃ f : Vec n →L[ℝ] ℝ, f ≠ 0 ∧
        ∃ c : ℝ, ∀ i,
          MeasureTheory.volume (U i ∩ {x | f x = c}) =
            MeasureTheory.volume (U i) / 2

def claim_20 : Prop :=
  ∀ (n d : ℕ), 1 ≤ d →
    ∀ U : Fin (Nat.choose (n + d) n - 1) → Set (Vec n),
      (∀ i, IsOpen (U i)) →
      (∀ i, MeasureTheory.volume (U i) < ⊤) →
      ∃ p : MvPolynomial (Fin n) ℝ, p ≠ 0 ∧ p.totalDegree ≤ d ∧
        ∀ i, MeasureTheory.volume (U i ∩ polyZeroSet p) =
          MeasureTheory.volume (U i) / 2

def BisectsFinite {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (S : Finset (Vec n)) : Prop :=
  ((S.filter fun x => 0 < MvPolynomial.eval x p).card : ℝ) ≤ (S.card : ℝ) / 2 ∧
  ((S.filter fun x => MvPolynomial.eval x p < 0).card : ℝ) ≤ (S.card : ℝ) / 2

def claim_21 : Prop :=
  ∀ (n d : ℕ), 1 ≤ d →
    ∀ S : Fin (Nat.choose (n + d) n - 1) → Finset (Vec n),
      ∃ p : MvPolynomial (Fin n) ℝ, p ≠ 0 ∧ p.totalDegree ≤ d ∧
        ∀ i, BisectsFinite p (S i)

def claim_22 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (L : Finset (GeoLine 3)) (B k : ℕ), 3 ≤ k →
      (∀ π : GeoPlane, linesInPlane L π ≤ B) →
      richCount L k ≤
        C * ((L.card : ℝ)^((3 : ℝ) / 2) / (k : ℝ)^2 +
          (L.card : ℝ) * (B : ℝ) / (k : ℝ)^3 + (L.card : ℝ) / (k : ℝ))

def claim_23 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (L : Finset (GeoLine n)) (k : ℕ), 1 ≤ k →
      richCount L k ≤
        C * ((L.card : ℝ)^2 / (k : ℝ)^3 + (L.card : ℝ) / (k : ℝ))

noncomputable def pointsOnLine (S : Finset (Vec 3)) (l : GeoLine 3) : ℕ := by
  classical
  exact (S.filter fun x => x ∈ l.val).card

def UniformLines (L : Finset (GeoLine 3)) (S : Finset (Vec 3)) (k B : ℕ) : Prop :=
  3 ≤ k ∧
  (∀ π : GeoPlane, linesInPlane L π ≤ B) ∧
  (∀ x ∈ S, k ≤ linesThrough L x ∧ linesThrough L x ≤ 2 * k) ∧
  ((L.filter fun l =>
    ((pointsOnLine S l : ℝ) ≥
      (S.card : ℝ) * (k : ℝ) / (100 * (L.card : ℝ)))).card : ℝ) ≥
    (L.card : ℝ) / 100

def claim_24 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (L : Finset (GeoLine 3)) (S : Finset (Vec 3)) (k B : ℕ),
      UniformLines L S k B →
      (S.card : ℝ) ≤
        C * ((L.card : ℝ)^((3 : ℝ) / 2) / (k : ℝ)^2 +
          (L.card : ℝ) * (B : ℝ) / (k : ℝ)^3 + (L.card : ℝ) / (k : ℝ))

def claim_25 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (L : Finset (GeoLine 3)) (S : Finset (Vec 3)) (k B : ℕ),
      3 ≤ k →
      (∀ π : GeoPlane, linesInPlane L π ≤ B) →
      (∀ x ∈ S, k ≤ linesThrough L x ∧ linesThrough L x ≤ 2 * k) →
      (S.card : ℝ) ≤
        C * ((L.card : ℝ)^((3 : ℝ) / 2) / (k : ℝ)^2 +
          (L.card : ℝ) * (B : ℝ) / (k : ℝ)^3 + (L.card : ℝ) / (k : ℝ))

noncomputable def gridPoints (S : ℕ) : Finset ℂ := by
  classical
  exact ((Finset.Icc (-(2 * S : ℤ)) (2 * S)).product
    (Finset.Icc (-(2 * S : ℤ)) (2 * S))).image
      (fun z => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I)

noncomputable def ekLineFamily (P : Finset ℂ) : Set (Set (Vec 3)) :=
  {l | ∃ p ∈ P, ∃ q ∈ P, l = Lpq p q}

noncomputable def lineThrough (x y : Vec 3) : Set (Vec 3) :=
  {z | ∃ t : ℝ, z = (1 - t) • x + t • y}

def claim_26 : Prop :=
  ∀ S : ℕ, 1 ≤ S →
    ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
      a ≤ S → b ≤ S → c ≤ S → d ≤ S →
      lineThrough ![(a : ℝ), (b : ℝ), 0] ![(c : ℝ), (d : ℝ), 1] ∈
        ekLineFamily (gridPoints S)

noncomputable def gridQuadruples (S : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := by
  classical
  exact (Finset.Icc 1 S).product (Finset.Icc 1 S) |>.product
    ((Finset.Icc 1 S).product (Finset.Icc 1 S))

noncomputable def gridRichPointSet (S k : ℕ) : Set (Vec 3) :=
  {x | k ≤ Set.ncard {l : Set (Vec 3) |
    ∃ q ∈ gridQuadruples S,
      l = lineThrough ![(q.1.1 : ℝ), (q.1.2 : ℝ), 0]
        ![(q.2.1 : ℝ), (q.2.2 : ℝ), 1] ∧ x ∈ l}}

def claim_27 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (S k : ℕ), 1 ≤ S → 2 ≤ k → (k : ℝ) ≤ (S : ℝ)^2 / 400 →
      c * (S : ℝ)^6 / (k : ℝ)^2 ≤
        (Set.ncard (gridRichPointSet S k) : ℝ)

def LargeSetting (L : Finset (GeoLine 3)) (S : Finset (Vec 3)) (k B : ℕ) (A : ℝ) : Prop :=
  0 < A ∧ UniformLines L S k B ∧
    A * (L.card : ℝ)^((3 : ℝ) / 2) / (k : ℝ)^2 + (L.card : ℝ) / (k : ℝ) ≤
      (S.card : ℝ)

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

def claim_28 : Prop :=
  ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 < C ∧
    ∀ (L : Finset (GeoLine 3)) (S : Finset (Vec 3)) (k B : ℕ) (A : ℝ),
      LargeSetting L S k B A → A₀ ≤ A →
      ∃ p : Poly3, p ≠ 0 ∧
        (p.totalDegree : ℝ) ≤
          C * (L.card : ℝ)^2 * (S.card : ℝ)^(-1 : ℤ) * (k : ℝ)^(-3 : ℤ) ∧
        (1 - (10 : ℝ)^(-8 : ℤ)) * (S.card : ℝ) ≤
          ((surfacePoints p S).card : ℝ)

def claim_29 : Prop :=
  ∀ (p : Poly3) (L : Finset (GeoLine 3)) (S : Finset (Vec 3)) (k : ℕ)
    (l : GeoLine 3), l ∈ L →
    (p.totalDegree : ℝ) ≤
      (10 : ℝ)^(-8 : ℤ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) →
    (10 : ℝ)^(-8 : ℤ) * (S.card : ℝ) * (k : ℝ) / (L.card : ℝ) ≤
      (pointsOnLine (surfacePoints p S) l : ℝ) →
    lineSubsetZero p l

noncomputable def gradComponent (p : Poly3) (i : Fin 3) (x : Vec 3) : ℝ :=
  MvPolynomial.eval x (MvPolynomial.pderiv i p)

noncomputable def polyGradient (p : Poly3) (x : Vec 3) : Vec 3 :=
  ![gradComponent p 0 x, gradComponent p 1 x, gradComponent p 2 x]

def CriticalPoint (p : Poly3) (x : Vec 3) : Prop :=
  polyGradient p x = 0

def RegularPoint (p : Poly3) (x : Vec 3) : Prop :=
  MvPolynomial.eval x p = 0 ∧ ¬ CriticalPoint p x

noncomputable def tangentDot (v w : Vec 3) : ℝ := ∑ i, v i * w i

noncomputable def secondDerivative (p : Poly3) (x v w : Vec 3) : ℝ :=
  ∑ i, ∑ j, v i * w j *
    MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.pderiv i p))

def FlatPoint (p : Poly3) (x : Vec 3) : Prop :=
  RegularPoint p x ∧
    ∀ v w : Vec 3, tangentDot (polyGradient p x) v = 0 → tangentDot (polyGradient p x) w = 0 →
      secondDerivative p x v w = 0

def claim_30 : Prop :=
  ∀ (p : Poly3) (L : Finset (GeoLine 3)) (S : Finset (Vec 3)),
    ∀ x ∈ primeSurfacePoints p L S, CriticalPoint p x ∨ FlatPoint p x

def CriticalLine (p : Poly3) (l : GeoLine 3) : Prop :=
  lineSubsetZero p l ∧ ∀ x ∈ l.val, CriticalPoint p x

noncomputable def criticalPointsOnLine (p : Poly3) (l : GeoLine 3) : ℕ :=
  Set.ncard {x | x ∈ l.val ∧ CriticalPoint p x}

def claim_31 : Prop :=
  ∀ (p : Poly3) (l : GeoLine 3),
    (p.totalDegree : ℝ) < (criticalPointsOnLine p l : ℝ) → CriticalLine p l

def claim_32 : Prop :=
  ∀ p : Poly3,
    (Set.ncard {l : GeoLine 3 | CriticalLine p l} : ℝ) ≤ (p.totalDegree : ℝ)^2

end Audit.A4252
