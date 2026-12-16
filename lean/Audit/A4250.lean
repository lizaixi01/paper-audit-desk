import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4250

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

end Audit.A4250
