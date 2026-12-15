import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555s13

open Set Finset

/- Segments connecting two points of the plane. -/
def segSet (u v : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {w | ∃ t ∈ Set.Icc 0 1, w = u + t • (v - u)}

/- The closed ray emanating from q in direction σ (σ ≠ 0 in all uses below). -/
def raySet (q σ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {w | ∃ t, 0 ≤ t ∧ w = q + t • σ}

/- A ray emanating from q in direction σ is exposed if it meets fewer than
   n²/9 segments connecting point pairs of P, where n = |P|. -/
def exposedRay (P : Finset (ℝ × ℝ)) (q σ : ℝ × ℝ) : Prop :=
  σ ≠ 0 ∧
    ({pp : (ℝ × ℝ) × (ℝ × ℝ) |
        pp ∈ ((P : Set (ℝ × ℝ)) ×ˢ (P : Set (ℝ × ℝ))) ∧ pp.1 ≠ pp.2 ∧
        (segSet pp.1 pp.2 ∩ raySet q σ).Nonempty}.ncard : ℝ)
      < (P.card : ℝ) ^ 2 / 9

/- The two closed regions bounded by ray(q,σ) and ray(q,τ). -/
def coneSmall (q σ τ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {w | ∃ a, ∃ b, 0 ≤ a ∧ 0 ≤ b ∧ w = q + a • σ + b • τ}

def coneReflex (q σ τ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {w | ∃ a, ∃ b, 0 ≤ a ∧ 0 ≤ b ∧ w = q + a • (-σ) + b • (-τ)}

/- ray(q,ϱ) lies in the region iff its direction ϱ lies in the corresponding
   cone of directions. -/
def dirSmall (ϱ σ τ : ℝ × ℝ) : Prop :=
  ∃ a, ∃ b, 0 ≤ a ∧ 0 ≤ b ∧ ϱ = a • σ + b • τ

def dirReflex (ϱ σ τ : ℝ × ℝ) : Prop :=
  ∃ a, ∃ b, 0 ≤ a ∧ 0 ≤ b ∧ ϱ = a • (-σ) + b • (-τ)

/- A region contains fewer than n/3 points of P. -/
def fewPts (P : Finset (ℝ × ℝ)) (region : Set (ℝ × ℝ)) : Prop :=
  (((P : Set (ℝ × ℝ)) ∩ region).ncard : ℝ) < (P.card : ℝ) / 3

/- The disk D and its boundary S¹. -/
def diskSet (R : ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ^ 2 + x.2 ^ 2 ≤ R ^ 2}

def circleSet (R : ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ^ 2 + x.2 ^ 2 = R ^ 2}

/- The set I. -/
def Iset (P : Finset (ℝ × ℝ)) (R : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {pp | pp.1 ∈ diskSet R ∧ pp.2 ∈ circleSet R ∧
    (exposedRay P pp.1 pp.2 ∨
      ∃ σ, ∃ τ, σ ≠ 0 ∧ τ ≠ 0 ∧
        exposedRay P pp.1 σ ∧ exposedRay P pp.1 τ ∧
        ((dirSmall pp.2 σ τ ∧ fewPts P (coneSmall pp.1 σ τ)) ∨
          (dirReflex pp.2 σ τ ∧ fewPts P (coneReflex pp.1 σ τ))))}

def IqSet (P : Finset (ℝ × ℝ)) (R : ℝ) (q : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {ϱ | ϱ ∈ circleSet R ∧ (q, ϱ) ∈ Iset P R}

/- Closed subintervals (arcs) of S¹. -/
def circleArc (R a b : ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ^ 2 + x.2 ^ 2 = R ^ 2 ∧
    ∃ t ∈ Set.Icc a b, x = (R * Real.cos t, R * Real.sin t)}

def subintervalOf (R : ℝ) (s : Set (ℝ × ℝ)) : Prop :=
  ∃ a, ∃ b, a ≤ b ∧ b - a < 2 * Real.pi ∧ s = circleArc R a b

/- Openness as a subset of D × S¹ (subspace topology via the metric). -/
def openRel (U s : Set ((ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  ∀ x ∈ s, ∃ ε, 0 < ε ∧ ∀ y ∈ U, dist x y < ε → y ∈ s

def claim_1 : Prop :=
  ∀ (P : Finset (ℝ × ℝ)),
    (∀ q : ℝ × ℝ, ∃ σ, σ ≠ 0 ∧ exposedRay P q σ) →
    ∀ R : ℝ, 0 < R → (∀ p ∈ P, p ∈ diskSet R) →
      (openRel ((diskSet R) ×ˢ (circleSet R)) (Iset P R) ∧
        (∀ ϱ, ϱ ∈ circleSet R → ((ϱ, ϱ) ∈ Iset P R)) ∧
        (∀ q, q ∈ diskSet R →
          (IqSet P R q).Nonempty ∧ IqSet P R q ≠ circleSet R ∧
            subintervalOf R (IqSet P R q)))

end Audit.A3555s13
