import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2945s3

open Classical in
noncomputable def W : Set (ℝ × ℝ → ℝ) :=
  {f | Measurable f ∧ (∀ x y, f (x, y) = f (y, x)) ∧ (∀ p, 0 ≤ f p ∧ f p ≤ 1)}

noncomputable def IsMeasurePreservingBijection (σ : ℝ → ℝ) : Prop :=
  Function.Bijective σ ∧ Measurable σ ∧
    ∀ s : Set ℝ, MeasurableSet s →
      MeasureTheory.volume (σ ⁻¹' s) = MeasureTheory.volume s

noncomputable def graphonAction (σ : ℝ → ℝ) (g : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => g (σ p.1, σ p.2)

noncomputable def cutDist (f g : ℝ × ℝ → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ S T : Set ℝ, S ⊆ Set.Icc 0 1 ∧ T ⊆ Set.Icc 0 1 ∧
    MeasurableSet S ∧ MeasurableSet T ∧
    v = |∫ x in S, ∫ y in T, (f (x, y) - g (x, y))|}

noncomputable def deltaBox (f g : ℝ × ℝ → ℝ) : ℝ :=
  sInf {d : ℝ | ∃ σ : ℝ → ℝ, IsMeasurePreservingBijection σ ∧
    d = cutDist f (graphonAction σ g)}

noncomputable def Ip (p u : ℝ) : ℝ :=
  (1 / 2) * u * Real.log (u / p) + (1 / 2) * (1 - u) * Real.log ((1 - u) / (1 - p))

noncomputable def graphonI (p : ℝ) (h : ℝ × ℝ → ℝ) : ℝ :=
  (1 / 2) * ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
    (h (x, y) * Real.log (h (x, y) / p)
      + (1 - h (x, y)) * Real.log ((1 - h (x, y)) / (1 - p)))

noncomputable def triDensity (f : ℝ × ℝ → ℝ) : ℝ :=
  (1 / 6) * ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1, ∫ z in Set.Icc (0 : ℝ) 1,
    f (x, y) * f (y, z) * f (z, x)

noncomputable def phiFun (p t : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ f ∈ W, t ≤ triDensity f ∧ r = graphonI p f}

noncomputable def phiExt (p t : ℝ) : EReal :=
  if t < 1 / 6 then ((phiFun p t : ℝ) : EReal) else ⊤

noncomputable def Fstar (p t : ℝ) : Set (ℝ × ℝ → ℝ) :=
  {f ∈ W | t ≤ triDensity f ∧ graphonI p f = phiFun p t}

noncomputable def WFstar (p t : ℝ) : Set (ℝ × ℝ → ℝ) :=
  {g ∈ W | ∃ f ∈ Fstar p t, deltaBox f g = 0}

noncomputable def deltaBoxToSet (f : ℝ × ℝ → ℝ) (A : Set (ℝ × ℝ → ℝ)) : ℝ :=
  sInf {d : ℝ | ∃ g ∈ A, d = deltaBox f g}

noncomputable def graphonOfGraph (n : ℕ) (s : Finset (Fin n × Fin n)) : ℝ × ℝ → ℝ :=
  fun p =>
    if 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 ≤ 1 then
      if ∃ e ∈ s,
        (e.1.val : ℝ) < n * p.1 ∧ n * p.1 ≤ (e.1.val : ℝ) + 1 ∧
        (e.2.val : ℝ) < n * p.2 ∧ n * p.2 ≤ (e.2.val : ℝ) + 1
      then 1 else 0
    else 0

noncomputable def edgeSet (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1.val < e.2.val)

noncomputable def graphProb (n : ℕ) (p : ℝ) (s : Finset (Fin n × Fin n)) : ℝ :=
  p ^ s.card * (1 - p) ^ ((edgeSet n).card - s.card)

open Classical in
noncomputable def graphonMeasure (n : ℕ) (p : ℝ) (S : Set (ℝ × ℝ → ℝ)) : ℝ :=
  ∑ s ∈ (edgeSet n).powerset,
    if graphonOfGraph n s ∈ S then graphProb n p s else 0

noncomputable def triangleCount (n : ℕ) (s : Finset (Fin n × Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n × Fin n)).filter (fun t =>
    t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val ∧
    ((t.1, t.2.1) ∈ s ∨ (t.2.1, t.1) ∈ s) ∧
    ((t.2.1, t.2.2) ∈ s ∨ (t.2.2, t.2.1) ∈ s) ∧
    ((t.1, t.2.2) ∈ s ∨ (t.2.2, t.1) ∈ s))).card

noncomputable def triangleEvent (n : ℕ) (t : ℝ) : Set (ℝ × ℝ → ℝ) :=
  {f | ∃ s ∈ (edgeSet n).powerset,
    f = graphonOfGraph n s ∧ t * (n : ℝ) ^ 3 ≤ (triangleCount n s : ℝ)}

noncomputable def condEvent (n : ℕ) (p t ε : ℝ) : Set (ℝ × ℝ → ℝ) :=
  {f | f ∈ triangleEvent n t ∧ ε ≤ deltaBoxToSet f (WFstar p t)}

def claim_1 : Prop :=
  (∀ p : ℝ, 0 < p → p < 1 →
    ∀ t : ℝ, 0 ≤ t →
      Filter.Tendsto
        (fun n : ℕ => (1 / (n : ℝ) ^ 2) *
          Real.log (graphonMeasure n p (triangleEvent n t)))
        Filter.atTop (nhds ((-phiExt p t).toReal))) ∧
  (∀ p : ℝ, 0 < p → p < 1 →
    ∀ t : ℝ, p ^ 3 / 6 < t → t < 1 / 6 →
      (WFstar p t).Nonempty ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧
          ∀ n : ℕ,
            graphonMeasure n p (condEvent n p t ε) /
              graphonMeasure n p (triangleEvent n t) ≤
            Real.exp (-C * (n : ℝ) ^ 2)))

end Audit.A2945s3
