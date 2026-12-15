import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2945s1

open MeasureTheory

noncomputable def graphonSpace : Set (ℝ × ℝ → ℝ) :=
  {f | Measurable f ∧ ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
    f (x, y) = f (y, x) ∧ 0 ≤ f (x, y) ∧ f (x, y) ≤ 1}

noncomputable def cutDist (f g : ℝ × ℝ → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ S : Set ℝ, ∃ T : Set ℝ, MeasurableSet S ∧ MeasurableSet T ∧
    S ⊆ Set.Icc (0:ℝ) 1 ∧ T ⊆ Set.Icc (0:ℝ) 1 ∧
    v = |∫ z in S ×ˢ T, (f z - g z)|}

noncomputable def mpBijections : Set (ℝ → ℝ) :=
  {s | Measurable s ∧ Set.BijOn s (Set.Icc (0:ℝ) 1) (Set.Icc (0:ℝ) 1) ∧
    ∀ S : Set ℝ, MeasurableSet S → S ⊆ Set.Icc (0:ℝ) 1 →
      volume (s ⁻¹' S) = volume S}

noncomputable def orbitAct (s : ℝ → ℝ) (g : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun z => g (s z.1, s z.2)

noncomputable def orbitOf (g : ℝ × ℝ → ℝ) : Set (ℝ × ℝ → ℝ) :=
  {h | ∃ s ∈ mpBijections, h = orbitAct s g}

noncomputable def orbitClosure (g : ℝ × ℝ → ℝ) : Set (ℝ × ℝ → ℝ) :=
  {f ∈ graphonSpace | ∀ e > 0, ∃ h ∈ orbitOf g, cutDist f h < e}

noncomputable def graphonQuotient : Set (Set (ℝ × ℝ → ℝ)) :=
  {A | ∃ g ∈ graphonSpace, A = orbitClosure g}

noncomputable def deltaBox (A B : Set (ℝ × ℝ → ℝ)) : ℝ :=
  sInf {v : ℝ | ∃ f ∈ A, ∃ g ∈ B, v = cutDist f g}

noncomputable def entropyFun (p u : ℝ) : ℝ :=
  (1/2) * u * Real.log (u / p) + (1/2) * (1 - u) * Real.log ((1 - u) / (1 - p))

noncomputable def entropyGraphon (p : ℝ) (h : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in Set.Icc (0:ℝ) 1, ∫ y in Set.Icc (0:ℝ) 1, entropyFun p (h (x, y))

noncomputable def entropyClass (p : ℝ) (A : Set (ℝ × ℝ → ℝ)) : ℝ :=
  sInf (entropyGraphon p '' A)

def claim_1 : Prop :=
  ∀ p ∈ Set.Ioo (0:ℝ) 1,
    (∀ A ∈ graphonQuotient, ∀ f ∈ A, ∀ g ∈ A,
      entropyGraphon p f = entropyGraphon p g) ∧
    (∀ A ∈ graphonQuotient, ∀ e > 0, ∃ d > 0, ∀ B ∈ graphonQuotient,
      deltaBox B A < d → entropyClass p A - e < entropyClass p B)

end Audit.A2945s1
