import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2945s4

noncomputable def entropyFn (p u : ℝ) : ℝ :=
  (1 / 2) * u * Real.log (u / p) +
    (1 / 2) * (1 - u) * Real.log ((1 - u) / (1 - p))

noncomputable def graphons : Set (ℝ × ℝ → ℝ) :=
  {f |
    Measurable f ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      f (x, y) = f (y, x)) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      f (x, y) ∈ Set.Icc (0 : ℝ) 1)}

noncomputable def rateFn (p : ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  ∫ z in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, entropyFn p (f z)

noncomputable def triDensity (f : ℝ × ℝ → ℝ) : ℝ :=
  (1 / 6) * ∫ x in Set.Icc (0 : ℝ) 1,
    ∫ y in Set.Icc (0 : ℝ) 1,
      ∫ z in Set.Icc (0 : ℝ) 1,
        f (x, y) * f (y, z) * f (z, x)

noncomputable def phi (p t : ℝ) : ℝ :=
  sInf {v | ∃ f ∈ graphons, t ≤ triDensity f ∧ rateFn p f = v}

noncomputable def minimizers (p t : ℝ) : Set (ℝ × ℝ → ℝ) :=
  {f | f ∈ graphons ∧ t ≤ triDensity f ∧ rateFn p f = phi p t}

def claim_1 : Prop :=
  ∀ p ∈ Set.Ioo (0 : ℝ) 1,
    ContinuousOn (phi p) (Set.Ico (0 : ℝ) (1 / 6)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (p ^ 3 / 6), phi p t = 0) ∧
    StrictMonoOn (phi p) (Set.Ioo (p ^ 3 / 6) (1 / 6)) ∧
    (∀ t s : ℝ, p ^ 3 / 6 < t → t < s → s < 1 / 6 →
      phi p t < Real.rpow (t / s) (1 / 3) * phi p s) ∧
    (∀ t ∈ Set.Ioo (p ^ 3 / 6) (1 / 6),
      phi p t =
        sInf {v | ∃ f ∈ graphons, triDensity f = t ∧ rateFn p f = v}) ∧
    (∀ t ∈ Set.Ioo (p ^ 3 / 6) (1 / 6),
      ∀ f : ℕ → (ℝ × ℝ → ℝ),
        (∀ n : ℕ, f n ∈ graphons) →
        (∀ n : ℕ, t ≤ triDensity (f n)) →
        Filter.Tendsto
          (fun n : ℕ => rateFn p (f n))
          Filter.atTop
          (nhds (phi p t)) →
        Filter.Tendsto
          (fun n : ℕ => triDensity (f n))
          Filter.atTop
          (nhds t)) ∧
    (∀ t ∈ Set.Ioo (p ^ 3 / 6) (1 / 6),
      ∀ f ∈ minimizers p t, triDensity f = t)

end Audit.A2945s4
