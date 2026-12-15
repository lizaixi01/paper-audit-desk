import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3370s21

noncomputable def paperPhi : ℝ := (1 + Real.sqrt 5) / 2

noncomputable def paperGammaSq (τ : ℝ) : ℝ := 2 * paperPhi ^ 2 / (1 - τ)

noncomputable def paperEpsM (M : ℝ) (N : ℕ) (τ : ℝ) : ℝ :=
  Real.sqrt (2 * M * Real.log (N : ℝ) / |τ * (N : ℝ)|)

noncomputable def paperOmega (N : ℕ) (I : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter (fun k => I k = true)

noncomputable def paperBernoulliMeasure (N : ℕ) (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    MeasureTheory.Measure (Fin N → Bool) :=
  MeasureTheory.Measure.pi
    (fun _ => (PMF.bernoulli ⟨τ, hτ0⟩ (by exact_mod_cast hτ1)).toMeasure)

noncomputable def paperProb (N : ℕ) (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (E : Set (Fin N → Bool)) : ℝ :=
  (paperBernoulliMeasure N τ hτ0 hτ1).real E

noncomputable def paperBM (M : ℝ) (N : ℕ) (τ : ℝ) : Set (Fin N → Bool) :=
  {I | ((paperOmega N I).card : ℝ) < (1 - paperEpsM M N τ) * |τ * (N : ℝ)|}

noncomputable def paperSgn (N : ℕ) (f : Fin N → ℂ) (t : Fin N) : ℂ :=
  if f t = 0 then 0 else f t / (‖f t‖ : ℂ)

noncomputable def paperHiot (N : ℕ) (T : Finset (Fin N)) (I : Fin N → Bool)
    (g : Fin N → ℂ) (t : Fin N) : ℂ :=
  -∑ ω ∈ paperOmega N I,
    ∑ t' ∈ T.filter (fun t' => t' ≠ t),
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ω.val : ℂ) *
        ((t.val : ℂ) - (t'.val : ℂ)) / (N : ℂ)) * g t'

noncomputable def paperHiotPow (N : ℕ) (T : Finset (Fin N)) (I : Fin N → Bool) :
    ℕ → (Fin N → ℂ) → (Fin N → ℂ)
  | 0, g => g
  | m + 1, g => paperHiot N T I (paperHiotPow N T I m g)

noncomputable def paperSn (N : ℕ) (T : Finset (Fin N)) (I : Fin N → Bool) (n : ℕ)
    (g : Fin N → ℂ) : Fin N → ℂ :=
  ∑ m ∈ Finset.Icc 1 n,
    (((paperOmega N I).card : ℂ) ^ m)⁻¹ • paperHiotPow N T I m g

noncomputable def paperP0 (N : ℕ) (T : Finset (Fin N)) (f : Fin N → ℂ) (I : Fin N → Bool)
    (n : ℕ) : Fin N → ℂ :=
  paperSn N T I n (paperSgn N f)

noncomputable def paperQ0 (N : ℕ) (T : Finset (Fin N)) (f : Fin N → ℂ) (I : Fin N → Bool)
    (n : ℕ) : Fin N → ℂ :=
  paperSn N T I (n - 1) (paperSgn N f)

noncomputable def paperEpsN (M : ℝ) (N : ℕ) (τ α : ℝ) (n : ℕ) : ℝ :=
  2 * (1 - paperEpsM M N τ) ^ (-(2 * (n : ℝ))) * (n : ℝ) ^ 2 *
    Real.exp (-(n : ℝ)) * α ^ (2 * n) * (0.42 : ℝ) ^ (-(2 * (n : ℝ)))

def claim_1 : Prop :=
  ∀ (N : ℕ) (τ α M : ℝ) (n : ℕ) (T : Finset (Fin N)) (f : Fin N → ℂ),
    ∀ (hN : 0 < (N : ℝ)) (hτ0 : 0 < τ) (hτ1 : τ < 1)
      (hα0 : 0 < α) (hα1 : α < 1) (hM : 0 < M) (hn : 1 ≤ n),
    (∀ t : Fin N, f t ≠ 0 ↔ t ∈ T) →
    (∃ αM : ℝ, αM ≤ α ∧
      (T.card : ℝ) ≤ αM ^ 2 / paperGammaSq τ * (|τ * (N : ℝ)| / (n : ℝ)) ∧
      αM ^ 2 / paperGammaSq τ * (|τ * (N : ℝ)| / (n : ℝ)) < (T.card : ℝ) + 1) →
    ∀ t : Fin N, ∃ At : Set (Fin N → Bool),
      paperProb N τ (le_of_lt hτ0) (le_of_lt hτ1) At >
        1 - paperEpsN M N τ α n ∧
      (∀ I ∈ At ∩ (paperBM M N τ)ᶜ,
        ‖paperP0 N T f I n t‖ < 0.91 ∧
        ‖paperQ0 N T f I n t‖ < 0.91) ∧
      paperProb N τ (le_of_lt hτ0) (le_of_lt hτ1)
        {I | ∃ s : Fin N, 0.91 < ‖paperP0 N T f I n s‖} ≤
        (N : ℝ) ^ (-M) + (N : ℝ) * paperEpsN M N τ α n ∧
      paperProb N τ (le_of_lt hτ0) (le_of_lt hτ1)
        {I | ∃ s : Fin N, 0.91 < ‖paperQ0 N T f I n s‖} ≤
        (N : ℝ) ^ (-M) + (N : ℝ) * paperEpsN M N τ α n

end Audit.A3370s21
