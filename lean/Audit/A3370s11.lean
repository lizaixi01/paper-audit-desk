import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3370s11

open scoped BigOperators ComplexConjugate

noncomputable def support {N : ℕ} (f : Fin N → ℂ) : Finset (Fin N) :=
  Finset.univ.filter fun t => f t ≠ 0

noncomputable def signVector {N : ℕ} (f : Fin N → ℂ) : Fin N → ℂ :=
  fun t => if f t = 0 then 0 else f t / ‖f t‖

noncomputable def dft {N : ℕ} (f : Fin N → ℂ) (k : Fin N) : ℂ :=
  ∑ t : Fin N, f t * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (N : ℂ))

noncomputable def feasible {N : ℕ} (Ω : Finset (Fin N)) (f g : Fin N → ℂ) : Prop :=
  ∀ k ∈ Ω, dft g k = dft f k

noncomputable def l1 {N : ℕ} (g : Fin N → ℂ) : ℝ :=
  ∑ t : Fin N, ‖g t‖

noncomputable def uniqueMinimizer {N : ℕ} (Ω : Finset (Fin N)) (f : Fin N → ℂ) : Prop :=
  feasible Ω f f ∧
    ∀ g : Fin N → ℂ, feasible Ω f g →
      l1 f ≤ l1 g ∧ (l1 g = l1 f → g = f)

noncomputable def fourierSupported {N : ℕ} (Ω : Finset (Fin N)) (P : Fin N → ℂ) : Prop :=
  ∀ k : Fin N, k ∉ Ω → dft P k = 0

noncomputable def restrictionInjective {N : ℕ}
    (Ω : Finset (Fin N)) (f : Fin N → ℂ) : Prop :=
  ∀ u v : {t : Fin N // t ∈ support f} → ℂ,
    (∀ k : {k : Fin N // k ∈ Ω},
      dft (fun t => if h : t ∈ support f then u ⟨t, h⟩ else 0) k =
      dft (fun t => if h : t ∈ support f then v ⟨t, h⟩ else 0) k) →
    u = v

noncomputable def claim_1 : Prop :=
  ∀ (N : ℕ) (Ω : Finset (Fin N)) (f : Fin N → ℂ),
    (∃ P : Fin N → ℂ,
      fourierSupported Ω P ∧
      (∀ t ∈ support f, P t = signVector f t) ∧
      (∀ t ∉ support f, ‖P t‖ < 1)) →
      (restrictionInjective Ω f → uniqueMinimizer Ω f) ∧
      (uniqueMinimizer Ω f →
        ∃ P : Fin N → ℂ,
          fourierSupported Ω P ∧
          (∀ t ∈ support f, P t = signVector f t) ∧
          (∀ t ∉ support f, ‖P t‖ < 1))

end Audit.A3370s11
