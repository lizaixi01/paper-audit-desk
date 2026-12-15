import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s10

abbrev F3 (N : ℕ) : Type := Fin N → ZMod 3

noncomputable instance {N : ℕ} (H : Submodule (ZMod 3) (F3 N)) : Fintype ↥H :=
  Fintype.ofFinite ↥H

noncomputable def e3 (x : ZMod 3) : ℂ :=
  if x = 0 then 1
  else if x = 1 then
    (-(1 / 2 : ℂ) + (↑(Real.sqrt 3) / 2) * Complex.I)
  else
    (-(1 / 2 : ℂ) - (↑(Real.sqrt 3) / 2) * Complex.I)

def dotProduct {N : ℕ} (x y : F3 N) : ZMod 3 :=
  ∑ i, x i * y i

noncomputable def fourierTransform {N : ℕ} (A : Finset (F3 N)) (x : F3 N) : ℂ :=
  (((3 : ℂ) ^ N)⁻¹) * ∑ a ∈ A, e3 (dotProduct a x)

noncomputable def fiberSet {N : ℕ} (A : Finset (F3 N)) (H : Submodule (ZMod 3) (F3 N)) (v : F3 N) : Finset (F3 N) := by
  classical
  exact A.filter fun a => ∀ h ∈ H, dotProduct h (a - v) = 0

def transverseToAnnihilator {N : ℕ} (H V : Submodule (ZMod 3) (F3 N)) : Prop :=
  ∀ x : F3 N, ∃ v ∈ V, ∃ w : F3 N, (∀ h ∈ H, dotProduct h w = 0) ∧ v + w = x

def claim_1 : Prop :=
  ∀ N : ℕ,
    ∀ A : Finset (F3 N),
      ∀ H V : Submodule (ZMod 3) (F3 N),
        Module.finrank (ZMod 3) V = Module.finrank (ZMod 3) H →
        transverseToAnnihilator H V →
        (∑ h : H, ‖fourierTransform A h‖ ^ 2 =
          (Fintype.card H : ℝ) * (3 : ℝ) ^ (-2 * (N : ℤ)) *
            ∑ v : V, ((fiberSet A H v).card : ℝ) ^ 2) ∧
        (∑ h ∈ Finset.univ.filter (fun h : H => (h : F3 N) ≠ 0), ‖fourierTransform A h‖ ^ 2 =
          (Fintype.card H : ℝ) * (3 : ℝ) ^ (-2 * (N : ℤ)) *
            ∑ v : V,
              (((fiberSet A H v).card : ℝ) -
                ((A.card : ℝ) / (Fintype.card H : ℝ))) ^ 2)

end Audit.A3490s10
