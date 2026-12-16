import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s15

open scoped Classical

noncomputable def e3 (x : ZMod 3) : ℂ :=
  if x = 0 then 1
  else if x = 1 then (-1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I
  else (-1 / 2 : ℂ) - (Real.sqrt 3 : ℂ) / 2 * Complex.I

def dot3 {N : ℕ} (a x : Fin N → ZMod 3) : ZMod 3 :=
  ∑ i, a i * x i

noncomputable def hatA {N : ℕ} (A : Finset (Fin N → ZMod 3)) (x : Fin N → ZMod 3) : ℂ :=
  ((3 : ℂ) ^ N)⁻¹ * ∑ a ∈ A, e3 (dot3 a x)

noncomputable def rhoOf {N : ℕ} (A : Finset (Fin N → ZMod 3)) : ℝ :=
  (A.card : ℝ) / (3 : ℝ) ^ N

noncomputable def spectrumOf {N : ℕ} (c : ℝ) (A : Finset (Fin N → ZMod 3)) :
    Finset (Fin N → ZMod 3) :=
  Finset.univ.filter (fun x => x ≠ 0 ∧ c * (rhoOf A) ^ 2 ≤ ‖hatA A x‖)

def isCapSet {N : ℕ} (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b + c = 0 →
    a = b ∨ b = c ∨ a = c

noncomputable def hasNoStrongIncrements {N : ℕ} (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ V : Submodule (ZMod 3) (Fin N → ZMod 3),
    ((N : ℝ) - (Module.finrank (ZMod 3) V : ℝ)) ≤ (N : ℝ) / 2 →
    ((A.filter (fun a => a ∈ V)).card : ℝ) / (Nat.card V : ℝ) ≤
      rhoOf A + 20 * ((N : ℝ) - (Module.finrank (ZMod 3) V : ℝ)) * rhoOf A / (N : ℝ)

def claim_1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧
    ∀ (N : ℕ) (ε : ℝ) (A : Finset (Fin N → ZMod 3)),
      0 < N → 0 < ε →
      (3 : ℝ) ^ N / (N : ℝ) ^ (1 + ε) < (A.card : ℝ) →
      (A.card : ℝ) = rhoOf A * (3 : ℝ) ^ N →
      isCapSet A → hasNoStrongIncrements A →
      ∀ W : Submodule (ZMod 3) (Fin N → ZMod 3),
        (Module.finrank (ZMod 3) W : ℝ) ≤ (N : ℝ) / 2 →
        (((spectrumOf c A).filter (fun x => x ∈ W)).card : ℝ) ≤
          C₁ * (Module.finrank (ZMod 3) W : ℝ) * (N : ℝ) ^ (1 + 2 * ε) ∧
        (∑ w ∈ Finset.univ.filter (fun w => w ∈ W ∧ w ≠ 0), ‖hatA A w‖ ^ 2) ≤
          C₂ * (rhoOf A) ^ 2 * (Module.finrank (ZMod 3) W : ℝ) / (N : ℝ)

end Audit.A3490s15
