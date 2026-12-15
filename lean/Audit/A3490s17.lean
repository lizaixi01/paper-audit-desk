import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s17

noncomputable def eFun : ZMod 3 → ℂ := fun t =>
  if t = 0 then 1
  else if t = 1 then (-1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I
  else (-1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I

def dotProd {N : ℕ} (a x : Fin N → ZMod 3) : ZMod 3 :=
  ∑ i, a i * x i

noncomputable def fourierHat {N : ℕ} (A : Finset (Fin N → ZMod 3)) (x : Fin N → ZMod 3) : ℂ :=
  (1 / (3 ^ N : ℂ)) * ∑ a ∈ A, eFun (dotProd a x)

noncomputable def rhoOf {N : ℕ} (A : Finset (Fin N → ZMod 3)) : ℝ :=
  (A.card : ℝ) / (3 ^ N : ℝ)

def isCapSet {N : ℕ} (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c → a + b + c ≠ 0

noncomputable def isLarge {N : ℕ} (ε : ℝ) (A : Finset (Fin N → ZMod 3)) : Prop :=
  (3 ^ N : ℝ) / (N : ℝ) ^ (1 + ε) < (A.card : ℝ)

noncomputable def noStrongIncrements {N : ℕ} (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ V : Submodule (ZMod 3) (Fin N → ZMod 3),
    let d := N - Module.finrank (ZMod 3) V
    (d : ℝ) ≤ (N : ℝ) / 2 →
    (((@Finset.filter _ (fun a => a ∈ V) (Classical.decPred (fun a => a ∈ V)) A).card : ℝ)) / ((Nat.card V : ℝ)) ≤
      rhoOf A + (20 * (d : ℝ) * rhoOf A) / (N : ℝ)

noncomputable def isSpectrum {N : ℕ} (A : Finset (Fin N → ZMod 3)) (Δ : Finset (Fin N → ZMod 3)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x, x ∈ Δ ↔ x ≠ 0 ∧ c * (rhoOf A) ^ 2 ≤ ‖fourierHat A x‖

def energy8 {N : ℕ} (Δ : Finset (Fin N → ZMod 3)) : ℕ :=
  (Finset.univ.filter (fun t : Fin 8 → (Fin N → ZMod 3) =>
    (∀ i, t i ∈ Δ) ∧
    t 0 + t 1 + t 2 + t 3 = t 4 + t 5 + t 6 + t 7)).card

noncomputable def isAdditivelySmoothing {N : ℕ} (ε : ℝ) (Δ : Finset (Fin N → ZMod 3)) : Prop :=
  ∃ σ : ℝ, 30 * ε < σ ∧ ∃ c : ℝ, 0 < c ∧
    c * (N : ℝ) ^ (15 + σ) ≤ (energy8 Δ : ℝ)

def claim_1 : Prop :=
  ∀ (N : ℕ) (ε : ℝ) (A Δ : Finset (Fin N → ZMod 3)),
    0 < N → 0 < ε →
    isCapSet A →
    isLarge ε A →
    noStrongIncrements A →
    isSpectrum A Δ →
    ¬ isAdditivelySmoothing ε Δ

end Audit.A3490s17
