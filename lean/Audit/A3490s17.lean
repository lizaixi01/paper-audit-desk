import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s17

noncomputable def eChar : ZMod 3 → ℂ := fun t =>
  if t = 0 then 1
  else if t = 1 then (-1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I
  else (-1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I

noncomputable def dot3 {N : ℕ} (a x : Fin N → ZMod 3) : ZMod 3 :=
  ∑ i : Fin N, a i * x i

noncomputable def rhoOf {N : ℕ} (A : Finset (Fin N → ZMod 3)) : ℝ :=
  (A.card : ℝ) / (3 : ℝ) ^ N

noncomputable def hatA {N : ℕ} (A : Finset (Fin N → ZMod 3)) (x : Fin N → ZMod 3) : ℂ :=
  ((3 : ℂ) ^ N)⁻¹ * ∑ a ∈ A, eChar (dot3 a x)

noncomputable def spectrumOf {N : ℕ} (A : Finset (Fin N → ZMod 3)) : Finset (Fin N → ZMod 3) :=
  @Finset.filter (Fin N → ZMod 3) (fun x => x ≠ 0 ∧ (rhoOf A) ^ 2 ≤ ‖hatA A x‖) (Classical.decPred _) Finset.univ

noncomputable def isCapSet {N : ℕ} (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b + c = 0 → a = b ∨ a = c ∨ b = c

noncomputable def hasNoStrongIncrements {N : ℕ} (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ V : Submodule (ZMod 3) (Fin N → ZMod 3),
    let d : ℕ := Module.finrank (ZMod 3) (Fin N → ZMod 3) - Module.finrank (ZMod 3) V
    (d : ℝ) ≤ (N : ℝ) / 2 →
    (Nat.card {v : Fin N → ZMod 3 // v ∈ A ∧ v ∈ V} : ℝ) /
      (Nat.card {v : Fin N → ZMod 3 // v ∈ V} : ℝ) ≤
      rhoOf A + 20 * (d : ℝ) * rhoOf A / (N : ℝ)

noncomputable def isLarge {N : ℕ} (A : Finset (Fin N → ZMod 3)) (ε : ℝ) : Prop :=
  (3 : ℝ) ^ N / (N : ℝ) ^ (1 + ε) < (A.card : ℝ)

noncomputable def additiveOctuples {N : ℕ} (Δ : Finset (Fin N → ZMod 3)) : ℕ :=
  Nat.card {t : Fin 8 → (Fin N → ZMod 3) //
    (∀ i : Fin 8, t i ∈ Δ) ∧
    t 0 + t 1 + t 2 + t 3 = t 4 + t 5 + t 6 + t 7}

noncomputable def isAdditivelySmoothing {N : ℕ} (Δ : Finset (Fin N → ZMod 3)) (ε : ℝ) : Prop :=
  ∃ σ : ℝ, 30 * ε < σ ∧ (N : ℝ) ^ (15 + σ) < (additiveOctuples Δ : ℝ)

noncomputable def claim_1 : Prop :=
  ∀ (N : ℕ) (ε : ℝ), 0 < ε →
  ∀ A : Finset (Fin N → ZMod 3),
    isCapSet A →
    isLarge A ε →
    hasNoStrongIncrements A →
    ¬ isAdditivelySmoothing (spectrumOf A) ε

end Audit.A3490s17
