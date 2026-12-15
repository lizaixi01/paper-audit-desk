import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s16

noncomputable def e3 (t : ZMod 3) : ℂ :=
  if t = 0 then 1
  else if t = 1 then (-1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I
  else (-1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I

def dot3 {N : ℕ} (a x : Fin N → ZMod 3) : ZMod 3 :=
  ∑ i : Fin N, a i * x i

noncomputable def fourierA {N : ℕ} (A : Finset (Fin N → ZMod 3))
    (x : Fin N → ZMod 3) : ℂ :=
  ((3 : ℂ) ^ N)⁻¹ * ∑ a ∈ A, e3 (dot3 a x)

noncomputable def spectrumSet {N : ℕ} (c : ℝ)
    (A : Finset (Fin N → ZMod 3)) (ρ : ℝ) :
    Finset (Fin N → ZMod 3) :=
  Finset.univ.filter
    (fun x => x ≠ 0 ∧ c * ρ ^ 2 ≤ ‖fourierA A x‖)

def E4 {N : ℕ} (S : Finset (Fin N → ZMod 3)) : ℕ :=
  ((S ×ˢ S ×ˢ S ×ˢ S).filter
    (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2)).card

def Efun {N : ℕ} (S : Finset (Fin N → ZMod 3)) : ℕ :=
  E4 S

def isCapSet {N : ℕ} (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A,
    a ≠ b → a ≠ c → b ≠ c → a + b + c ≠ 0

def hasNoStrongIncrements {N : ℕ} (A : Finset (Fin N → ZMod 3))
    (ρ : ℝ) : Prop :=
  ∀ V : Submodule (ZMod 3) (Fin N → ZMod 3),
    ((N - Module.finrank (ZMod 3) V : ℕ) : ℝ) ≤ (N : ℝ) / 2 →
      (((Set.toFinite ((A : Set (Fin N → ZMod 3)) ∩
        (V : Set (Fin N → ZMod 3)))).toFinset.card : ℝ) /
        (3 : ℝ) ^ Module.finrank (ZMod 3) V) ≤
      ρ + 20 * ((N - Module.finrank (ZMod 3) V : ℕ) : ℝ) * ρ / N

noncomputable def claim_1 : Prop :=
  ∃ cSpec cLarge Cfinal : ℝ,
    0 < cSpec ∧ 0 < cLarge ∧ 0 < Cfinal ∧
    ∀ (N : ℕ) (ε : ℝ) (A : Finset (Fin N → ZMod 3)) (ρ : ℝ),
      0 < ε →
      ρ = (A.card : ℝ) / (3 : ℝ) ^ N →
      cLarge / (N : ℝ) ^ (1 + ε) ≤ ρ →
      isCapSet A →
      hasNoStrongIncrements A ρ →
      let Δ := spectrumSet cSpec A ρ;
      ∀ Δ' : Finset (Fin N → ZMod 3),
        Δ' ⊆ Δ →
        (∀ x ∈ Δ', -x ∈ Δ') →
        (1 / 2 : ℝ) * (Δ.card : ℝ) ≤ (Δ'.card : ℝ) →
        Cfinal * ((Δ.card : ℝ) ^ 4 / (N : ℝ) ^ (5 + 5 * ε)) ≤
          (Efun Δ' : ℝ)

end Audit.A3490s16
