import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s16

noncomputable def eChar (t : ZMod 3) : ℂ :=
  if t = 0 then 1
  else if t = 1 then -1 / 2 + (Real.sqrt 3 / 2) * Complex.I
  else -1 / 2 - (Real.sqrt 3 / 2) * Complex.I

def dot3 {N : ℕ} (a x : Fin N → ZMod 3) : ZMod 3 :=
  ∑ i : Fin N, a i * x i

noncomputable def hatA {N : ℕ} (A : Finset (Fin N → ZMod 3)) (x : Fin N → ZMod 3) : ℂ :=
  (1 / (3 : ℂ) ^ N) * ∑ a ∈ A, eChar (dot3 a x)

noncomputable def rhoOf {N : ℕ} (A : Finset (Fin N → ZMod 3)) : ℝ :=
  (A.card : ℝ) / (3 : ℝ) ^ N

def IsCapSet {N : ℕ} (A : Finset (Fin N → ZMod 3)) : Prop :=
  ¬ ∃ a b c : Fin N → ZMod 3,
    a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a + b + c = 0

noncomputable def IsLargeCapSet {N : ℕ} (ε : ℝ) (A : Finset (Fin N → ZMod 3)) : Prop :=
  IsCapSet A ∧
    (3 : ℝ) ^ N / (N : ℝ) ^ (1 + ε) < (A.card : ℝ)

noncomputable def Spectrum {N : ℕ} (c : ℝ) (A : Finset (Fin N → ZMod 3)) :
    Finset (Fin N → ZMod 3) :=
  Finset.univ.filter (fun x =>
    x ≠ 0 ∧ c * (rhoOf A) ^ 2 ≤ ‖hatA A x‖)

def E4 {N : ℕ} (S : Finset (Fin N → ZMod 3)) : ℕ :=
  (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter
    (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card

noncomputable def claim_1 : Prop :=
  ∃ cΔ : ℝ, 0 < cΔ ∧
    ∀ (N : ℕ) (ε : ℝ) (A : Finset (Fin N → ZMod 3)),
      0 < N → 0 < ε → IsLargeCapSet ε A →
      ∀ Δ' : Finset (Fin N → ZMod 3),
        Δ' ⊆ Spectrum cΔ A →
        (∀ x ∈ Δ', -x ∈ Δ') →
        ((Spectrum cΔ A).card : ℝ) / 2 ≤ (Δ'.card : ℝ) →
        ∃ cE : ℝ, 0 < cE ∧
          cE * (((Spectrum cΔ A).card : ℝ) ^ 4 / (N : ℝ) ^ (5 + 5 * ε)) ≤
            (E4 Δ' : ℝ)

end Audit.A3490s16
