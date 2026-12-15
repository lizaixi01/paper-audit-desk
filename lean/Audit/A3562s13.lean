import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s13

noncomputable def torusDist (p : ℕ) (y : ZMod p) : ℝ :=
  min ((y.val : ℝ) / (p : ℝ)) (1 - (y.val : ℝ) / (p : ℝ))

noncomputable def lambdaNorm (p : ℕ) (Λ : Finset (ZMod p)) (x : ZMod p) : ℝ :=
  Real.sqrt (((Λ.card : ℝ) ^ 2)⁻¹ * ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, (torusDist p (x * (ξ - ξ'))) ^ 2)

noncomputable def specF (n : ℕ) (p : ℕ) (a : Fin n → ZMod p) (ξ : ZMod p) : ℝ :=
  ∏ j : Fin n, ((1 / 2 + 1 / 2 * Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ))) ^ (1 / 2 : ℝ))

def cubeCard (n : ℕ) (p : ℕ) [NeZero p] (a : Fin n → ZMod p) : ℕ :=
  (Finset.univ.filter (fun x : Fin n → ZMod p => (∀ i, x i = 1 ∨ x i = -1) ∧ ∑ i, x i * a i = 0)).card

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (p : ℕ) [Fact (Nat.Prime p)] [NeZero p] (dpm ep0 ep1 eps2 : ℝ) (a : Fin n → ZMod p),
    1 ≤ n →
    0 < ep0 → ep0 < 1 →
    0 < ep1 → ep1 < ep0 →
    0 < eps2 → eps2 < ep1 →
    1 ≤ dpm → dpm ≤ (n : ℝ) →
    (3 / 4 + 2 * ep0) ^ n < (2 : ℝ) ^ (dpm - (n : ℝ)) →
    (2 : ℝ) ^ (dpm - (n : ℝ)) < 100 / Real.sqrt (n : ℝ) →
    (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) →
    (∃ i, a i ≠ 0) →
    (2 : ℝ) ^ (dpm - 1 / (n : ℝ)) < (cubeCard n p a : ℝ) →
    (cubeCard n p a : ℝ) ≤ (2 : ℝ) ^ dpm →
    let Λ : Finset (ZMod p) := Finset.univ.filter (fun ξ : ZMod p => eps2 ≤ specF n p a ξ);
    let Aset : Finset (ZMod p) := Finset.univ.filter (fun x : ZMod p => lambdaNorm p Λ x ≤ 1 / 100);
    let Aplus : Finset (ZMod p) := Finset.image (fun q : ZMod p × ZMod p => q.1 + q.2) (Aset ×ˢ Aset);
    let A : ℕ := Aset.card;
    C⁻¹ * (2 : ℝ) ^ ((n : ℝ) - dpm) ≤ (A : ℝ) ∧
    (A : ℝ) ≤ (Aplus.card : ℝ) ∧
    (Aplus.card : ℝ) ≤ C * (2 : ℝ) ^ ((n : ℝ) - dpm)

end Audit.A3562s13
