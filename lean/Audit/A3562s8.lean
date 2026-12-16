import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s8

noncomputable def dotProd {n p : Nat} (a x : Fin n → ZMod p) : ZMod p :=
  ∑ j, a j * x j

noncomputable def cubeIntersectionCard {n p : Nat} (a : Fin n → ZMod p) : Nat :=
  Nat.card {x : Fin n → ZMod p //
    (∀ j, x j = 1 ∨ x j = -1) ∧ dotProd a x = 0}

noncomputable def probX {n p : Nat} (a : Fin n → ZMod p) : ℝ :=
  (cubeIntersectionCard a : ℝ) / Real.rpow 2 (n : ℝ)

noncomputable def coordProb (mu : ℝ) (t : Fin 3) : ℝ :=
  if t = 0 then 1 - mu else mu / 2

noncomputable def ternaryVec {n p : Nat} (t : Fin n → Fin 3) : Fin n → ZMod p :=
  fun j => if t j = 0 then 0 else if t j = 1 then -1 else 1

noncomputable def probY {n p : Nat} (mu : ℝ) (a : Fin n → ZMod p) : ℝ :=
  ∑ t : Fin n → Fin 3,
    (∏ j, coordProb mu (t j)) *
      (if dotProd a (ternaryVec t) = 0 then 1 else 0)

noncomputable def isNontrivial {n p : Nat} (a : Fin n → ZMod p) : Prop :=
  ∀ x : Fin n → ZMod p, dotProd a x = 0 →
    x ∈ Submodule.span (ZMod p)
      {y : Fin n → ZMod p |
        (∀ j, y j = 1 ∨ y j = -1) ∧ dotProd a y = 0}

noncomputable def isGr {n p : Nat} (a : Fin n → ZMod p) (d : ℝ) : Prop :=
  (∃ m : Int, d = (m : ℝ) / (n : ℝ)) ∧
  1 ≤ d ∧ d ≤ (n : ℝ) ∧
  Real.rpow 2 (d - 1 / (n : ℝ)) < (cubeIntersectionCard a : ℝ) ∧
  (cubeIntersectionCard a : ℝ) ≤ Real.rpow 2 d ∧
  isNontrivial a

noncomputable def isExceptional {n p : Nat} (eps0 eps1 : ℝ) (a : Fin n → ZMod p) : Prop :=
  probX a ≥ eps1 * probY (1 / 4 - eps0 / 100) a

noncomputable def spectrumFactor {n p : Nat}
    (a : Fin n → ZMod p) (xi : ZMod p) : ℝ :=
  ∏ j, Real.sqrt ((1 / 2) + (1 / 2) *
    Real.cos (2 * Real.pi * (((a j * xi).val : ℝ) / (p : ℝ))))

noncomputable def spectrum {n p : Nat} (eps2 : ℝ) (a : Fin n → ZMod p) : Set (ZMod p) :=
  {xi | eps2 ≤ spectrumFactor a xi}

noncomputable def kSumSet {p : Nat} : Nat → Set (ZMod p) → Set (ZMod p)
  | 0, _s => {0}
  | k + 1, s => Set.image2 (· + ·) s (kSumSet k s)

noncomputable def claim_1 : Prop :=
  ∀ eps0 eps1 : ℝ,
    0 < eps0 ∧ eps0 < 1 ∧ 0 < eps1 ∧ eps1 < eps0 →
    ∃ eps2 : ℝ, 0 < eps2 ∧ eps2 < eps1 ∧
      ∃ C : Nat, 0 < C ∧
        ∀ (n p : Nat), Nat.Prime p → 1 ≤ n →
          (p : ℝ) > Real.rpow (n : ℝ) ((n : ℝ) / 2) →
          ∀ (a : Fin n → ZMod p), (∃ j, a j ≠ 0) →
            ∀ d : ℝ, isGr a d → isExceptional eps0 eps1 a →
              ∀ k : Nat, k ≥ 4 →
                ((C : ℝ))⁻¹ * Real.rpow 2 (-((n : ℝ) - d)) * (p : ℝ) ≤
                  (Nat.card (spectrum eps2 a) : ℝ) ∧
                (Nat.card (spectrum eps2 a) : ℝ) ≤
                  (C : ℝ) * Real.rpow 2 (-((n : ℝ) - d)) * (p : ℝ) ∧
                (Nat.card (kSumSet k (spectrum eps2 a)) : ℝ) ≤
                  ((Nat.choose (C + k - 3) (k - 2) : Nat) : ℝ) * (C : ℝ) *
                    Real.rpow 2 (-((n : ℝ) - d)) * (p : ℝ)

end Audit.A3562s8
