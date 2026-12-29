import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10803s1

open scoped Matrix.Norms.L2Operator

def claim_1 : Prop :=
  ∀ (p : ℕ) (sigma sigmaHat : Matrix (Fin p) (Fin p) ℝ)
    (lam lamHat : ℕ → ℝ) (r s : ℕ),
    1 ≤ r ∧ r ≤ s ∧ s ≤ p →
    sigma.IsSymm ∧ sigmaHat.IsSymm →
    (∀ i j : Fin p, i.val ≤ j.val → lam j.val ≤ lam i.val) →
    (∀ i j : Fin p, i.val ≤ j.val → lamHat j.val ≤ lamHat i.val) →
    (∃ U : Matrix (Fin p) (Fin p) ℝ,
      U.transpose * U = (1 : Matrix (Fin p) (Fin p) ℝ) ∧
      ∀ i : Fin p,
        Matrix.mulVec sigma (fun k => U k i) =
          lam i.val • (fun k => U k i)) →
    (∃ U : Matrix (Fin p) (Fin p) ℝ,
      U.transpose * U = (1 : Matrix (Fin p) (Fin p) ℝ) ∧
      ∀ i : Fin p,
        Matrix.mulVec sigmaHat (fun k => U k i) =
          lamHat i.val • (fun k => U k i)) →
    ∀ (V VHat : Matrix (Fin p) (Fin (s - r + 1)) ℝ),
      V.transpose * V = (1 : Matrix (Fin (s - r + 1)) (Fin (s - r + 1)) ℝ) →
      VHat.transpose * VHat = (1 : Matrix (Fin (s - r + 1)) (Fin (s - r + 1)) ℝ) →
      (∀ j : Fin (s - r + 1),
        Matrix.mulVec sigma (fun k => V k j) =
          lam (r + j.val - 1) • (fun k => V k j)) →
      (∀ j : Fin (s - r + 1),
        Matrix.mulVec sigmaHat (fun k => VHat k j) =
          lamHat (r + j.val - 1) • (fun k => VHat k j)) →
      let extLam : ℕ → EReal := fun i =>
        if i = 0 then ⊤ else if i = p + 1 then ⊥ else (lam (i - 1) : EReal)
      let gap : EReal :=
        min (extLam (r - 1) - extLam r) (extLam s - extLam (s + 1))
      let frob : ∀ {m n : ℕ}, Matrix (Fin m) (Fin n) ℝ → ℝ :=
        fun {m n} A => Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2)
      let sinTheta : ℝ :=
        frob (((1 : Matrix (Fin p) (Fin p) ℝ) - V * V.transpose) * VHat)
      let delta : ℝ :=
        min (Real.sqrt ((s - r + 1 : ℕ) : ℝ) * ‖sigma - sigmaHat‖)
          (frob (sigma - sigmaHat))
      gap > 0 →
        (sinTheta : EReal) ≤ (2 : EReal) * (delta : EReal) / gap ∧
        ∃ O : Matrix (Fin (s - r + 1)) (Fin (s - r + 1)) ℝ,
          O.transpose * O = (1 : Matrix (Fin (s - r + 1)) (Fin (s - r + 1)) ℝ) ∧
          O * O.transpose = (1 : Matrix (Fin (s - r + 1)) (Fin (s - r + 1)) ℝ) ∧
          (frob (V * O - VHat) : EReal) ≤
            ((2 * Real.sqrt 2 : ℝ) : EReal) * (delta : EReal) / gap

end Audit.A10803s1
