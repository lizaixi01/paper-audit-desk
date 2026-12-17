import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s2

open scoped BigOperators

def cubeSign {p n : ℕ} (f : Fin n → Bool) : Fin n → ZMod p :=
  fun i => if f i then 1 else -1

noncomputable def cubeInside {p n : ℕ} [Fact (Nat.Prime p)]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) : Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter (fun f => cubeSign f ∈ W)

noncomputable def randomSpanProbability {p n : ℕ} [Fact (Nat.Prime p)]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) : ℝ := by
  classical
  exact (((Finset.univ : Finset (Fin n → Fin n → Bool)).filter fun X =>
      Submodule.span (ZMod p) (Set.range (fun i : Fin n => cubeSign (X i))) = W).card : ℝ) /
    (2 : ℝ) ^ (n * n)

def claim_1 : Prop := by
  classical
  exact ∀ (n p : ℕ) [Fact (Nat.Prime p)], 0 < n → 2 < p →
    (n : ℝ) ^ ((n : ℝ) / 2) < p → ∀ a : ℝ, 0 < a → a < 1 →
    let V := Submodule (ZMod p) (Fin n → ZMod p)
    letI : Fintype V := Fintype.ofFinite V
    let indices := (Finset.Icc n (n * n)).filter
      (fun j => (2 : ℝ) ^ ((j : ℝ) / n - n) ≤ a ^ n)
    (∑ j ∈ indices, ∑ W : V,
      if Module.finrank (ZMod p) W = n - 1 ∧
          Submodule.span (ZMod p) (cubeSign '' (↑(cubeInside W) : Set (Fin n → Bool))) = W ∧
          (2 : ℝ) ^ ((j : ℝ) / n - 1 / n) < (cubeInside W).card ∧
          ((cubeInside W).card : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) / n)
      then randomSpanProbability W else 0) ≤ (n : ℝ) * a ^ n

end Audit.A3562s2
