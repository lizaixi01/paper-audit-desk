import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3038s4

open Set

abbrev GridPoint {d : ℕ} (X : Fin d → Type) := ∀ i, X i

noncomputable def cubeVertices {d : ℕ} {X : Fin d → Type} [∀ i, Fintype (X i)]
    (a b : GridPoint X) : Finset (GridPoint X) := by
  classical
  exact Finset.univ.filter fun z => ∀ i, z i = a i ∨ z i = b i

abbrev GridCube {d : ℕ} {X : Fin d → Type} [∀ i, Fintype (X i)]
    (S : Finset (Fin d)) (Z : Finset (GridPoint X)) :=
  { ab : GridPoint X × GridPoint X // (∀ i ∉ S, ab.1 i = ab.2 i) ∧ cubeVertices ab.1 ab.2 ⊆ Z }

noncomputable def cubeDerivative {d : ℕ} {X : Fin d → Type} [∀ i, Fintype (X i)]
    (S : Finset (Fin d)) (Z : Finset (GridPoint X)) (f : ↥Z → ZMod 2)
    (q : GridCube S Z) : ZMod 2 := by
  classical
  let vertices := cubeVertices q.val.1 q.val.2
  exact if vertices.card = 2 ^ S.card then
    ∑ v : ↥Z, if v.val ∈ vertices then f v else 0
    else 0

noncomputable def ones {d : ℕ} {X : Fin d → Type} [∀ i, Fintype (X i)]
    {Z : Finset (GridPoint X)} (f : ↥Z → ZMod 2) : ℕ :=
  ((Finset.univ : Finset ↥Z).filter (fun v => f v = 1)).card

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (d : ℕ) (X : Fin d → Type) [∀ i, Fintype (X i)],
    (∀ i, Nonempty (X i)) → ∀ (S : Finset (Fin d)), 2 ≤ S.card →
    ∀ (Z : Finset (GridPoint X)), Z.Nonempty →
      (∃ z : GridPoint X, ∀ x ∈ Z, ∀ i ∉ S, x i = z i) →
    ∀ (δ : ℝ) (n : ℕ), 0 < δ → 0 < n →
      (∀ i ∈ S, n ≤ Fintype.card (X i)) →
      let N := ∏ i ∈ S, Fintype.card (X i)
      δ * (N : ℝ) ≤ (Z.card : ℝ) →
      ∀ ε : ℝ, 0 < ε →
        let D := Set.range (cubeDerivative S Z)
        let B := {g | ∃ f : ↥Z → ZMod 2, g = cubeDerivative S Z f ∧
          (((1/2 : ℝ) + ε) * Z.card < (ones f : ℝ) ∨
            (ones f : ℝ) < ((1/2 : ℝ) - ε) * Z.card)}
        (B.ncard : ℝ) / (D.ncard : ℝ) ≤
          Real.exp ((N : ℝ) * (-δ * ε^2 + (2 : ℝ)^(S.card+2) * (n : ℝ) ^ (-(1 : ℝ) / 2^S.card)))

end Audit.A3038s4
