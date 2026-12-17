import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4234s45

/-- Reduction modulo `p` from `SL_2(Z)` to `SL_2(Z/pZ)`. -/
def reduceMod (p : ℕ) :
    Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p))

/-- Every element of `G` is a product of at most `B` elements from `S ∪ S⁻¹`. -/
def CayleyDiamLe {G : Type*} [Group G] (S : Set G) (B : ℝ) : Prop :=
  ∀ g : G, ∃ l : List G,
    (∀ s ∈ l, s ∈ S ∨ s⁻¹ ∈ S) ∧
    (l.length : ℝ) ≤ B ∧
    l.prod = g

/-- Corollary 6.3 of arXiv:math/0509024v4:
Let A be a finite set of generators of a free subgroup of SL_2(Z).
Let p be any prime for which the reduction A_bar of A modulo p generates a free subgroup
of SL_2(Z/pZ). Then the diameter of the Cayley graph Γ(SL_2(Z/pZ), A_bar) is O_A(log p),
where the implied constant depends only on A. -/
def claim_1 : Prop :=
  ∀ (A : Finset (Matrix.SpecialLinearGroup (Fin 2) ℤ)),
    IsFreeGroup (Subgroup.closure (A : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ))) →
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ), Nat.Prime p →
        IsFreeGroup (Subgroup.closure (reduceMod p '' (A : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)))) →
        CayleyDiamLe (reduceMod p '' (A : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ))) (C * Real.log (p : ℝ))

end Audit.A4234s45
