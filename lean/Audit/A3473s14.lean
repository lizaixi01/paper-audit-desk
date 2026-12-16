import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s14

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 3],
    [Algebra (ZMod 3) F] →
    Fintype.card F = 729 →
    ∀ π : F,
      IsPrimitiveRoot π (Fintype.card F - 1) →
      let c : F × F → (Fin 728 → ZMod 3) :=
        fun ab =>
          fun t =>
            Algebra.trace (ZMod 3) F
              (ab.1 * (-π) ^ (t : ℕ) + ab.2 * π ^ (5 * (t : ℕ)))
      let wt : F × F → ℕ :=
        fun ab => (Finset.univ.filter fun t => c ab t ≠ 0).card
      let C : Submodule (ZMod 3) (Fin 728 → ZMod 3) :=
        Submodule.span (ZMod 3) (Set.range c)
      (Finset.univ.filter fun ab => wt ab = 432).card = 32760
      ∧ (Finset.univ.filter fun ab => wt ab = 486).card = 472472
      ∧ (Finset.univ.filter fun ab => wt ab = 540).card = 26208
      ∧ (Finset.univ.filter fun ab => wt ab = 0).card = 1
      ∧ ∀ ab : F × F, wt ab ∈ ({0, 432, 486, 540} : Set ℕ)
      ∧ Module.rank (ZMod 3) C = 12
      ∧ ∀ v ∈ C, v ≠ 0 →
          (Finset.univ.filter fun t => v t ≠ 0).card ≥ 432

end Audit.A3473s14
