import Mathlib.Order.BoundedOrder.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4985s16

-- Page 3. In I_a^b the subscript is the incomparable element.
def rangeIncomp {L : Type} [Lattice L] (x a : L) : Prop :=
  ¬ x ≤ a ∧ ¬ a ≤ x

def rangeMixed {L : Type} [Lattice L] (x a b : L) : Prop :=
  rangeIncomp x a ∧ (x ≤ b ∨ b ≤ x)

def rangeBoth {L : Type} [Lattice L] (x a b : L) : Prop :=
  rangeIncomp x a ∧ rangeIncomp x b

-- Section 4. The two extensions have independent neutral elements in their
-- respective closed subintervals. Coverage does not imply disjointness,
-- or that every choice of parameter gives a uninorm.
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L],
    (∀ (ρ e : L), ρ ≠ ⊥ → ρ ≠ ⊤ → e ≤ ρ → ∀ q : L,
      (((⊥ < q ∧ q < e) ∨ rangeMixed q e ρ) ∨ rangeMixed q ρ e) ∨
      (q = ⊥ ∨ rangeBoth q e ρ ∨ (e ≤ q ∧ q ≤ ρ) ∨ (ρ < q ∧ q ≤ ⊤))) ∧
    (∀ (σ e : L), σ ≠ ⊥ → σ ≠ ⊤ → σ ≤ e → ∀ p : L,
      (((e < p ∧ p < ⊤) ∨ rangeMixed p e σ) ∨ rangeMixed p σ e) ∨
      (p = ⊤ ∨ rangeBoth p e σ ∨ (σ ≤ p ∧ p ≤ e) ∨ (⊥ ≤ p ∧ p < σ)))

end Audit.A4985s16
