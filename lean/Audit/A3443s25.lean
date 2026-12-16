import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s25

abbrev F81 := (Polynomial.X ^ (3 ^ 4) - Polynomial.X : Polynomial (ZMod 3)).SplittingField

def prim81 (α : F81) : Prop :=
  α ≠ 0 ∧ ∀ x : F81, x ≠ 0 → ∃ k : ℕ, α ^ k = x

noncomputable def cw81 (α β : F81) : Fin 40 → ZMod 3 :=
  fun i => Algebra.trace (ZMod 3) F81 (β * (α ^ 2) ^ (i : ℕ))

def wt81 (c : Fin 40 → ZMod 3) : ℕ :=
  (Finset.univ.filter (fun i => c i ≠ 0)).card

def claim_1 : Prop :=
  ∀ α : F81, prim81 α →
    (81 - 1) / 2 = 40 ∧
    Module.finrank (ZMod 3)
      (Submodule.span (ZMod 3) (Set.range (cw81 α))) = 4 ∧
    (∀ i : ℕ,
      Set.ncard {c | (∃ β : F81, cw81 α β = c) ∧ wt81 c = i} =
        (if i = 0 then 1 else if i = 24 then 40 else if i = 30 then 40 else 0)) ∧
    (∀ c : Fin 40 → ZMod 3, (∃ β : F81, cw81 α β = c) → c ≠ 0 → 2 ∣ wt81 c) ∧
    Nat.gcd 24 30 = 6

end Audit.A3443s25
