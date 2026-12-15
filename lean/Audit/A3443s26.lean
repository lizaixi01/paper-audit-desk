import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s26

noncomputable def tr81 {K : Type} [Field K] [Algebra (ZMod 3) K]
    [Module.Finite (ZMod 3) K] [Module.Free (ZMod 3) K] (x : K) : ZMod 3 :=
  Algebra.trace (ZMod 3) K x

noncomputable def cw {K : Type} [Field K] [Algebra (ZMod 3) K]
    [Module.Finite (ZMod 3) K] [Module.Free (ZMod 3) K]
    (θ : K) (β : K) : Fin 40 → ZMod 3 :=
  fun i => tr81 (β * θ ^ i.val)

noncomputable def hwt {K : Type} [Field K] [Algebra (ZMod 3) K]
    [Module.Finite (ZMod 3) K] [Module.Free (ZMod 3) K]
    (θ : K) (β : K) : ℕ :=
  (Finset.univ.filter fun i => cw θ β i ≠ 0).card

noncomputable def wEnum {K : Type} [Field K] [Algebra (ZMod 3) K]
    [Module.Finite (ZMod 3) K] [Module.Free (ZMod 3) K] [Fintype K]
    (θ : K) : Polynomial ℤ :=
  ∑ β : K, (Polynomial.X : Polynomial ℤ) ^ hwt θ β

def claim_1 : Prop :=
  Nat.Prime 3 ∧
  3 = 3 ^ 1 ∧
  81 = 3 ^ 4 ∧
  2 = 3 - 1 ∧
  2 ∣ (81 - 1) ∧
  Nat.gcd ((81 - 1) / (3 - 1)) 2 = 2 ∧
  ∀ (K : Type) [Field K] [Algebra (ZMod 3) K]
      [Module.Finite (ZMod 3) K] [Module.Free (ZMod 3) K] [Fintype K] [DecidableEq K],
    Module.finrank (ZMod 3) K = 4 →
    Fintype.card K = 81 →
    ∃ α : Kˣ, orderOf α = 80 ∧
      let θ : K := (α : K) ^ 2
      Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range (cw θ))) = 4 ∧
      (∀ c ∈ Set.range (cw θ), c ≠ 0 → 24 ≤ (Finset.univ.filter fun i => c i ≠ 0).card) ∧
      (∃ β : K, cw θ β ≠ 0 ∧ hwt θ β = 24) ∧
      wEnum θ = 1 + 40 * (Polynomial.X : Polynomial ℤ) ^ 24 +
        40 * (Polynomial.X : Polynomial ℤ) ^ 30

end Audit.A3443s26
