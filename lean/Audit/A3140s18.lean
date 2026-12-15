import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s18

noncomputable def paperTr (p m : ℕ) (K : Type 0) [Field K] [Fintype K] [Algebra (ZMod p) K]
    (x : K) : ZMod p := Algebra.trace (ZMod p) K x

noncomputable def paperOmega (p : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ))

noncomputable def paperWalsh (p m : ℕ) (K : Type 0) [Field K] [Fintype K]
    [Algebra (ZMod p) K] (f : K → ZMod p) (lam : K) : ℂ :=
  ∑ x : K, paperOmega p ^ ((f x - paperTr p m K (lam * x)).val : ℤ)

def paperIsBent (p m : ℕ) (K : Type 0) [Field K] [Fintype K] [Algebra (ZMod p) K]
    (f : K → ZMod p) : Prop :=
  ∀ lam : K, ‖paperWalsh p m K f lam‖ = (p : ℝ) ^ ((m : ℝ) / 2)

def paperIsQuadraticForm (p m : ℕ) (K : Type 0) [Field K] [Fintype K]
    [Algebra (ZMod p) K] (Q : K → ZMod p) : Prop :=
  ∃ (β : Module.Basis (Fin m) (ZMod p) K) (a : Fin m → Fin m → ZMod p),
    ∀ x : K, Q x = ∑ i : Fin m, ∑ j : Fin m,
      (if i ≤ j then a i j else 0) * β.repr x i * β.repr x j

def paperDQ (p m : ℕ) (K : Type 0) [Field K] [Fintype K] [Algebra (ZMod p) K]
    (Q : K → ZMod p) : Set K := {x : K | x ≠ 0 ∧ Q x = 0}

def paperProj (p m : ℕ) (K : Type 0) [Field K] [Fintype K] [Algebra (ZMod p) K]
    (x y : K) : Prop :=
  ∃ t : ZMod p, t ≠ 0 ∧ algebraMap (ZMod p) K t * x = y

def paperIsOverlineDQ (p m : ℕ) (K : Type 0) [Field K] [Fintype K]
    [Algebra (ZMod p) K] (Q : K → ZMod p) (Dbar : Set K) : Prop :=
  Dbar ⊆ paperDQ p m K Q ∧
  (∀ z ∈ paperDQ p m K Q, ∃ w ∈ Dbar, paperProj p m K z w) ∧
  (∀ z ∈ Dbar, ∀ w ∈ Dbar, z ≠ w → ¬ paperProj p m K z w)

noncomputable def paperCodeword (p m : ℕ) (K : Type 0) [Field K] [Fintype K]
    [Algebra (ZMod p) K] (D : Set K) (b : K) : (↑D : Type 0) → ZMod p :=
  fun d => paperTr p m K (b * (d : K))

noncomputable def paperCode (p m : ℕ) (K : Type 0) [Field K] [Fintype K]
    [Algebra (ZMod p) K] (D : Set K) : Set ((↑D : Type 0) → ZMod p) :=
  Set.range (paperCodeword p m K D)

noncomputable def paperWeight (p m : ℕ) (K : Type 0) [Field K] [Fintype K]
    [Algebra (ZMod p) K] (D : Set K) (c : (↑D : Type 0) → ZMod p) : ℕ :=
  Set.ncard {d : (↑D : Type 0) | c d ≠ 0}

noncomputable def paperThreeWeight (p m : ℕ) (K : Type 0) [Field K] [Fintype K]
    [Algebra (ZMod p) K] (D : Set K) : Prop :=
  Set.ncard {w : ℕ | w ≠ 0 ∧ ∃ c ∈ paperCode p m K D, paperWeight p m K D c = w} = 3

def claim_1 : Prop :=
  ∀ (p : ℕ) (_ : Fact (Nat.Prime p)), Odd p →
  ∀ (m : ℕ), 0 < m → Odd m →
  ∀ (K : Type 0) [Field K] [Fintype K] [Algebra (ZMod p) K],
    Fintype.card K = p ^ m →
  ∀ (Q : K → ZMod p), paperIsQuadraticForm p m K Q → paperIsBent p m K Q →
  ∀ (Dbar : Set K), paperIsOverlineDQ p m K Q Dbar →
    Set.ncard Dbar = (p ^ (m - 1) - 1) / (p - 1) ∧
    Module.finrank (ZMod p) (Submodule.span (ZMod p) (paperCode p m K Dbar)) = m ∧
    paperThreeWeight p m K Dbar ∧
    (∀ w : ℕ,
      Set.ncard {c : (↑Dbar : Type 0) → ZMod p |
        c ∈ paperCode p m K Dbar ∧ paperWeight p m K Dbar c = w} =
      (if w = 0 then 1
       else if (w : ℤ) = (p : ℤ) ^ (m - 2) - (p : ℤ) ^ ((m - 3) / 2) then
         ((p - 1) / 2) * (p ^ (m - 1) + p ^ ((m - 1) / 2))
       else if w = p ^ (m - 2) then p ^ (m - 1) - 1
       else if (w : ℤ) = (p : ℤ) ^ (m - 2) + (p : ℤ) ^ ((m - 3) / 2) then
         ((p - 1) / 2) * (p ^ (m - 1) - p ^ ((m - 1) / 2))
       else 0))

end Audit.A3140s18
