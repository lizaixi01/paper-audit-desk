import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s11

open Polynomial

noncomputable def polyEnd {K L : Type} [Field K] [Field L] [Algebra K L]
    (φ : Polynomial K) (x : L) : L :=
  (φ.map (algebraMap K L)).eval x

def claim_1 : Prop :=
  ∀ (p m n : ℕ) (_hp : Nat.Prime p) (_hn : 0 < n) (K L : Type)
    [Field K] [Field L] [Fintype K] [Fintype L] [CharP K p] [Algebra K L],
    Fintype.card K = p ^ m →
    Fintype.card L = p ^ (m * n) →
    ∀ (φ ψ : Polynomial K) (g h : Polynomial L),
      (∀ (a : K) (x y : L),
        polyEnd φ (algebraMap K L a * x + y)
          = algebraMap K L a * polyEnd φ x + polyEnd φ y) →
      (∀ (a : K) (x y : L),
        polyEnd ψ (algebraMap K L a * x + y)
          = algebraMap K L a * polyEnd ψ x + polyEnd ψ y) →
      (∀ x : L, ∃ a : K, a ≠ 0 ∧ h.eval (polyEnd ψ x) = algebraMap K L a) →
      (Function.Bijective
        (fun x : L => h.eval (polyEnd ψ x) * polyEnd φ x + g.eval (polyEnd ψ x)) ↔
        (({x : L | polyEnd φ x = 0} ∩ {x : L | polyEnd ψ x = 0} = {0}) ∧
         Set.BijOn
           (fun x : L => h.eval x * polyEnd φ x + polyEnd ψ (g.eval x))
           (Set.range (fun x : L => polyEnd ψ x))
           (Set.range (fun x : L => polyEnd ψ x))))

end Audit.A3475s11
