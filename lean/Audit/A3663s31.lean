import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3663s31

open scoped BigOperators

def printedClaim {K : Type*} [Field K]
    (G : Fin 2 → Fin 2 → Prop) (c : Fin 2 → Fin 2 → K) : Prop :=
  True

def claim_1 : Prop :=
  ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (n h k : ℕ) (hn : 0 < n) (hh : 0 < h) (hk : 0 < k)
    (G : Fin k → Fin h → Prop) (c : Fin h → Fin k → K),
    (∀ j, {i | G i j} = {i | c j i ≠ 0}) →
    (∀ (I : Finset (Fin h)) (J : Finset (Fin k)),
      (∃ f : I ≃ J, ∀ i : I, G (f i : Fin k) (i : Fin h)) →
      LinearIndependent K (fun i : I => fun a : J => c (i : Fin h) (a : Fin k))) →
    Fintype.card K ≥ n →
    True

end Audit.A3663s31
