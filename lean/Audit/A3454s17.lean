import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s17

def HermitianSelfOrthogonal
    (K : Type) [Field K] (q : Nat) (α : Type) [Fintype α]
    (C : Submodule K (α → K)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∑ i, x i * (y i) ^ q = 0

def claim_1 : Prop :=
  ∀ p : Nat, Nat.Prime p →
    ∀ m : Nat, 0 < m →
      ∀ (K : Type) [Field K] [Fintype K],
        Nat.card K = (p ^ m) ^ 2 →
          ∀ n k d : Nat, k ≤ n →
            ∀ P : Matrix (Fin k) (Fin (n - k)) K,
              ∀ C : Submodule K ((Fin k ⊕ Fin (n - k)) → K),
                C = Submodule.span K (Set.range (fun i : Fin k =>
                  Matrix.fromCols (1 : Matrix (Fin k) (Fin k) K) P i)) →
                (HermitianSelfOrthogonal K (p ^ m) (Fin k ⊕ Fin (n - k)) C ↔
                  P * (P.map (fun x : K => x ^ (p ^ m))).transpose = -1)

end Audit.A3454s17
