import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s12

def IsGenericMatrix {q r p : Nat} (M : Matrix (Fin q) (Fin r) (ZMod p)) : Prop :=
  ∀ (k : Nat) (I : Fin k ↪ Fin q) (J : Fin k ↪ Fin r),
    (Matrix.submatrix M (fun i => I i) (fun j => J j)).det ≠ 0

def leftKernel {q r p : Nat} (M : Matrix (Fin q) (Fin r) (ZMod p)) :
    Submodule (ZMod p) (Fin q → ZMod p) :=
  LinearMap.ker (Matrix.mulVecLin (Matrix.transpose M))

def claim_1 : Prop :=
  ∀ (q r p : Nat), 1 ≤ r → r < q → ∀ (hp : Nat.Prime p),
    2 ^ (8 * q) < p → p < 2 ^ (9 * q) →
    ∀ (M : Matrix (Fin q) (Fin r) (ZMod p)),
      IsGenericMatrix M →
      (letI : Fact p.Prime := ⟨hp⟩
       Module.finrank (ZMod p) (leftKernel M) = q - r ∧
       Nat.card (leftKernel M) = p ^ (q - r) ∧
       ∀ (a : Fin q → ZMod p), a ∈ leftKernel M → a ≠ 0 →
         r < ((Finset.univ : Finset (Fin q)).filter (fun i => a i ≠ 0)).card)

end Audit.A3551s12
