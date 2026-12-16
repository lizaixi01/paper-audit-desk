import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2706s14

def claim_1 : Prop :=
  ∀ (q n k : ℕ), Nat.Prime q → 0 < n → k ≤ n →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = q ^ n →
      ∀ (α : F), IsPrimitiveRoot α (q ^ n - 1) →
        let m : ℕ := q ^ k - 1
        ∀ (x : Fin m → ZMod (q ^ n - 1)),
          let φ : F → F := fun β => β ^ q
          let X : Set F := insert (0 : F) (Set.range (fun i : Fin m => α ^ (x i).val))
          φ '' X = insert (0 : F) (Set.range (fun i : Fin m => α ^ ((q : ZMod (q ^ n - 1)) * x i).val))

end Audit.A2706s14
