import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3036s12

def paperVertexCount (N0 E0 n : ℕ) : ℕ :=
  N0 + (((3 : ℕ) ^ n - 1) / 2) * E0

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (hG : G.Connected) (n : ℕ),
    1 ≤ n →
      let N0 : ℕ := Fintype.card V
      let E0 : ℕ := Nat.card {e : Sym2 V // e ∈ G.edgeSet}
      (paperVertexCount N0 E0 n : ℤ) - 2 * (paperVertexCount N0 E0 (n - 1) : ℤ) =
        (((3 : ℤ) ^ (n - 1) + 1) / 2) * (E0 : ℤ) - (N0 : ℤ)

end Audit.A3036s12
