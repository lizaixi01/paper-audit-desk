import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3024s4

def claim_1 : Prop :=
  ∀ (centre : Fin 4) (linking : Fin 6 → Fin 4),
    (∀ i : Fin 6, linking i = centre) ∨
    (∃ (i : Fin 6) (second : Fin 4), second ≠ centre ∧
      (∀ j : Fin 4, linking ⟨(i.val + j.val) % 6, Nat.mod_lt _ (by decide)⟩ = centre) ∧
      linking ⟨(i.val + 4) % 6, Nat.mod_lt _ (by decide)⟩ = second ∧
      linking ⟨(i.val + 5) % 6, Nat.mod_lt _ (by decide)⟩ = second) ∨
    (∃ (i : Fin 6) (second : Fin 4), second ≠ centre ∧
      (∀ j : Fin 3,
        linking ⟨(i.val + j.val) % 6, Nat.mod_lt _ (by decide)⟩ = centre ∧
        linking ⟨(i.val + j.val + 3) % 6, Nat.mod_lt _ (by decide)⟩ = centre) ∧
      (∀ j : Fin 3,
        linking ⟨(i.val + j.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ = second ∧
        linking ⟨(i.val + j.val + 4) % 6, Nat.mod_lt _ (by decide)⟩ = second))

end Audit.A3024s4
