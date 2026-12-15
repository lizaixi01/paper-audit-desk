import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s38

noncomputable def trq {F : Type} [Field F] (x : F) : F := x + x ^ 4 + x ^ 16

noncomputable def wt {F : Type} [Field F] (v : Fin 7 → F) : ℕ := {i : Fin 7 | v i ≠ 0}.ncard

noncomputable def codeSet {F : Type} [Field F] (α : F) : Set (Fin 7 → F) :=
  {v | ∃ β : F, ∀ i : Fin 7, v i = trq (β * α ^ (9 * (i : ℕ)))}

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 64 →
    ∀ α : F, IsPrimitiveRoot α 63 →
      (codeSet α).ncard = 64 ∧
      (∀ v ∈ codeSet α, wt v = 0 → v = 0) ∧
      (∀ v ∈ codeSet α, wt v ≠ 4 ∧ wt v ≠ 6 → v = 0) ∧
      ({v | v ∈ codeSet α ∧ wt v = 4}).ncard = 21 ∧
      ({v | v ∈ codeSet α ∧ wt v = 6}).ncard = 42

end Audit.A3443s38
