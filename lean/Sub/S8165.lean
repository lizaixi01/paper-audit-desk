import Mathlib.Data.Nat.Basic
import Audit.A1777

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8165

open Audit.A1777

theorem prove_claim_1 : Audit.A1777.claim_1 := by
  intro k ab ac bc p q r _ h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  -- Each tree omits precisely one of the three pair types. Reserve the
  -- necessary omissions of BC and AC, then omit AB in all remaining trees.
  let x := k - (bc+q+r)
  let y := k - (ac+p+r)
  have hxy : x + y ≤ k := by unfold x y; omega
  have hcap : x + y ≤ ab + p + q := by unfold x y; omega
  refine ⟨x,y,k-(x+y),by omega,hcap,?_,?_,?_⟩
  · unfold y at *
    omega
  · unfold x at *
    omega
  · intro hcrit
    unfold x y at *
    omega

end Sub.S8165
