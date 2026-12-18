import Mathlib
import Audit.A2495
import Audit.A2495s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2495s7

set_option maxHeartbeats 100000 in
theorem countSolutions (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    ({x : K | (x + 1) ^ 1094 + x ^ 1094 + 1 = 0} : Set K).ncard =
      (Finset.univ.filter (fun x : K => (x + 1) ^ 1094 + x ^ 1094 + 1 = 0)).card := by
  have he : ({x : K | (x + 1) ^ 1094 + x ^ 1094 + 1 = 0} : Set K) =
      ↑(Finset.univ.filter (fun x : K => (x + 1) ^ 1094 + x ^ 1094 + 1 = 0)) := by
    ext x
    change ((x + 1) ^ 1094 + x ^ 1094 + 1 = 0) ↔
      x ∈ Finset.univ.filter (fun x : K => (x + 1) ^ 1094 + x ^ 1094 + 1 = 0)
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ x,h⟩, fun h => h.2⟩
  rw [he, Set.ncard_coe_finset]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2495.claim_7 ↔ Audit.A2495s7.claim_1 := by
  classical
  unfold Audit.A2495.claim_7 Audit.A2495s7.claim_1
  constructor
  · intro h
    refine ⟨Nat.prime_three, Nat.zero_lt_succ _, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro K instF instFinite hcard
    letI : DecidableEq K := Classical.decEq K
    change ({x : K | (x + 1) ^ 1094 + x ^ 1094 + 1 = 0} : Set K).ncard = 1094
    rw [countSolutions K]
    exact h K hcard
  · intro h K instF instFinite hcard
    letI : DecidableEq K := Classical.decEq K
    have hh := h.2.2.2.2.2.2.2 K instF instFinite hcard
    change ({x : K | (x + 1) ^ 1094 + x ^ 1094 + 1 = 0} : Set K).ncard = 1094 at hh
    rw [countSolutions K] at hh
    exact hh

end Sub.S2495s7
