import Mathlib
import Audit.A3835
import Audit.A3835s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3835s1

open Finset SimpleGraph

private theorem clique_count {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) :
    Audit.A3835.kc G s = Nat.card {C : Finset V // G.IsNClique s C} := by
  unfold Audit.A3835.kc
  calc
    (G.cliqueFinset s).card = Nat.card {C : Finset V // C ∈ G.cliqueFinset s} :=
      (Nat.card_eq_fintype_card.trans (Fintype.card_coe (G.cliqueFinset s))).symm
    _ = _ := Nat.card_congr (Equiv.subtypeEquivRight fun _ => mem_cliqueFinset_iff)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3835.claim_1 ↔ Audit.A3835s1.claim_1 := by
  unfold Audit.A3835.claim_1 Audit.A3835s1.claim_1
  dsimp only
  constructor
  · intro first V _ _ G _ hne s hs hsr
    rw [← clique_count, ← clique_count]
    exact first V G G.cliqueNum rfl hne s hs hsr
  · intro second V _ _ G _ r hr hne s hs hsr
    subst r
    rw [clique_count, clique_count]
    exact second V G hne s hs hsr

end Sub.S3835s1
