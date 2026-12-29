import Mathlib
import Audit.A3276
import Audit.A3276s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3276s4

open Audit.A3276 Audit.A3276s4 Finset
open scoped Classical

private theorem num {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    iota G = isolationNumber G := by
  let P : Set ℕ := {k | ∃ S : Finset V, S.card = k ∧ IsolSet G S}
  have h : P.Nonempty := exists_isol G
  have M : iota G = sInf P := by
    apply le_antisymm
    · have hh : ∃ S : Finset V, S.card = sInf P ∧ IsolSet G S := Nat.sInf_mem h
      exact Nat.find_min' (exists_isol G) hh
    · apply Nat.sInf_le
      exact Nat.find_spec (exists_isol G)
  rw [M,isolationNumber]
  congr 1
  ext n
  change (∃ S : Finset V, S.card = n ∧ IsolSet G S) ↔ ∃ S : Finset V, isIsolating G S ∧ S.card = n
  apply exists_congr
  intro S
  have r : rem G S = remainderSet G S := by
    unfold rem nbh remainderSet closedNeighborhood
    congr 1
    ext v
    simp
  rw [and_comm,IsolSet,IndepOn,r]
  exact and_congr (Iff.intro (fun h x hx y hy _ => h x hx y hy)
    (fun h x hx y hy e => h x hx y hy e.ne e)) Iff.rfl

private theorem noEdge {V : Type} (G : SimpleGraph V) :
    (∀ u v, ¬ G.Adj u v) ↔ G = (⊤ : SimpleGraph V)ᶜ := by
  simp only [compl_top]
  constructor
  · intro h
    ext a b
    simp [h]
  · intro e
    simp [e]

theorem solution : Audit.A3276.claim_4 ↔ Audit.A3276s4.claim_1 := by
  constructor
  · intro h V _ _ G
    rw [← num,← noEdge]
    exact h V G
  · intro h V _ _ G
    rw [num,noEdge]
    exact h V G

end Sub.S3276s4
