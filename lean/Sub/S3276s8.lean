import Audit.A3276
import Audit.A3276s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3276s8

open scoped Classical

theorem outside_iff {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (u : V) :
    u ∈ Audit.A3276.rem G S ↔ Audit.A3276s8.outsideClosed G S u := by
  unfold Audit.A3276.rem Audit.A3276s8.outsideClosed
  rw [Finset.mem_sdiff,Audit.A3276.mem_nbh]
  constructor
  · intro h
    exact ⟨fun hs => h.2 (Or.inl hs), fun v hv hadj => h.2 (Or.inr ⟨v,hv,hadj⟩)⟩
  · rintro ⟨hs,hn⟩
    refine ⟨Finset.mem_univ u,?_⟩
    rintro (h | ⟨v,hv,ha⟩)
    · exact hs h
    · exact hn v hv ha

theorem isolates_iff {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    Audit.A3276.IsolSet G S ↔ Audit.A3276s8.isolates G S := by
  unfold Audit.A3276.IsolSet Audit.A3276.IndepOn Audit.A3276s8.isolates
  constructor
  · intro h u v hu hv
    exact h u ((outside_iff G S u).mpr hu) v ((outside_iff G S v).mpr hv)
  · intro h u hu v hv
    exact h u v ((outside_iff G S u).mp hu) ((outside_iff G S v).mp hv)

theorem number_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Audit.A3276.iota G = Audit.A3276s8.isolationNumber G := by
  classical
  unfold Audit.A3276.iota Audit.A3276s8.isolationNumber
  let T : Set ℕ := {k | ∃ S : Finset V, S.card = k ∧ Audit.A3276s8.isolates G S}
  have hT : T.Nonempty := by
    obtain ⟨k,S,hk,hs⟩ := Audit.A3276.exists_isol G
    exact ⟨k,S,hk,(isolates_iff G S).mp hs⟩
  apply le_antisymm
  · obtain ⟨S,hS,hi⟩ := Nat.sInf_mem hT
    exact Nat.find_min' (Audit.A3276.exists_isol G) ⟨S,hS,(isolates_iff G S).mpr hi⟩
  · obtain ⟨S,hS,hi⟩ := Nat.find_spec (Audit.A3276.exists_isol G)
    exact Nat.sInf_le (s := T) ⟨S,hS,(isolates_iff G S).mp hi⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3276.claim_8 ↔ Audit.A3276s8.claim_1 := by
  unfold Audit.A3276.claim_8 Audit.A3276s8.claim_1
  constructor
  · intro h V _ _ G D hd hex hlt
    rw [← number_eq Gᶜ]
    exact h V G D hd hex hlt
  · intro h V _ _ G D hd hex hlt
    rw [number_eq Gᶜ]
    exact h V G D hd hex hlt

end Sub.S3276s8
