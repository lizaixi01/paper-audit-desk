import Audit.A4369
import Audit.A4369s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4369s19

theorem compact_iff {L : Type} [CompleteLattice L] (c : L) :
    IsCompactElement c ↔ Audit.A4369s19.IsCompact c := by
  rw [isCompactElement_iff_exists_le_sSup_of_le_sSup]
  unfold Audit.A4369s19.IsCompact
  constructor
  · intro h S hc
    obtain ⟨T,hT,hle⟩ := h S hc
    rw [Finset.sup_id_eq_sSup] at hle
    exact ⟨T,hT,hle⟩
  · intro h S hc
    obtain ⟨T,hT,hle⟩ := h S hc
    rw [← Finset.sup_id_eq_sSup] at hle
    exact ⟨T,hT,hle⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4369.claim_19 ↔ Audit.A4369s19.claim_1 := by
  unfold Audit.A4369.claim_19 Audit.A4369s19.claim_1
  constructor
  · intro H L _ hA
    letI : IsAtomistic L := hA
    letI : IsCompactlyGenerated L := H L
    constructor
    · intro x
      obtain ⟨S,hS,hx⟩ := IsCompactlyGenerated.exists_sSup_eq x
      exact ⟨S,fun c hc => (compact_iff c).mp (hS c hc),hx⟩
    · intro x
      exact sSup_atoms_le_eq x
  · intro H L _ hA
    obtain ⟨hg,_⟩ := H L hA
    refine ⟨?_⟩
    intro x
    obtain ⟨S,hS,hx⟩ := hg x
    exact ⟨S,fun c hc => (compact_iff c).mpr (hS c hc),(isLUB_iff_sSup_eq).mpr hx⟩

end Sub.S4369s19
