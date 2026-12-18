import Audit.A2924
import Audit.A2924s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2924s10

open Finset

theorem count_eq {X : Type} [Fintype X] (P : X → Prop) :
    Audit.A2924s10.count P = Audit.A2924.stAsymNum P := by
  unfold Audit.A2924s10.count Audit.A2924.stAsymNum
  exact @Finset.card_filter X P (fun x => Classical.propDecidable (P x)) Finset.univ

theorem matching_iff {V E : Type} (I : V → E → Prop) (M : Finset E) :
    Audit.A2924.stAsymMatch I M ↔ Audit.A2924s10.matching I M := by
  unfold Audit.A2924.stAsymMatch Audit.A2924s10.matching
  constructor
  · intro h A ha B hb hne v hv hu
    exact hne (h A ha B hb v hv hu)
  · intro h A ha B hb v hv hu
    by_contra hne
    exact h A ha B hb hne v hv hu

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2924.claim_10 ↔ Audit.A2924s10.claim_1 := by
  unfold Audit.A2924.claim_10 Audit.A2924s10.claim_1 Audit.A2924.stAsymReg
  constructor
  · intro h r hr ε he
    obtain ⟨δ,hd,N,hN⟩ := h ε he r hr
    refine ⟨N,δ,hd,?_⟩
    intro V E _ _ d I hn hs hsize hdeg hpair
    have hu : ∀ A : E, Audit.A2924.stAsymNum (fun v : V => I v A) = r := by
      intro A
      rw [← count_eq (fun v : V => I v A)]
      exact hsize A
    have hv : ∀ v : V, Audit.A2924.stAsymNum (I v) = d := by
      intro v
      rw [← count_eq (I v)]
      exact hdeg v
    have hp : ∀ u v : V, u ≠ v →
        (Audit.A2924.stAsymNum (fun A : E => I u A ∧ I v A) : ℝ) ≤ δ * Fintype.card V := by
      intro u v hne
      rw [← count_eq (fun A : E => I u A ∧ I v A)]
      exact hpair u v hne
    obtain ⟨M,hM,hm⟩ := hN V E d I hn.1 hn.2 ⟨hs,hu,hv⟩ hp
    exact ⟨M,hm,(matching_iff I M).mp hM⟩
  · intro h ε he r hr
    obtain ⟨N,δ,hd,hN⟩ := h r hr ε he
    refine ⟨δ,hd,N,?_⟩
    intro V E _ _ d I hn hd' hreg hpair
    have hu : ∀ A : E, Audit.A2924s10.count (fun v : V => I v A) = r := by
      intro A
      rw [count_eq (fun v : V => I v A)]
      exact hreg.2.1 A
    have hv : ∀ v : V, Audit.A2924s10.count (I v) = d := by
      intro v
      rw [count_eq (I v)]
      exact hreg.2.2 v
    have hp : ∀ u v : V, u ≠ v →
        (Audit.A2924s10.count (fun A : E => I u A ∧ I v A) : ℝ) ≤ δ * Fintype.card V := by
      intro u v hne
      rw [count_eq (fun A : E => I u A ∧ I v A)]
      exact hpair u v hne
    obtain ⟨M,hm,hM⟩ := hN V E d I ⟨hn,hd'⟩ hreg.1 hu hv hp
    exact ⟨M,(matching_iff I M).mpr hM,hm⟩

end Sub.S2924s10
