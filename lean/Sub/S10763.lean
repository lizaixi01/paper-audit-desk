import Audit.A10731
import Audit.A10731s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10763

open Finset Audit.A10731 Audit.A10731s4
variable {K : ℕ}

private theorem cnt (M N d : Fin K → ℕ) (S : Finset (IABeam d × IABeam d)) :
    (S.biUnion (iaVars M N d)).card =
      (∑ b ∈ S.image Prod.fst, (N b.1 - d b.1)) +
      (∑ b ∈ S.image Prod.snd, (M b.1 - d b.1)) := by
  have hh :
      S.biUnion (iaVars M N d) =
        (iaCoords N d (S.image Prod.fst)).disjSum
          (iaCoords M d (S.image Prod.snd)) := by
    ext c
    rcases c with ⟨b,i⟩ | ⟨b,i⟩ <;>
      simp [iaVars,iaCoords,Finset.mem_image,eq_comm]
  rw [hh,Finset.card_disjSum]
  unfold iaCoords
  rw [Finset.card_sigma,Finset.card_sigma]
  simp [Finset.card_univ, Fintype.card_fin]

private theorem proper_iff (M N d : Fin K → ℕ) : iaProper M N d ↔ proper M N d := by
  constructor
  · intro h S hs
    rw [← cnt]
    exact h S (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ e, hs e he⟩)
  · intro h S hs
    rw [cnt]
    exact h S (fun e he => (Finset.mem_filter.mp (hs he)).2)

theorem solution : Audit.A10731.claim_4 ↔ Audit.A10731s4.claim_1 := by
  constructor
  · intro h K M N d hk hd he hp
    exact h K hk M N d hd he ((proper_iff M N d).mpr hp)
  · intro h K hk M N d hd he hp
    exact h K M N d hk hd he ((proper_iff M N d).mp hp)

end Sub.S10763
