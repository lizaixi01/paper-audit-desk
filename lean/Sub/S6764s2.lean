import Mathlib
import Audit.A6764
import Audit.A6764s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6764s2

theorem solution : Audit.A6764.claim_2 ↔ Audit.A6764s2.claim_1 := by
  have hdim (m : ℕ) : Audit.A6764.grassmannDim m = (m+1).choose 2 - 1 := by
    unfold Audit.A6764.grassmannDim
    rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm m (m+1)]
  unfold Audit.A6764.claim_2 Audit.A6764s2.claim_1
  constructor
  · intro h m n hn hnm P hP
    obtain ⟨hP₁,hP₂,hP₃⟩ := hP
    have hm : 0 < m := lt_of_lt_of_le hn hnm
    obtain ⟨hsP,_,hfin,hnum,hr,_,_⟩ := h m n hm hn hnm P P hP₁ hP₂ hP₃ hP₁ hP₂ hP₃
    refine ⟨hsP,hfin.trans hnum,hr,?_⟩
    intro Q hQ
    obtain ⟨hQ₁,hQ₂,hQ₃⟩ := hQ
    obtain ⟨_,_,_,_,_,hi,hd⟩ := h m n hm hn hnm P Q hP₁ hP₂ hP₃ hQ₁ hQ₂ hQ₃
    exact ⟨hi, by simpa only [one_div, Audit.A6764.frobSq, Audit.A6764s2.frob] using hd⟩
  · intro h m n hm hn hnm P Q hp₁ hp₂ hp₃ hq₁ hq₂ hq₃
    have hP : Audit.A6764s2.projectionOfRank m n P := ⟨hp₁,hp₂,hp₃⟩
    have hQ : Audit.A6764s2.projectionOfRank m n Q := ⟨hq₁,hq₂,hq₃⟩
    obtain ⟨hsP,hfin,hr,hPQ⟩ := h m n hn hnm P hP
    have hsQ := (h m n hn hnm Q hQ).1
    obtain ⟨hi,hd⟩ := hPQ Q hQ
    exact ⟨hsP,hsQ,hfin.trans (hdim m).symm,hdim m,hr,hi,by simpa only [one_div, Audit.A6764.frobSq, Audit.A6764s2.frob] using hd⟩

end Sub.S6764s2
