import Mathlib
import Audit.A10219
import Audit.A10219s33

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s33

open Audit.A10219 Audit.A10219s33

theorem solution : Audit.A10219.claim_33 ↔ Audit.A10219s33.claim_1 := by
  classical
  constructor
  · rintro h n Ω M ⟨x,y,hx,hy,rfl⟩ hm
    have hn : 0 < n := by
      rcases hm with ⟨i,_⟩ | ⟨j,_⟩
      · exact Nat.zero_lt_of_lt i.isLt
      · exact Nat.zero_lt_of_lt j.isLt
    have hs : missed Ω.toFinset := by
      simpa only [missed, missesRowOrColumn, Set.mem_toFinset] using hm
    obtain ⟨z,w,hz,hw,he,hne⟩ := h n Ω.toFinset x y hn hx hy hs
    refine ⟨outer z w, ⟨z,w,hz,hw,rfl⟩, hne, ?_⟩
    intro i j hij
    exact (he i j (Set.mem_toFinset.mpr hij)).symm
  · intro h n S x y _ hx hy hm
    have ht : missesRowOrColumn (↑S : Set (Fin n × Fin n)) := hm
    obtain ⟨N,⟨z,w,hz,hw,rfl⟩,hne,he⟩ := h n ↑S (outer x y) ⟨x,y,hx,hy,rfl⟩ ht
    exact ⟨z,w,hz,hw,fun i j hij => (he i j hij).symm,hne⟩

end Sub.S10219s33
