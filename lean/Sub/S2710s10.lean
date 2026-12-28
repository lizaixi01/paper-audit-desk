import Mathlib
import Audit.A2710
import Audit.A2710s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2710s10

open Finset
theorem solution : Audit.A2710.claim_10 ↔ Audit.A2710s10.claim_1 := by
  constructor
  · intro nform m hm X Y hX hY x y hx hy z hz hz' δ
    obtain ⟨⟨i,j,_,_,hi,hj⟩,he,hd,hp⟩ := nform m hm X Y hX hY x y z hx hy hz hz'
    let f := fun k => X k / Y k
    exact ⟨⟨(ciInf_le (Finite.bddBelow_range f) i).trans hi,
      hj.trans (le_ciSup (Finite.bddAbove_range f) j)⟩,he,hd δ,hp⟩
  · intro h m hm X Y hX hY x y z hx hy hz hz'
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
    have ha := h m hm X Y hX hY x y hx hy z hz hz'
    obtain ⟨⟨hu,hv⟩,he,_,hp⟩ := ha 0
    let f := fun k => X k / Y k
    obtain ⟨i,_,hi⟩ := exists_min_image univ f univ_nonempty
    obtain ⟨j,_,hj⟩ := exists_max_image univ f univ_nonempty
    have lo (k) := hi k (mem_univ k)
    have up (k) := hj k (mem_univ k)
    exact ⟨⟨i,j,lo,up,(le_ciInf lo).trans hu,hv.trans (ciSup_le up)⟩,
      he,fun δ => (ha δ).2.2.1,hp⟩

end Sub.S2710s10
