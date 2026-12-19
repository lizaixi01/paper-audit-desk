import Mathlib
import Audit.A4765
import Audit.A4765s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7546

theorem solution : Audit.A4765.claim_1 ↔ Audit.A4765s1.claim_1 := by
  constructor
  · intro h L inst bounds T unit mono comm assoc
    obtain ⟨right,_,_,first,_,zero,last,le⟩ := h L T
      ⟨unit,fun x _ _ hu => mono x _ _ hu,comm,assoc⟩
    exact ⟨right, fun x y z hxy => first z hxy, fun x => ⟨zero x,last x⟩,le⟩
  · intro h L inst bounds T ht
    obtain ⟨unit,mono,comm,assoc⟩ := ht
    obtain ⟨right,first,zero,le⟩ := h L T unit (fun x y z h => mono x h) comm assoc
    exact ⟨right,comm,assoc,fun z x y h => first x y z h,mono,
      fun x => (zero x).1, fun x => (zero x).2,le⟩

end Sub.S7546
