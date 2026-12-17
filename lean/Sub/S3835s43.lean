import Mathlib
import Audit.A3835
import Audit.A3835s43

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3835s43

open Finset Matrix SimpleGraph

private theorem pages_agree (joined : Bool) (t : ℕ) :
    Audit.A3835s43.joinedPages joined t = Audit.A3835.pairPattern joined t := by
  ext u v
  cases u <;> cases v <;> exact Iff.rfl

private theorem pages_contained {V : Type} (G : SimpleGraph V) (joined : Bool) (t : ℕ) :
    (Audit.A3835s43.joinedPages joined t).IsContained G ↔ Audit.A3835.containsPattern G joined t := by
  rw [pages_agree]
  unfold Audit.A3835.containsPattern
  constructor
  · rintro ⟨f⟩
    exact ⟨f.toHom,f.injective,fun _ _ h => f.toHom.map_adj h⟩
  · rintro ⟨f,hi,h⟩
    exact ⟨⟨⟨f,fun {x y} => h x y⟩,hi⟩⟩


set_option maxHeartbeats 100000 in
theorem solution : Audit.A3835.claim_43 ↔ Audit.A3835s43.claim_1 := by
  unfold Audit.A3835.claim_43 Audit.A3835s43.claim_1
    Audit.A3835.rootC Audit.A3835.rightRoot
    Audit.A3835.mu Audit.A3835s43.topEigenvalue Audit.A3835.coeffA Audit.A3835.coeffB
  dsimp only
  constructor
  · intro first V _ _ _ G _ k l hk hp hq
    rw [pages_contained] at hp hq
    have hv : Audit.A3835.avoids G k l := ⟨hp,hq⟩
    have result := first V G k l hk hv
    exact result
  · intro second V _ _ _ G _ k l hk ⟨hp,hq⟩
    have hbook := mt (pages_contained G true (k + 1)).mp hp
    have hcomplete := mt (pages_contained G false (l + 1)).mp hq
    have result := second V G k l hk hbook hcomplete
    exact result

end Sub.S3835s43
