import Mathlib
import Audit.A3770
import Audit.A3770s42

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3770s42

open Finset Matrix SimpleGraph

private theorem pages_agree (joined : Bool) (t : ℕ) :
    Audit.A3770s42.joinedPages joined t = Audit.A3770.pairPattern joined t := by
  ext u v
  cases u <;> cases v <;> exact Iff.rfl

private theorem pages_contained {V : Type} (G : SimpleGraph V) (joined : Bool) (t : ℕ) :
    (Audit.A3770s42.joinedPages joined t).IsContained G ↔ Audit.A3770.containsPattern G joined t := by
  rw [pages_agree]
  unfold Audit.A3770.containsPattern
  constructor
  · rintro ⟨f⟩
    exact ⟨f.toHom,f.injective,fun _ _ h => f.toHom.map_adj h⟩
  · rintro ⟨f,hi,h⟩
    exact ⟨⟨⟨f,fun {x y} => h x y⟩,hi⟩⟩


set_option maxHeartbeats 100000 in
theorem solution : Audit.A3770.claim_42 ↔ Audit.A3770s42.claim_1 := by
  unfold Audit.A3770.claim_42 Audit.A3770s42.claim_1
    Audit.A3770.lamC Audit.A3770.qa
    Audit.A3770.mu Audit.A3770s42.topEigenvalue Audit.A3770.coeffA Audit.A3770.coeffB
  dsimp only
  constructor
  · intro first V _ _ _ G _ k l hk hp hq
    rw [pages_contained] at hp hq
    have hv : Audit.A3770.avoids G k l := ⟨hp,hq⟩
    have result := first V G k l hk hv
    exact result
  · intro second V _ _ _ G _ k l hk ⟨hp,hq⟩
    have hbook := mt (pages_contained G true (k + 1)).mp hp
    have hcomplete := mt (pages_contained G false (l + 1)).mp hq
    have result := second V G k l hk hbook hcomplete
    exact result

end Sub.S3770s42
