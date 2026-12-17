import Mathlib
import Audit.A3649
import Audit.A3649s47

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3649s47

open Finset Matrix SimpleGraph

private theorem pages_agree (joined : Bool) (t : ℕ) :
    Audit.A3649s47.joinedPages joined t = Audit.A3649.pairPattern joined t := by
  ext u v
  cases u <;> cases v <;> exact Iff.rfl

private theorem pages_contained {V : Type} (G : SimpleGraph V) (joined : Bool) (t : ℕ) :
    (Audit.A3649s47.joinedPages joined t).IsContained G ↔ Audit.A3649.containsPattern G joined t := by
  rw [pages_agree]
  unfold Audit.A3649.containsPattern
  constructor
  · rintro ⟨f⟩
    exact ⟨f.toHom,f.injective,fun _ _ h => f.toHom.map_adj h⟩
  · rintro ⟨f,hi,h⟩
    exact ⟨⟨⟨f,fun {x y} => h x y⟩,hi⟩⟩


set_option maxHeartbeats 100000 in
theorem solution : Audit.A3649.claim_47 ↔ Audit.A3649s47.claim_1 := by
  unfold Audit.A3649.claim_47 Audit.A3649s47.claim_1
    Audit.A3649.rootC Audit.A3649.rightRoot Audit.A3649.lamC Audit.A3649.qa
    Audit.A3649.mu Audit.A3649s47.topEigenvalue Audit.A3649.coeffA Audit.A3649.coeffB
  dsimp only
  constructor
  · intro first V _ _ _ G _ k l hk hp hq hconn hμ hr
    rw [pages_contained] at hp hq
    have hv : Audit.A3649.avoids G k l := ⟨hp,hq⟩
    have result := first V G k l hk hv hconn hμ hr
    exact result.symm
  · intro second V _ _ _ G _ k l hk ⟨hp,hq⟩ hconn hμ hr
    have hbook := mt (pages_contained G true (k + 1)).mp hp
    have hcomplete := mt (pages_contained G false (l + 1)).mp hq
    have result := second V G k l hk hbook hcomplete hconn hμ hr
    exact result.symm

end Sub.S3649s47
