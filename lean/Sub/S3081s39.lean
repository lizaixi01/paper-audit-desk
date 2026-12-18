import Audit.A3081
import Audit.A3081s39

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3081s39

open Finset

theorem uniform_iff (n r : ℕ) (F : Finset (Finset ℕ)) :
    Audit.A3081.uniformFam n r F ↔ Audit.A3081s39.uniform n r F := by
  unfold Audit.A3081.uniformFam Audit.A3081.layer Audit.A3081.initialN Audit.A3081s39.uniform
  exact ⟨fun h _ ha => Finset.mem_powersetCard.mp (h ha),
    fun h _ ha => Finset.mem_powersetCard.mpr (h _ ha)⟩

theorem center_iff (n r i j : ℕ) (X : Finset ℕ) (F : Finset (Finset ℕ)) :
    Audit.A3081.centerCase n r i j X F ↔ Audit.A3081s39.centerCase n r i j X F := by
  unfold Audit.A3081.centerCase Audit.A3081s39.centerCase
  constructor
  · rintro ⟨hr,hn,hj,hi,hij,hX,hjX,hiX,hF,hm,hc,hne⟩
    obtain ⟨hs,hcard⟩ := Finset.mem_powersetCard.mp hX
    exact ⟨hr,hn,hj,hi,hij,hs,hcard,hjX,hiX,(uniform_iff n r F).mp hF,
      fun _ ha _ hb => hm ha hb,hc,hne⟩
  · rintro ⟨hr,hn,hj,hi,hij,hs,hcard,hjX,hiX,hF,hm,hc,hne⟩
    exact ⟨hr,hn,hj,hi,hij,Finset.mem_powersetCard.mpr ⟨hs,hcard⟩,
      hjX,hiX,(uniform_iff n r F).mpr hF,fun {A} ha {B} hb => hm A ha B hb,hc,hne⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3081.claim_39 ↔ Audit.A3081s39.claim_1 := by
  unfold Audit.A3081.claim_39 Audit.A3081s39.claim_1
  constructor
  · intro h n r i j X F hc Z hZ hnz hi hj
    exact h n r i j X F ((center_iff n r i j X F).mpr hc) Z
      (Finset.mem_sdiff.mpr ⟨hZ,hnz⟩) hi hj
  · intro h n r i j X F hc Z hZ hi hj
    obtain ⟨hmem,hnmem⟩ := Finset.mem_sdiff.mp hZ
    exact h n r i j X F ((center_iff n r i j X F).mp hc) Z hmem hnmem hi hj

end Sub.S3081s39
