import Audit.A3496
import Audit.A3496s50

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3496s50

open Finset

theorem domain_iff (n r : ℕ) (H : Multiset (Finset ℕ)) :
    (∀ A ∈ H, A ∈ Audit.A3496.kSubsets n r) ↔ Audit.A3496s50.admissible n r H := by
  unfold Audit.A3496.kSubsets Audit.A3496s50.admissible
  exact ⟨fun h A hA => Finset.mem_powersetCard.mp (h A hA),
    fun h A hA => Finset.mem_powersetCard.mpr (h A hA)⟩

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
theorem solution : Audit.A3496.claim_50 ↔ Audit.A3496s50.claim_1 := by
  unfold Audit.A3496.claim_50 Audit.A3496s50.claim_1
  constructor
  · intro h k δ hk hd
    obtain ⟨N,ε,he,hH⟩ := h k δ hk hd
    refine ⟨ε,he,N,?_⟩
    intro n r H hn hdom hmin hpair
    obtain ⟨t,M,ht,hM,hpart⟩ := hH n r H hn.1 hn.2.1 hn.2.2 ((domain_iff n r H).mpr hdom) hmin hpair
    exact ⟨t,M,hM,hpart,ht⟩
  · intro h k δ hk hd
    obtain ⟨ε,he,N,hH⟩ := h k δ hk hd
    refine ⟨N,ε,he,?_⟩
    intro n r H hN hn hr hdom hmin hpair
    obtain ⟨t,P,hP,hpart,ht⟩ := hH n r H ⟨hN,hn,hr⟩ ((domain_iff n r H).mp hdom) hmin hpair
    exact ⟨t,P,ht,hP,hpart⟩

end Sub.S3496s50
