import Audit.A2540
import Audit.A2540s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2540s11

open Finset Filter

theorem pairMem {m : ℕ} (p : Fin m × Fin m) :
    p ∈ Audit.A2540.gtPairs m ↔ p.1 ∈ (univ : Finset (Fin m)) ∧ p.2 ∈ Ioi p.1 := by
  unfold Audit.A2540.gtPairs
  rw [mem_filter, mem_Ioi]
  exact ⟨fun h => ⟨mem_univ _, h.2⟩, fun h => ⟨mem_univ _,h.2⟩⟩

theorem deltaBridge {m : ℕ} (h : Fin m → ℤ) :
    Audit.A2540.gtDelta h = Audit.A2540s11.delta m h := by
  unfold Audit.A2540.gtDelta Audit.A2540s11.delta
  exact Finset.prod_finset_product' (Audit.A2540.gtPairs m) univ Ioi pairMem (f := fun i j => (h i - h j).natAbs)

theorem sumBridge {m : ℕ} (τ : ℤ → ℝ) (h : Fin m → ℤ) :
    (∑ ij ∈ Audit.A2540.gtPairs m, τ (h ij.1 - h ij.2)) =
      ∑ i : Fin m, ∑ j ∈ Ioi i, τ (h i - h j) := by
  exact Finset.sum_finset_product' (Audit.A2540.gtPairs m) univ Ioi pairMem (f := fun i j => τ (h i - h j))

theorem momentBridge (τ : ℤ → ℝ) (q : ℝ) (N : ℕ) :
    Audit.A2540.gtIntegerAvg N (fun n => (τ n)^q) = Audit.A2540s11.moment τ q N := by
  unfold Audit.A2540.gtIntegerAvg Audit.A2540s11.moment
  rw [Finset.filter_ne']

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2540.claim_11 ↔ Audit.A2540s11.claim_1 := by
  unfold Audit.A2540.claim_11 Audit.A2540s11.claim_1
  constructor
  · intro H k m hk hm err herr
    obtain ⟨τ,hτ,hτ', hProd,hMoment⟩ := H k m hk hm err herr
    refine ⟨τ,hτ,hτ',?_,?_⟩
    · obtain ⟨B,hB⟩ := (Audit.A2540.gtEventuallyPrime _).mp hProd
      refine ⟨B,fun N hp hN h hh hbox => ?_⟩
      rw [← deltaBridge h, ← sumBridge τ h]
      exact hB ⟨N,hp⟩ hN h hh hbox
    · intro q hq
      obtain ⟨C,hC,hE⟩ := hMoment q hq
      obtain ⟨B,hB⟩ := Filter.eventually_atTop.mp hE
      refine ⟨C,hC,B,fun N hN => ?_⟩
      rw [← momentBridge τ q N]
      exact hB N hN
  · intro H k m hk hm err herr
    obtain ⟨τ,hτ,hτ', hProd,hMoment⟩ := H k m hk hm err herr
    refine ⟨τ,hτ,hτ',?_,?_⟩
    · obtain ⟨B,hB⟩ := hProd
      apply (Audit.A2540.gtEventuallyPrime _).mpr
      refine ⟨B,fun N hN h hh hbox => ?_⟩
      rw [deltaBridge h, sumBridge τ h]
      exact hB N.val N.property hN h hh hbox
    · intro q hq
      obtain ⟨C,hC,B,hB⟩ := hMoment q hq
      refine ⟨C,hC,Filter.eventually_atTop.mpr ⟨B,fun N hN => ?_⟩⟩
      rw [momentBridge τ q N]
      exact hB N hN

end Sub.S2540s11
