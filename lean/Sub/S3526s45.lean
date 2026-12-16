import Mathlib
import Audit.A3526
import Audit.A3526s45

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3526s45

theorem solution : Audit.A3526.claim_45 ↔ Audit.A3526s45.claim_1 := by
  constructor
  · intro h45 n k s hk
    obtain ⟨hn, hkpos, hspos, hbound⟩ := hk
    have hpoint := h45 n k s hkpos hspos hbound
    obtain ⟨hdirac, hfrac⟩ := hpoint
    refine ⟨?_, ?_⟩
    · show Audit.A3526s45.mD n k s 0 = Audit.A3526s45.m n k s
      unfold Audit.A3526s45.mD Audit.A3526s45.m
      rfl
    · show Audit.A3526s45.mDStar n k s 0 = Audit.A3526s45.mStar n k s
      unfold Audit.A3526s45.mDStar Audit.A3526s45.mStar
      rfl
  · intro h1 n k s hk hs hbound
    have hn : 0 < n := by
      have hpos : 0 < k * (s + 1) := Nat.mul_pos hk (by omega)
      exact lt_of_lt_of_le hpos hbound
    have hpoint := h1 n k s ⟨hn, hk, hs, hbound⟩
    obtain ⟨hmD, hmDStar⟩ := hpoint
    have hmin : ∀ F : Finset (Finset ℕ), Audit.A3526.minDeg n 0 F = F.card := by
      intro F
      have hne : (Audit.A3526.kSubsets n 0).Nonempty := by
        refine ⟨∅, ?_⟩
        simp [Audit.A3526.kSubsets]
      unfold Audit.A3526.minDeg
      rw [dif_pos hne]
      have hset : Audit.A3526.kSubsets n 0 = {∅} := by
        simp [Audit.A3526.kSubsets]
      simp only [hset, Finset.inf'_singleton]
      rw [Finset.filter_true_of_mem (fun A _ => Finset.empty_subset A)]
    have hdirac : Audit.A3526.diracMax n k 0 s = Audit.A3526.emcMax n k s := by
      unfold Audit.A3526.diracMax Audit.A3526.emcMax
      apply Finset.sup_congr rfl
      intro F _
      exact hmin F
    have hfrac : Audit.A3526.diracFracMax n k 0 s = Audit.A3526.emcFracMax n k s := by
      unfold Audit.A3526.diracFracMax Audit.A3526.emcFracMax
        Audit.A3526.diracFracMaxR Audit.A3526.emcFracMaxR
      apply Finset.sup_congr rfl
      intro F _
      exact hmin F
    exact ⟨hdirac, hfrac⟩

end Sub.S3526s45
