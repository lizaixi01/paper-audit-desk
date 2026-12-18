import Audit.A2660
import Audit.A2660s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2660s2

open Finset Filter Topology

theorem degree_eq {n : ℕ} (H : Finset (Finset (Fin n))) (d : ℕ) :
    Audit.A2660.minDeg d H = Audit.A2660s2.minimumDegree H d := by
  unfold Audit.A2660.minDeg Audit.A2660s2.minimumDegree
  congr 1
  ext j
  constructor
  · rintro ⟨S,hS,hj⟩
    exact ⟨S,(Finset.mem_powersetCard.mp hS).2,hj⟩
  · rintro ⟨S,hS,hj⟩
    exact ⟨S,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S,hS⟩,hj⟩

theorem number_eq {n : ℕ} (H : Finset (Finset (Fin n))) :
    Audit.A2660.nuStar H = Audit.A2660s2.fractionalNumber H := by
  unfold Audit.A2660.nuStar Audit.A2660s2.fractionalNumber
  congr 1
  ext j
  constructor
  · rintro ⟨w,hw,hj⟩
    exact ⟨w,hw,hj.symm⟩
  · rintro ⟨w,hw,hj⟩
    exact ⟨w,hw,hj.symm⟩

theorem threshold_eq (n k d : ℕ) :
    Audit.A2660.f_d k n d ((n : ℝ)/k) = Audit.A2660s2.threshold n k d := by
  unfold Audit.A2660.f_d Audit.A2660s2.threshold
  congr 1
  ext b
  constructor
  · intro h H hk hb
    change ∀ H : Finset (Finset (Fin n)), _ → _ → _ at h
    rw [← number_eq]
    exact h H hk ((degree_eq H d).symm ▸ hb)
  · intro h H hk hb
    change ∀ H : Finset (Finset (Fin n)), _ → _ → _ at h
    rw [number_eq]
    exact h H hk (degree_eq H d ▸ hb)

theorem ratio_eq (k d : ℕ) :
    (fun n : ℕ => (Audit.A2660.f_d k n d ((n : ℝ)/k) : ℝ) /
      ((1-(((k : ℝ)-1)/k)^(k-d)) * (Nat.choose (n-d) (k-d) : ℝ))) =
    (fun n : ℕ => (Audit.A2660s2.threshold n k d : ℝ) /
      ((1-(((k : ℝ)-1)/k)^(k-d)) * (Nat.choose (n-d) (k-d) : ℝ))) := by
  funext n
  rw [threshold_eq]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2660.claim_2 ↔ Audit.A2660s2.claim_1 := by
  unfold Audit.A2660.claim_2 Audit.A2660s2.claim_1
  constructor
  · intro h k d hkd
    rw [← ratio_eq]
    exact h k d hkd.1 hkd.2.1 hkd.2.2
  · intro h k d hk hd1 hd2
    rw [ratio_eq]
    exact h k d ⟨hk,hd1,hd2⟩

end Sub.S2660s2
