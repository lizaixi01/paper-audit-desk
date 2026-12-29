import Audit.A10862
import Audit.A10862s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10871

theorem solution : Audit.A10862.claim_1 ↔ Audit.A10862s1.claim_1 := by
  constructor
  · rintro ⟨C,hC,N₀,_,H⟩
    obtain ⟨B,hB⟩ := exists_nat_gt (max C 1)
    have h1 : 1 < (B:ℝ) := lt_of_le_of_lt (le_max_right C 1) hB
    have h2 : C ≤ (B:ℝ) := (le_max_left C 1).trans hB.le
    refine ⟨B,max 3 N₀,by exact_mod_cast h1,le_max_left _ _,?_⟩
    intro N hN A sub nontriv
    have e := H N A ((le_max_right _ _).trans hN) sub (by
      rintro ⟨a,d,hd,hx,hy,hz⟩
      have q := nontriv a hx (a+d) hy (a+2*d) hz (by omega)
      omega)
    exact e.trans (mul_le_mul_of_nonneg_right h2
      (nonneg_of_mul_nonneg_right ((Nat.cast_nonneg A.card).trans e) hC))
  · rintro ⟨C,N₀,hC,hN₀,H⟩
    refine ⟨C,by exact_mod_cast (show 0 < C by omega),N₀,by omega,?_⟩
    intro N A hN sub nontriv
    apply H N hN A sub
    intro x hx y hy z hz he
    by_contra hn
    apply nontriv
    rcases lt_or_gt_of_ne hn with h|h
    · refine ⟨x,y-x,by omega,hx,?_,?_⟩
      · rwa [show x+(y-x)=y by omega]
      · rwa [show x+2*(y-x)=z by omega]
    · refine ⟨z,y-z,by omega,hz,?_,?_⟩
      · rwa [show z+(y-z)=y by omega]
      · rwa [show z+2*(y-z)=x by omega]

end Sub.S10871
