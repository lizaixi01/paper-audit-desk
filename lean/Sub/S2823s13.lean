import Mathlib
import Audit.A2823
import Audit.A2823s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2823s13

set_option maxHeartbeats 100000 in
theorem gauss_eq (q : ℕ) (s t : ℤ) : Audit.A2823.qBinom q s t = Audit.A2823s13.gauss (q : ℚ) s t := by
  unfold Audit.A2823.qBinom Audit.A2823s13.gauss
  by_cases h : s < 0 ∨ t < 0 ∨ t > s
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h]
    by_cases hz : t = 0
    · rw [if_pos hz,if_pos hz]
    · rw [if_neg hz,if_neg hz]
      have hs : 0 ≤ s := by omega
      have ht : 0 ≤ t := by omega
      have hts : t ≤ s := by omega
      refine Finset.prod_bij (fun i _ => (i : ℤ)) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_Icc] at hi ⊢
        omega
      · intro i _ j _ he
        exact_mod_cast he
      · intro j hj
        rw [Finset.mem_Icc] at hj
        refine ⟨j.toNat,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
      · intro i hi
        rw [Finset.mem_Icc] at hi
        have he : ((s.toNat-i+1 : ℕ) : ℤ) = s-(i : ℤ)+1 := by omega
        rw [← he,zpow_natCast,zpow_natCast]

set_option maxHeartbeats 100000 in
theorem rank_eq {F : Type} [Field F] [DecidableEq F] {k m : ℕ} (C : Submodule F (Matrix (Fin k) (Fin m) F)) (i : ℕ) :
    Audit.A2823.rankDist C i = Audit.A2823s13.rankDist C i := by
  unfold Audit.A2823.rankDist Audit.A2823s13.rankDist
  apply Nat.card_congr
  exact {
    toFun := fun x => ⟨x.1.1,x.1.2,x.2⟩
    invFun := fun x => ⟨⟨x.1,x.2.1⟩,x.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

set_option maxHeartbeats 100000 in
theorem dual_eq {F : Type} [Field F] {k m : ℕ} (C : Submodule F (Matrix (Fin k) (Fin m) F)) : Audit.A2823.delsarteDual C = Audit.A2823s13.dualSub C := rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2823.claim_13 ↔ Audit.A2823s13.claim_1 := by
  unfold Audit.A2823.claim_13 Audit.A2823s13.claim_1
  constructor
  · intro h F _ _ _ hp k m hk hm C A B a ha hb had
    have hA : A = fun i => (Audit.A2823.rankDist C i : ℚ) := by
      funext i
      rw [ha,rank_eq]
    have hB : B = fun j => (Audit.A2823.rankDist (Audit.A2823.delsarteDual C) j : ℚ) := by
      funext j
      rw [hb,dual_eq,rank_eq]
    obtain ⟨h0,hrec,hend⟩ := h F k m hk hm C
    rw [hB]
    refine ⟨?_,?_,?_⟩
    · change (Audit.A2823.rankDist (Audit.A2823.delsarteDual C) 0 : ℚ) = 1
      exact_mod_cast h0
    · intro ν hn hν
      rw [had ν hν,hA]
      simpa only [gauss_eq] using hrec ν hn hν
    · intro ν hn
      change (Audit.A2823.rankDist (Audit.A2823.delsarteDual C) ν : ℚ) = 0
      exact_mod_cast hend ν hn
  · intro h F _ _ k m hk hm C
    classical
    let A : ℕ → ℚ := fun i => (Audit.A2823s13.rankDist C i : ℚ)
    let B : ℕ → ℚ := fun j => (Audit.A2823s13.rankDist (Audit.A2823s13.dualSub C) j : ℚ)
    let a : ℕ → ℚ := fun ν => ((Fintype.card F : ℚ) ^ (m * ν) / (Nat.card C : ℚ)) *
      ∑ i ∈ Finset.range (k - ν + 1), A i * Audit.A2823s13.gauss (Fintype.card F : ℚ) ((k : ℤ)-i) (ν : ℤ)
    obtain ⟨h0,hrec,hend⟩ := h F (FiniteField.isPrimePow_card F) k m hk hm C A B a
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    dsimp only [A,B,a] at h0 hrec hend
    rw [← rank_eq,← dual_eq] at h0
    refine ⟨by exact_mod_cast h0,?_,?_⟩
    · intro ν hn hν
      simpa only [← gauss_eq,← rank_eq,← dual_eq] using hrec ν hn hν
    · intro ν hn
      have hh := hend ν hn
      rw [← rank_eq,← dual_eq] at hh
      exact_mod_cast hh

end Sub.S2823s13
