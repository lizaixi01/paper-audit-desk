import Mathlib
import Audit.A2823
import Audit.A2823s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2823s3

set_option maxHeartbeats 100000 in
theorem rank_pos_iff {F : Type} [Field F] {k m : ℕ} (M : Matrix (Fin k) (Fin m) F) : 0 < M.rank ↔ M ≠ 0 := by
  constructor
  · intro h hz
    subst M
    rw [Matrix.rank_zero] at h
    omega
  · intro h
    by_contra! hh
    have hr : M.rank = 0 := by omega
    have hrange : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr
    have hzero : M.mulVecLin = 0 := LinearMap.range_eq_bot.mp hrange
    apply h
    ext i j
    have he := congrArg (fun f : (Fin m → F) →ₗ[F] (Fin k → F) => f (Pi.single j 1) i) hzero
    simpa only [Matrix.mulVecLin_apply,Matrix.mulVec_single_one,Matrix.col_apply,LinearMap.zero_apply,Pi.zero_apply,Matrix.zero_apply] using he

set_option maxHeartbeats 100000 in
theorem minrk_eq {F : Type} [Field F] {k m : ℕ} (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    Audit.A2823.minrk C = Audit.A2823s3.minrkMat F k m C := by
  unfold Audit.A2823.minrk Audit.A2823s3.minrkMat
  congr 1
  ext r
  constructor
  · rintro ⟨M,hM,hr,hpos⟩
    exact ⟨M,hM,(rank_pos_iff M).mp (hr.symm ▸ hpos),hr⟩
  · rintro ⟨M,hM,hn,hr⟩
    exact ⟨M,hM,hr,hr ▸ (rank_pos_iff M).mpr hn⟩

set_option maxHeartbeats 100000 in
theorem minrk_le {F : Type} [Field F] {k m : ℕ} (C : Submodule F (Matrix (Fin k) (Fin m) F)) (hC : C ≠ ⊥) : Audit.A2823.minrk C ≤ min k m := by
  obtain ⟨M,hM,hn⟩ := (Submodule.ne_bot_iff C).mp hC
  have ht : Audit.A2823.minrk C ≤ M.rank := Nat.sInf_le (show M.rank ∈ {r : ℕ | ∃ N ∈ C, Matrix.rank N = r ∧ 0 < r} from ⟨M,hM,rfl,(rank_pos_iff M).mpr hn⟩)
  exact ht.trans (le_min (by simpa only [Fintype.card_fin] using M.rank_le_card_height) (by simpa only [Fintype.card_fin] using M.rank_le_card_width))

set_option maxHeartbeats 100000 in
theorem cast_bound (k m d : ℕ) (hd : d ≤ min k m) :
    ((max k m * (min k m - d + 1) : ℕ) : ℤ) = (max k m : ℤ) * ((min k m : ℤ) - (d : ℤ) + 1) := by
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hd,Nat.cast_one]
  simp only [Nat.cast_max,Nat.cast_min]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2823.claim_3 ↔ Audit.A2823s3.claim_1 := by
  unfold Audit.A2823.claim_3 Audit.A2823s3.claim_1
  constructor
  · intro h q k m F _ _ hq hp hk hm
    obtain ⟨hl,he⟩ := h F k m hk hm
    refine ⟨?_,?_⟩
    · intro C hC
      rw [← minrk_eq, ← cast_bound k m _ (minrk_le C hC)]
      exact_mod_cast hl C hC
    · intro d hd hdm
      obtain ⟨C,hC,hr,heq⟩ := he d hd hdm
      refine ⟨C,hC,(minrk_eq C).symm.trans hr,?_⟩
      rw [← cast_bound k m d hdm]
      exact_mod_cast heq
  · intro h F _ _ k m hk hm
    obtain ⟨hl,he⟩ := h (Fintype.card F) k m F rfl (FiniteField.isPrimePow_card F) hk hm
    refine ⟨?_,?_⟩
    · intro C hC
      have hh := hl C hC
      rw [← minrk_eq,← cast_bound k m _ (minrk_le C hC)] at hh
      exact_mod_cast hh
    · intro d hd hdm
      obtain ⟨C,hC,hr,heq⟩ := he d hd hdm
      refine ⟨C,hC,(minrk_eq C).trans hr,?_⟩
      rw [← cast_bound k m d hdm] at heq
      exact_mod_cast heq

end Sub.S2823s3
