import Mathlib
import Audit.A2823
import Audit.A2823s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2823s15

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
    Audit.A2823.minrk C = Audit.A2823s15.minrk (↑C : Set (Matrix (Fin k) (Fin m) F)) := by
  unfold Audit.A2823.minrk Audit.A2823s15.minrk
  congr 1
  ext r
  constructor
  · rintro ⟨M,hM,hr,hpos⟩
    exact ⟨M,hM,(rank_pos_iff M).mp (hr.symm ▸ hpos),hr⟩
  · rintro ⟨M,hM,hn,hr⟩
    exact ⟨M,hM,hr,hr ▸ (rank_pos_iff M).mpr hn⟩

set_option maxHeartbeats 100000 in
theorem mrd_eq {F : Type} [Field F] {k m : ℕ} (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    Audit.A2823.IsMRD C ↔ Audit.A2823s15.IsMRD (↑C : Set (Matrix (Fin k) (Fin m) F)) := by
  unfold Audit.A2823.IsMRD Audit.A2823s15.IsMRD Audit.A2823s15.codeDim
  have hz : (↑C : Set (Matrix (Fin k) (Fin m) F)) = {0} ↔ C = ⊥ := by
    constructor
    · intro h
      ext x
      change x ∈ (↑C : Set (Matrix (Fin k) (Fin m) F)) ↔ x ∈ (⊥ : Submodule F _)
      rw [h,Set.mem_singleton_iff,Submodule.mem_bot]
    · intro h
      rw [h]
      rfl
  rw [Submodule.span_eq,← minrk_eq,hz]

set_option maxHeartbeats 100000 in
theorem dual_eq {F : Type} [Field F] {k m : ℕ} (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    (↑(Audit.A2823.delsarteDual C) : Set (Matrix (Fin k) (Fin m) F)) = Audit.A2823s15.delsarteDual (↑C : Set (Matrix (Fin k) (Fin m) F)) := rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2823.claim_15 ↔ Audit.A2823s15.claim_1 := by
  unfold Audit.A2823.claim_15 Audit.A2823s15.claim_1
  constructor
  · intro h F _ _ k m hk hm C hC hMRD
    let D : Submodule F (Matrix (Fin k) (Fin m) F) := {carrier := C, zero_mem' := hC.1, add_mem' := fun ha hb => hC.2.1 _ ha _ hb, smul_mem' := fun c _ hM => hC.2.2 c _ hM}
    have hD : Audit.A2823.IsMRD D := (mrd_eq D).mpr hMRD
    have hh := (mrd_eq (Audit.A2823.delsarteDual D)).mp (h F k m hk hm D hD)
    rw [dual_eq] at hh
    exact hh
  · intro h F _ _ k m hk hm C hMRD
    have hC : Audit.A2823s15.IsDelsarteCode (↑C : Set (Matrix (Fin k) (Fin m) F)) := ⟨C.zero_mem,fun _ ha _ hb => C.add_mem ha hb,fun c _ hx => C.smul_mem c hx⟩
    have hh := h F k m hk hm (↑C : Set (Matrix (Fin k) (Fin m) F)) hC ((mrd_eq C).mp hMRD)
    rw [← dual_eq] at hh
    exact (mrd_eq _).mpr hh

end Sub.S2823s15
