import Mathlib
import Audit.A2823
import Audit.A2823s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2823s17

set_option maxHeartbeats 100000 in
private theorem rank_positive {F : Type} [Field F] {k m : ℕ}
    (M : Matrix (Fin k) (Fin m) F) : 0 < M.rank ↔ M ≠ 0 := by
  constructor
  · intro h he
    rw [he, Matrix.rank_zero] at h
    exact (Nat.lt_irrefl 0) h
  · intro h
    apply Nat.pos_of_ne_zero
    intro hz
    have mz : M.mulVecLin = 0 :=
      LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
    have ml : M.mulVecLin = (0 : Matrix (Fin k) (Fin m) F).mulVecLin :=
      mz.trans Matrix.mulVecLin_zero.symm
    exact h (Matrix.mulVec_injective
      (congrArg (fun f : (Fin m → F) →ₗ[F] (Fin k → F) => (f : (Fin m → F) → (Fin k → F))) ml))


private theorem rank_minimum {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) (hC : C ≠ ⊥) (d : ℕ) :
    Audit.A2823.minrk C = d ↔
      0 < d ∧ (∃ M ∈ C, Matrix.rank M = d) ∧
        ∀ M ∈ C, 0 < Matrix.rank M → d ≤ Matrix.rank M := by
  let S : Set ℕ := {r | ∃ M ∈ C, Matrix.rank M = r ∧ 0 < r}
  change sInf S = d ↔ _
  obtain ⟨M, hM, hM0⟩ := C.ne_bot_iff.mp hC
  have hInf : sInf S ∈ S := Nat.sInf_mem ⟨M.rank, M, hM, rfl, (rank_positive M).2 hM0⟩
  constructor
  · intro e
    obtain ⟨N, hN, hr, hp⟩ := hInf
    exact ⟨e ▸ hp, ⟨N,hN,hr.trans e⟩, fun P hP hpos =>
      e ▸ Nat.sInf_le (show P.rank ∈ S from ⟨P,hP,rfl,hpos⟩)⟩
  · rintro ⟨hp, ⟨N,hN,hr⟩, hMin⟩
    obtain ⟨P,hP,he,hPos⟩ := hInf
    exact le_antisymm (Nat.sInf_le (show d ∈ S from ⟨N,hN,hr,hp⟩))
      (he ▸ hMin P hP (he.symm ▸ hPos))

private theorem min_le_dimensions {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) (hC : C ≠ ⊥) (d : ℕ)
    (hd : Audit.A2823.minrk C = d) : d ≤ min k m := by
  obtain ⟨_, ⟨M,_,hr⟩, _⟩ := (rank_minimum C hC d).mp hd
  exact hr ▸ le_min (Matrix.rank_le_height M) (Matrix.rank_le_width M)

private theorem dimension_agrees {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) (hC : C ≠ ⊥) (d : ℕ)
    (hd : Audit.A2823.minrk C = d) :
    Audit.A2823.IsMRD C ↔ (Module.finrank F C : ℤ) =
      ((max k m : ℕ) : ℤ) * (((min k m : ℕ) : ℤ) - d + 1) := by
  unfold Audit.A2823.IsMRD
  rw [hd, or_iff_right hC]
  have hTerm :
      ((max k m * (min k m - d + 1) : ℕ) : ℤ) =
      ((max k m : ℕ) : ℤ) * (((min k m : ℕ) : ℤ) - d + 1) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (min_le_dimensions C hC d hd), Nat.cast_one]
  rw [← hTerm]
  exact Int.ofNat_inj.symm

private theorem rank_distribution {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) (i : ℕ) :
    Audit.A2823.rankDist C i =
      Nat.card {M : Matrix (Fin k) (Fin m) F // M ∈ C ∧ M.rank = i} := by
  unfold Audit.A2823.rankDist
  apply Nat.card_congr
  exact
    { toFun := fun ⟨⟨M,hM⟩,hi⟩ => ⟨M,hM,hi⟩
      invFun := fun ⟨M,hM,hi⟩ => ⟨⟨M,hM⟩,hi⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem minimum_agrees {F : Type} [Field F] [Fintype F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) (hC : C ≠ ⊥) (d : ℕ) :
    Audit.A2823.minrk C = d ↔ Audit.A2823s17.minRankEq C d := by
  rw [rank_minimum C hC d]
  unfold Audit.A2823s17.minRankEq
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h M hM hr
    exact h M hM (Nat.pos_of_ne_zero hr)
  · intro h M hM hr
    exact h M hM (Nat.ne_of_gt hr)

private theorem mrd_agrees {F : Type} [Field F] [Fintype F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) (hC : C ≠ ⊥) (d : ℕ)
    (hd : Audit.A2823.minrk C = d) :
    Audit.A2823.IsMRD C ↔ Audit.A2823s17.isMRD C d := by
  rw [dimension_agrees C hC d hd]
  unfold Audit.A2823s17.isMRD
  rw [Nat.cast_max, Nat.cast_min]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2823.claim_17 ↔ Audit.A2823s17.claim_1 := by
  unfold Audit.A2823.claim_17 Audit.A2823s17.claim_1
  constructor
  · intro first F _ _ k m hk hm C D d hC hD hMinC hMinD hMrdC hMrdD i
    have hc := (minimum_agrees C hC d).mpr hMinC
    have hd := (minimum_agrees D hD d).mpr hMinD
    have h := first F k m hk hm C D hC hD ((mrd_agrees C hC d hc).mpr hMrdC)
      ((mrd_agrees D hD d hd).mpr hMrdD) (hc.trans hd.symm) i
    rw [rank_distribution C i, rank_distribution D i] at h
    exact h
  · intro second F _ _ k m hk hm C D hC hD hMrdC hMrdD hMin i
    let d := Audit.A2823.minrk D
    have hd : Audit.A2823.minrk D = d := rfl
    have hc : Audit.A2823.minrk C = d := hMin
    rw [rank_distribution C i, rank_distribution D i]
    exact second F k m hk hm C D d hC hD ((minimum_agrees C hC d).mp hc)
      ((minimum_agrees D hD d).mp hd) ((mrd_agrees C hC d hc).mp hMrdC)
      ((mrd_agrees D hD d hd).mp hMrdD) i

end Sub.S2823s17
