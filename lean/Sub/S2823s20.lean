import Mathlib
import Audit.A2823
import Audit.A2823s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2823s20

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

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2823.claim_20 ↔ Audit.A2823s20.claim_1 := by
  unfold Audit.A2823.claim_20 Audit.A2823s20.claim_1
  constructor
  · intro first F _ _ _ k m hk hm C d hMin hMrd ℓ hℓ
    obtain ⟨hC, hMin⟩ := hMin
    have hd := (rank_minimum C hC d).mpr hMin
    have hBound := min_le_dimensions C hC d hd
    have hl := (Nat.le_sub_iff_add_le hBound).2 ((add_comm d ℓ) ▸ hℓ)
    have h := first F k m hk hm C hC ((dimension_agrees C hC d hd).mpr hMrd) ℓ (hd.symm ▸ hl)
    rw [hd, rank_distribution C (d + ℓ)] at h
    exact h
  · intro second F _ _ k m hk hm C hC hMrd ℓ hℓ
    obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' F
    let d := Audit.A2823.minrk C
    have hd : Audit.A2823.minrk C = d := rfl
    have hl := (Nat.le_sub_iff_add_le (min_le_dimensions C hC d hd)).1 hℓ
    rw [rank_distribution C (d + ℓ)]
    exact second F ⟨p,n,hp,n.prop,hcard.symm⟩ k m hk hm C d
      ⟨hC, (rank_minimum C hC d).mp hd⟩ ((dimension_agrees C hC d hd).mp hMrd) ℓ
      ((add_comm ℓ d) ▸ hl)

end Sub.S2823s20
