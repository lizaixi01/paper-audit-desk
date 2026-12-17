import Mathlib
import Audit.A2823
import Audit.A2823s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2823s21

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

set_option maxHeartbeats 100000 in
private theorem minimum_spec {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) (hC : C ≠ ⊥) (d : ℕ) :
    Audit.A2823s21.IsMinrk C d ↔ Audit.A2823.minrk C = d := by
  let S : Set ℕ := {r | ∃ M ∈ C, M.rank = r ∧ 0 < r}
  change _ ↔ sInf S = d
  obtain ⟨M, hM, hM0⟩ := C.ne_bot_iff.mp hC
  have inhabited : S.Nonempty := ⟨M.rank, M, hM, rfl, (rank_positive M).2 hM0⟩
  have infMem : sInf S ∈ S := Nat.sInf_mem inhabited
  constructor
  · rintro ⟨⟨N, hN, rfl⟩, hpos, hlower⟩
    obtain ⟨P, hP, he, hp⟩ := infMem
    have hlow : N.rank ≤ P.rank := hlower P hP (he.symm ▸ hp)
    exact le_antisymm (Nat.sInf_le (show N.rank ∈ S from ⟨N, hN, rfl, hpos⟩)) (he ▸ hlow)
  · intro hd
    rw [← hd]
    obtain ⟨N, hN, he, hp⟩ := infMem
    refine ⟨⟨N, hN, he⟩, hp, ?_⟩
    intro P hP hPpos
    exact Nat.sInf_le (show P.rank ∈ S from ⟨P, hP, rfl, hPpos⟩)

set_option maxHeartbeats 100000 in
private theorem maximum_spec {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) (e : ℕ) :
    Audit.A2823s21.IsMaxrk C e ↔ Audit.A2823.maxrk C = e := by
  let S : Set ℕ := {r | ∃ M ∈ C, M.rank = r}
  change _ ↔ sSup S = e
  have inhabited : S.Nonempty := ⟨(0 : Matrix (Fin k) (Fin m) F).rank, 0, C.zero_mem, rfl⟩
  have bound : BddAbove S := by
    refine ⟨m, ?_⟩
    rintro _ ⟨M, _, rfl⟩
    exact Matrix.rank_le_width M
  constructor
  · rintro ⟨⟨M, hM, rfl⟩, htop⟩
    apply le_antisymm
    · apply csSup_le inhabited
      rintro _ ⟨N, hN, rfl⟩
      exact htop N hN
    · exact le_csSup bound (show M.rank ∈ S from ⟨M, hM, rfl⟩)
  · intro he
    rw [← he]
    refine ⟨Nat.sSup_mem inhabited bound, ?_⟩
    intro M hM
    exact le_csSup bound (show M.rank ∈ S from ⟨M, hM, rfl⟩)

set_option maxHeartbeats 100000 in
private theorem optimal_agrees {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    Audit.A2823.IsOptimalAnticode C ↔ Audit.A2823s21.IsOptimalAnticode k m C := by
  unfold Audit.A2823.IsOptimalAnticode Audit.A2823s21.IsOptimalAnticode
  constructor
  · intro h
    exact ⟨_, (maximum_spec C _).2 rfl, h⟩
  · rintro ⟨e, he, hd⟩
    rw [(maximum_spec C e).1 he]
    exact hd

set_option maxHeartbeats 100000 in
private theorem mrd_agrees {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) (hC : C ≠ ⊥) :
    Audit.A2823.IsMRD C ↔ Audit.A2823s21.IsMRD k m C := by
  unfold Audit.A2823.IsMRD Audit.A2823s21.IsMRD
  apply or_congr Iff.rfl
  constructor
  · intro h d hd
    rw [← (minimum_spec C hC d).1 hd]
    exact h
  · intro h
    exact h _ ((minimum_spec C hC _).2 rfl)

set_option maxHeartbeats 100000 in
private theorem disjoint_agrees {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) (d : ℕ) :
    (∀ D : Submodule F (Matrix (Fin k) (Fin m) F),
        D ≠ ⊥ → Audit.A2823.IsMRD D → Audit.A2823.minrk D = d → C ⊓ D = ⊥) ↔
    (∀ D : Submodule F (Matrix (Fin k) (Fin m) F),
        D ≠ ⊥ → Audit.A2823s21.IsMRD k m D → Audit.A2823s21.IsMinrk D d → C ⊓ D = ⊥) := by
  constructor
  · intro h D hn hm hd
    exact h D hn ((mrd_agrees D hn).2 hm) ((minimum_spec D hn d).1 hd)
  · intro h D hn hm hd
    exact h D hn ((mrd_agrees D hn).1 hm) ((minimum_spec D hn d).2 hd)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2823.claim_21 ↔ Audit.A2823s21.claim_1 := by
  unfold Audit.A2823.claim_21 Audit.A2823s21.claim_1
  constructor
  · intro first F _ _ k m hk hm d hbound C hC
    have h := first F k m hk hm d ((Nat.le_sub_iff_add_le (le_min hk hm)).1 hbound) C hC
    rw [optimal_agrees C, disjoint_agrees C (d+1)] at h
    exact h
  · intro second F _ _ k m hk hm d hbound C hC
    rw [optimal_agrees C, disjoint_agrees C (d+1)]
    exact second F k m hk hm d ((Nat.le_sub_iff_add_le (le_min hk hm)).2 hbound) C hC

end Sub.S2823s21
