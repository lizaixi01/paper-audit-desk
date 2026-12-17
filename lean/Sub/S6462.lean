import Audit.A6049
import Audit.A6049s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6462

open scoped Classical

private lemma ap_iff_hasKTermAP {n k : ℕ} (hk : 2 ≤ k) (Z : Finset (Fin n))
    (dec : DecidablePred (fun R : Finset (Fin n) =>
      ∃ a d : ℕ, 0 < d ∧ ∀ t : Fin n, t ∈ R ↔ ∃ j < k, t.val + 1 = a + d * j)) :
    (@Finset.filter _ _ dec (Z.powersetCard k)) ≠ ∅ ↔ Audit.A6049s1.HasKTermAP k Z := by
  rw [Finset.nonempty_iff_ne_empty.symm]
  constructor
  · rintro ⟨R, hR⟩
    obtain ⟨hRpow, a', d, hd, hAP⟩ := Finset.mem_filter.mp hR
    obtain ⟨hRZ, hRcard⟩ := Finset.mem_powersetCard.mp hRpow
    have hidx_ex : ∀ t ∈ R, ∃ j : Fin k, t.val + 1 = a' + d * j.val := by
      intro t ht
      obtain ⟨j, hj, hEq⟩ := (hAP t).mp ht
      exact ⟨⟨j, hj⟩, hEq⟩
    let idx : {t // t ∈ R} → Fin k := fun ⟨t, ht⟩ => Classical.choose (hidx_ex t ht)
    have hidx : ∀ (t : {t // t ∈ R}), t.1.val + 1 = a' + d * (idx t).val :=
      fun ⟨t, ht⟩ => Classical.choose_spec (hidx_ex t ht)
    have hinj : Function.Injective idx := by
      intro t₁ t₂ hEq
      have h1 := hidx t₁
      have h2 := hidx t₂
      rw [hEq] at h1
      exact Subtype.ext (Fin.ext (by omega))
    have hbij : Function.Bijective idx := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨hinj, by rw [Fintype.card_coe, Fintype.card_fin, hRcard]⟩
    obtain ⟨t₀, ht₀⟩ := hbij.2 ⟨0, by omega⟩
    have ha' : 1 ≤ a' := by
      have h0 := hidx t₀
      rw [ht₀] at h0
      simp only [Fin.val_zero, mul_zero, add_zero] at h0
      omega
    refine ⟨a' - 1, d, hd, fun j hj => ?_⟩
    obtain ⟨t, ht⟩ := hbij.2 ⟨j, hj⟩
    have hEq := hidx t
    rw [ht] at hEq
    dsimp only at hEq
    refine ⟨t.1, ?_, hRZ t.2⟩
    have hmul : j * d = d * j := Nat.mul_comm j d
    rw [hmul]
    omega
  · rintro ⟨a, d, hd, hAP⟩
    let R : Finset (Fin n) := Z.filter (fun t : Fin n => ∃ j < k, t.val = a + j * d)
    have hRZ : R ⊆ Z := Finset.filter_subset _ _
    have hRcard : R.card = k := by
      have hbij : R.card = (Finset.univ : Finset (Fin k)).card := by
        refine Finset.card_bij (fun t ht => ⟨Classical.choose (Finset.mem_filter.mp ht).2,
          (Classical.choose_spec (Finset.mem_filter.mp ht).2).1⟩) ?_ ?_ ?_
        · intro _ _
          exact Finset.mem_univ _
        · intro t₁ ht₁ t₂ ht₂ hEq
          have h1 := (Classical.choose_spec (Finset.mem_filter.mp ht₁).2).2
          have h2 := (Classical.choose_spec (Finset.mem_filter.mp ht₂).2).2
          have hj : Classical.choose (Finset.mem_filter.mp ht₁).2 =
              Classical.choose (Finset.mem_filter.mp ht₂).2 := congrArg Fin.val hEq
          rw [hj] at h1
          exact Fin.ext (by omega)
        · intro ⟨j, hj⟩ _
          obtain ⟨x, hxVal, hxZ⟩ := hAP j hj
          have hxR : x ∈ R := Finset.mem_filter.mpr ⟨hxZ, j, hj, hxVal⟩
          refine ⟨x, hxR, Fin.ext ?_⟩
          have hSpec := (Classical.choose_spec (Finset.mem_filter.mp hxR).2).2
          have hmul : Classical.choose (Finset.mem_filter.mp hxR).2 * d = j * d := by omega
          exact Nat.eq_of_mul_eq_mul_right hd hmul
      simpa using hbij
    refine ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hRZ, hRcard⟩, a + 1, d, hd, fun t => ?_⟩⟩
    simp only [R, Finset.mem_filter]
    constructor
    · rintro ⟨_, j, hj, hVal⟩
      refine ⟨j, hj, ?_⟩
      have hmul : j * d = d * j := Nat.mul_comm j d
      omega
    · rintro ⟨j, hj, hVal⟩
      have hmul : j * d = d * j := Nat.mul_comm j d
      have htVal : t.val = a + j * d := by omega
      obtain ⟨x, hxVal, hxZ⟩ := hAP j hj
      have htx : t = x := Fin.ext (htVal.trans hxVal.symm)
      exact ⟨htx ▸ hxZ, j, hj, htVal⟩

private lemma apFreeCount_eq {n k m : ℕ} (hk : 2 ≤ k)
    (decAP : ∀ U : Finset (Fin n), DecidablePred (fun R : Finset (Fin n) =>
      ∃ a d : ℕ, 0 < d ∧ ∀ t : Fin n, t ∈ R ↔ ∃ j < k, t.val + 1 = a + d * j))
    (decFree : DecidablePred (fun U : Finset (Fin n) =>
      (@Finset.filter _ _ (decAP U) (U.powersetCard k)) = ∅)) :
    (@Finset.filter _ _ decFree ((Finset.univ : Finset (Fin n)).powersetCard m)).card =
      Audit.A6049s1.apFreeCount n k m := by
  unfold Audit.A6049s1.apFreeCount
  congr 1
  ext U
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hU, hEq⟩
    exact ⟨hU, fun hAP => ((ap_iff_hasKTermAP hk U (decAP U)).mpr hAP) hEq⟩
  · rintro ⟨hU, hNot⟩
    refine ⟨hU, ?_⟩
    by_contra hNe
    exact hNot ((ap_iff_hasKTermAP hk U (decAP U)).mp hNe)

private lemma apFreeCount_le_iff {n k m B : ℕ} (hk : 2 ≤ k)
    (decAP : ∀ U : Finset (Fin n), DecidablePred (fun R : Finset (Fin n) =>
      ∃ a d : ℕ, 0 < d ∧ ∀ t : Fin n, t ∈ R ↔ ∃ j < k, t.val + 1 = a + d * j))
    (decFree : DecidablePred (fun U : Finset (Fin n) =>
      (@Finset.filter _ _ (decAP U) (U.powersetCard k)) = ∅)) :
    (@Finset.filter _ _ decFree ((Finset.univ : Finset (Fin n)).powersetCard m)).card ≤ B ↔
      Audit.A6049s1.apFreeCount n k m ≤ B := by
  rw [apFreeCount_eq hk decAP decFree]

theorem solution : Audit.A6049.claim_1 ↔ Audit.A6049s1.claim_1 := by
  constructor
  · intro h β hβ k hk
    obtain ⟨C, hC, N, hN⟩ := h β hβ k hk
    refine ⟨C, hC, N, fun n hn m hm => ?_⟩
    exact (apFreeCount_le_iff hk _ _).mp (hN n hn m hm)
  · intro h β hβ k hk
    obtain ⟨C, hC, N, hN⟩ := h β hβ k hk
    refine ⟨C, hC, N, fun n hn m hm => ?_⟩
    exact (apFreeCount_le_iff hk _ _).mpr (hN n hn m hm)

end Sub.S6462
