import Audit.A4253
import Audit.A4253s29

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6424

open scoped Classical

private lemma ap_iff_hasKTermAP {n k : ℕ} (hk : 2 ≤ k) (Z : Finset (Fin n))
    (dec : DecidablePred (fun R : Finset (Fin n) =>
      ∃ a d : ℕ, 0 < d ∧ ∀ t : Fin n, t ∈ R ↔ ∃ j < k, t.val + 1 = a + d * j)) :
    (@Finset.filter _ _ dec (Z.powersetCard k)) ≠ ∅ ↔ Audit.A4253s29.HasKTermAP k Z := by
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

private lemma szemeredi_iff {n k : ℕ} (hk : 2 ≤ k) (δ : ℝ) (U : Finset (Fin n))
    (dec : ∀ Z : Finset (Fin n), DecidablePred (fun R : Finset (Fin n) =>
      ∃ a d : ℕ, 0 < d ∧ ∀ t : Fin n, t ∈ R ↔ ∃ j < k, t.val + 1 = a + d * j)) :
    (∀ Z ⊆ U, δ * (U.card : ℝ) ≤ (Z.card : ℝ) →
        ¬ (@Finset.filter _ _ (dec Z) (Z.powersetCard k)) = ∅) ↔
      Audit.A4253s29.IsDeltaKSzemeredi δ k U := by
  unfold Audit.A4253s29.IsDeltaKSzemeredi
  constructor
  · intro h Z hZU hcard
    exact (ap_iff_hasKTermAP hk Z (dec Z)).mp (h Z hZU hcard)
  · intro h Z hZU hcard
    exact (ap_iff_hasKTermAP hk Z (dec Z)).mpr (h Z hZU hcard)

private lemma probSubset_eq {n : ℕ} (q : ℝ)
    (P Q : Finset (Fin n) → Prop) (hPQ : ∀ U : Finset (Fin n), P U ↔ Q U)
    (dec : DecidablePred Q) :
    Audit.A4253s29.probSubset n q P =
      ∑ U ∈ (Finset.univ : Finset (Fin n)).powerset,
        @ite ℝ (Q U) (dec U) (q ^ U.card * (1 - q) ^ (n - U.card)) 0 := by
  unfold Audit.A4253s29.probSubset
  have hpow : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by
    ext U
    simp
  rw [hpow]
  refine Finset.sum_congr rfl fun U _ => ?_
  by_cases hP : P U
  · have hQ : Q U := (hPQ U).mp hP
    rw [ite_eq_left hP, ite_eq_left hQ]
  · have hQ : ¬ Q U := fun h => hP ((hPQ U).mpr h)
    rw [ite_eq_right hP, ite_eq_right hQ]

theorem solution : Audit.A4253.claim_29 ↔ Audit.A4253s29.claim_1 := by
  constructor
  · intro h k hk δ hδ0 hδ1
    obtain ⟨c, hc, hlim⟩ := h k hk δ hδ0 hδ1
    refine ⟨c, hc, fun p hp hup => ?_⟩
    have h0 := hlim p hp (by
      filter_upwards [hup] with n hn
      have hEq : (n : ℝ) ^ (-(1 : ℝ) / ((k : ℝ) - 1)) = (n : ℝ) ^ (-(1 / ((k : ℝ) - 1))) := by
        rw [neg_div]
      exact (congrArg (fun x => p n ≤ c * x) hEq).mpr hn)
    exact (congrArg (fun f => Filter.Tendsto f Filter.atTop (nhds 0))
      (funext fun n => probSubset_eq (p n) _ _ (fun U => (szemeredi_iff hk δ U _).symm) _)).mpr h0
  · intro h k hk δ hδ0 hδ1
    obtain ⟨c, hc, hlim⟩ := h k hk δ hδ0 hδ1
    refine ⟨c, hc, fun p hp hup => ?_⟩
    have h0 := hlim p hp (by
      filter_upwards [hup] with n hn
      have hEq : (n : ℝ) ^ (-(1 : ℝ) / ((k : ℝ) - 1)) = (n : ℝ) ^ (-(1 / ((k : ℝ) - 1))) := by
        rw [neg_div]
      exact (congrArg (fun x => p n ≤ c * x) hEq).mp hn)
    exact (congrArg (fun f => Filter.Tendsto f Filter.atTop (nhds 0))
      (funext fun n => probSubset_eq (p n) _ _ (fun U => (szemeredi_iff hk δ U _).symm) _)).mp h0

end Sub.S6424
