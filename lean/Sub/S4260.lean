import Mathlib
import Audit.A4253
import Audit.A4253s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4260

open scoped BigOperators

def a4253ExactAP {n : ℕ} (k : ℕ) (R : Finset (Fin n)) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ t : Fin n,
    t ∈ R ↔ ∃ j < k, t.val + 1 = a + d * j

noncomputable def a4253APFree {n : ℕ} (k : ℕ) (U : Finset (Fin n)) : Prop := by
  classical
  exact (U.powersetCard k).filter (a4253ExactAP k) = ∅

noncomputable def a4253Count (n k m : ℕ) : ℕ := by
  classical
  exact (((Finset.univ : Finset (Fin n)).powersetCard m).filter (a4253APFree k)).card

theorem a4253_hasAP_iff {n k : ℕ} (hk : 1 ≤ k) (U : Finset (Fin n)) :
    Audit.A4253s1.hasAP k n U ↔
      ∃ R ∈ U.powersetCard k, a4253ExactAP k R := by
  classical
  constructor
  · rintro ⟨a, d, hd, hAP⟩
    choose hb hmem using hAP
    let f : Fin k → Fin n := fun i => ⟨a + i.val * d, hb i⟩
    let R : Finset (Fin n) := Finset.univ.image f
    have hfinj : Function.Injective f := by
      intro i j hij
      apply Fin.ext
      have hv := congrArg Fin.val hij
      dsimp [f] at hv
      nlinarith
    have hRcard : R.card = k := by
      simp [R, Finset.card_image_of_injective _ hfinj]
    have hRsub : R ⊆ U := by
      intro t ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact hmem i
    have hExact : a4253ExactAP k R := by
      refine ⟨a + 1, d, hd, ?_⟩
      intro t
      constructor
      · intro ht
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
        refine ⟨i.val, i.isLt, ?_⟩
        dsimp [f]
        rw [Nat.mul_comm i.val d]
        omega
      · rintro ⟨j, hj, heq⟩
        apply Finset.mem_image.mpr
        refine ⟨⟨j, hj⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        dsimp [f]
        rw [Nat.mul_comm j d]
        omega
    exact ⟨R, Finset.mem_powersetCard.mpr ⟨hRsub, hRcard⟩, hExact⟩
  · rintro ⟨R, hRmem, a, d, hd, hex⟩
    obtain ⟨hRsub, hRcard⟩ := Finset.mem_powersetCard.mp hRmem
    let s : Finset ℕ := (Finset.range k).image (fun j => a + d * j)
    have hsinj : Function.Injective (fun j => a + d * j) := by
      intro i j hij
      nlinarith
    have hscard : s.card = k := by
      simp [s, Finset.card_image_of_injective _ hsinj]
    have himage_sub : R.image (fun t => t.val + 1) ⊆ s := by
      intro y hy
      obtain ⟨t, htR, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨j, hj, heq⟩ := (hex t).mp htR
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, heq.symm⟩
    have hinj : Function.Injective (fun t : Fin n => t.val + 1) := by
      intro x y hxy
      dsimp at hxy
      apply Fin.ext
      omega
    have himage_card : (R.image (fun t => t.val + 1)).card = k := by
      rw [Finset.card_image_of_injective _ hinj, hRcard]
    have himage_eq : R.image (fun t => t.val + 1) = s := by
      apply Finset.eq_of_subset_of_card_le himage_sub
      rw [himage_card, hscard]
    have ha : 0 < a := by
      have haMem : a ∈ s := by
        apply Finset.mem_image.mpr
        exact ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
      rw [← himage_eq] at haMem
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp haMem
      omega
    refine ⟨a - 1, d, hd, ?_⟩
    intro i
    have hiMem : a + d * i.val ∈ s := by
      exact Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩
    rw [← himage_eq] at hiMem
    obtain ⟨t, htR, htval⟩ := Finset.mem_image.mp hiMem
    have htU := hRsub htR
    have hval : t.val = a - 1 + i.val * d := by
      rw [Nat.mul_comm i.val d]
      omega
    refine ⟨by omega, ?_⟩
    have heq : (⟨a - 1 + i.val * d, by omega⟩ : Fin n) = t := Fin.ext hval.symm
    rwa [heq]

theorem a4253_apFree_iff {n k : ℕ} (hk : 1 ≤ k) (U : Finset (Fin n)) :
    a4253APFree k U ↔ ¬ Audit.A4253s1.hasAP k n U := by
  classical
  unfold a4253APFree
  rw [Finset.filter_eq_empty_iff]
  constructor
  · intro h hAP
    obtain ⟨R, hR, hExact⟩ := (a4253_hasAP_iff hk U).mp hAP
    exact h hR hExact
  · intro h R hR hExact
    exact h ((a4253_hasAP_iff hk U).mpr ⟨R, hR, hExact⟩)

theorem a4253_count_eq (n k m : ℕ) (hk : 1 ≤ k) :
    a4253Count n k m = Audit.A4253s1.apFreeCount k n m := by
  classical
  unfold a4253Count Audit.A4253s1.apFreeCount
  congr 1
  ext A
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powerset,
    Finset.subset_univ, true_and]
  rw [a4253_apFree_iff hk]

theorem solution : Audit.A4253.claim_1 ↔ Audit.A4253s1.claim_1 := by
  change (∀ β : ℝ, 0 < β → ∀ k : ℕ, 2 ≤ k →
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
      C * (n : ℝ) ^ (1 - 1 / ((k : ℝ) - 1)) ≤ (m : ℝ) →
        a4253Count n k m ≤ (⌊β * (n : ℝ)⌋₊).choose m) ↔
    (∀ β : ℝ, 0 < β → ∀ k : ℕ, 2 ≤ k →
      ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        ∀ m : ℕ, C * (n : ℝ) ^ (1 - 1 / ((k : ℝ) - 1)) ≤ (m : ℝ) →
          Audit.A4253s1.apFreeCount k n m ≤ Nat.choose ⌊β * (n : ℝ)⌋₊ m)
  constructor
  · intro h β hβ k hk
    obtain ⟨C, hC, N, hN⟩ := h β hβ k hk
    refine ⟨C, hC, N, ?_⟩
    intro n hn m hm
    have hc := hN n hn m hm
    rwa [a4253_count_eq n k m (by omega)] at hc
  · intro h β hβ k hk
    obtain ⟨C, hC, N, hN⟩ := h β hβ k hk
    refine ⟨C, hC, N, ?_⟩
    intro n hn m hm
    have hc := hN n hn m hm
    rwa [← a4253_count_eq n k m (by omega)] at hc

end Sub.S4260
