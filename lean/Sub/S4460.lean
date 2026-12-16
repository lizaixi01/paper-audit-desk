import Mathlib
import Audit.A4068
import Audit.A4068s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4460

theorem solution : Audit.A4068.claim_15 ↔ Audit.A4068s15.claim_1 := by
  have hU : ∀ n k F, Audit.A4068.uniformFam n k F ↔ F ⊆ Audit.A4068s15.ksets n k := by
    intro n k F; rfl
  have hM : ∀ F, Audit.A4068.meetsFam F ↔ Audit.A4068s15.isInter F := by
    intro F
    unfold Audit.A4068.meetsFam Audit.A4068s15.isInter
    simp only [Finset.not_disjoint_iff_nonempty_inter]
  have hD : ∀ n F, Audit.A4068.diversityX n F = Audit.A4068s15.diversity n F := by
    intro n F
    unfold Audit.A4068.diversityX Audit.A4068.maxDegX Audit.A4068.haveX
      Audit.A4068s15.diversity Audit.A4068s15.deg
    rfl
  have hShiftSet : ∀ i j (A : Finset ℕ), Audit.A4068s15.shiftSet i j A =
      UV.compress ({i} : Finset ℕ) {j} A := by
    intro i j A
    unfold Audit.A4068s15.shiftSet UV.compress
    by_cases h : j ∈ A ∧ i ∉ A
    · rw [if_pos h]
      have hd : Disjoint ({i} : Finset ℕ) A := by
        rw [Finset.disjoint_singleton_left]
        exact h.2
      have hle : ({j} : Finset ℕ) ≤ A := by
        rw [Finset.singleton_subset_iff]
        exact h.1
      rw [if_pos ⟨hd, hle⟩]
      have hne : i ≠ j := fun hij => h.2 (hij ▸ h.1)
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (hxi | ⟨hxj, hxA⟩)
        · subst hxi
          exact ⟨Or.inr rfl, hne⟩
        · exact ⟨Or.inl hxA, hxj⟩
      · rintro ⟨hxA | hxi, hxj⟩
        · exact Or.inr ⟨hxj, hxA⟩
        · subst hxi
          exact Or.inl rfl
    · rw [if_neg h]
      have hc : ¬ (Disjoint ({i} : Finset ℕ) A ∧ ({j} : Finset ℕ) ≤ A) := by
        rintro ⟨hd, hle⟩
        rw [Finset.disjoint_singleton_left] at hd
        rw [Finset.singleton_subset_iff] at hle
        exact h ⟨hle, hd⟩
      rw [if_neg hc]
  have hMem : ∀ (i j : ℕ) (F : Finset (Finset ℕ)) (A : Finset ℕ),
      A ∈ Audit.A4068s15.shiftFam i j F ↔ A ∈ UV.compression ({i} : Finset ℕ) {j} F := by
    intro i j F A
    rw [UV.mem_compression]
    unfold Audit.A4068s15.shiftFam
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro (⟨B, hB, hBA⟩ | ⟨hA, hcA⟩)
      · by_cases hAF : A ∈ F
        · left
          refine ⟨hAF, ?_⟩
          have hSS : Audit.A4068s15.shiftSet i j (Audit.A4068s15.shiftSet i j B) =
              Audit.A4068s15.shiftSet i j B := by
            rw [hShiftSet i j (Audit.A4068s15.shiftSet i j B), hShiftSet i j B, UV.compress_idem]
          have hcomp : UV.compress ({i} : Finset ℕ) {j} A = A := by
            rw [← hBA, ← hShiftSet i j (Audit.A4068s15.shiftSet i j B)]
            exact hSS
          rw [hcomp]
          exact hAF
        · right
          refine ⟨hAF, B, hB, ?_⟩
          rw [← hShiftSet i j B]
          exact hBA
      · left
        refine ⟨hA, ?_⟩
        rw [← hShiftSet i j A]
        exact hcA
    · rintro (⟨hA, hcA⟩ | ⟨hAF, B, hB, hBA⟩)
      · right
        exact ⟨hA, (hShiftSet i j A).symm ▸ hcA⟩
      · left
        refine ⟨B, hB, ?_⟩
        rw [hShiftSet i j B]
        exact hBA
  have hMove : ∀ i j F, Audit.A4068s15.shiftFam i j F = Audit.A4068.moveF j i F := by
    intro i j F
    unfold Audit.A4068.moveF
    apply Finset.ext
    intro A
    rw [hMem]
  have hSh : ∀ n F, Audit.A4068.shiftedF n F ↔ Audit.A4068s15.isShifted n F := by
    intro n F
    unfold Audit.A4068.shiftedF Audit.A4068.shiftedFrom Audit.A4068s15.isShifted
    constructor
    · intro h i j h1 hij hjn
      rw [hMove]
      exact h h1 hij hjn
    · intro h i j h1 hji hin
      rw [← hMove j i]
      exact h j i h1 hji hin
  have hbin : ∀ (n k : ℕ), 2 ≤ k → 3*k ≤ n →
      Audit.A4068.binX ((n : ℤ) - 3) ((k : ℤ) - 2) = Nat.choose (n - 3) (k - 2) := by
    intro n k hk hn
    unfold Audit.A4068.binX
    have h0 : 0 ≤ ((k : ℤ) - 2) := by omega
    have hle : ((k : ℤ) - 2) ≤ ((n : ℤ) - 3) := by omega
    rw [if_pos ⟨h0, hle⟩]
    have hne : ((n : ℤ) - 3) = ((n - 3 : ℕ) : ℤ) := by omega
    have hke : ((k : ℤ) - 2) = ((k - 2 : ℕ) : ℤ) := by omega
    rw [hne, hke, Int.toNat_natCast, Int.toNat_natCast]
  have hcard1 : ∀ n F, F ⊆ Audit.A4068s15.ksets n 1 →
      Audit.A4068s15.isInter F → F.card ≤ 1 := by
    intro n F hF hI
    rw [Finset.card_le_one]
    intro A hA B hB
    by_contra hne
    have hA1 : A.card = 1 := (Finset.mem_powersetCard.mp (hF hA)).2
    have hB1 : B.card = 1 := (Finset.mem_powersetCard.mp (hF hB)).2
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA1
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hB1
    have hab : a ≠ b := by intro h; exact hne (by rw [h])
    obtain ⟨x, hx⟩ := hI {a} hA {b} hB
    simp [hab] at hx
  have hdiv0 : ∀ n F, F ⊆ Audit.A4068s15.ksets n 1 →
      Audit.A4068s15.isInter F → Audit.A4068s15.diversity n F = 0 := by
    intro n F hF hI
    have hle1 := hcard1 n F hF hI
    have hcases : F.card = 0 ∨ F.card = 1 := by omega
    rcases hcases with h0 | h1
    · have hF0 : F = ∅ := Finset.card_eq_zero.mp h0
      subst hF0
      unfold Audit.A4068s15.diversity Audit.A4068s15.deg
      simp
    · obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp h1
      have hA_mem : A ∈ Audit.A4068s15.ksets n 1 := hF (Finset.mem_singleton_self A)
      have hsub : A ⊆ Audit.A4068s15.ground n := (Finset.mem_powersetCard.mp hA_mem).1
      have hAcard : A.card = 1 := (Finset.mem_powersetCard.mp hA_mem).2
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hAcard
      have hag : a ∈ Audit.A4068s15.ground n := hsub (by simp)
      unfold Audit.A4068s15.diversity Audit.A4068s15.deg
      have hsup : (Audit.A4068s15.ground n).sup
          (fun i => (({ {a} } : Finset (Finset ℕ)).filter (fun A => i ∈ A)).card) = 1 := by
        apply le_antisymm
        · apply Finset.sup_le
          intro i hi
          have := Finset.card_le_card (Finset.filter_subset (fun A : Finset ℕ => i ∈ A)
            ({ {a} } : Finset (Finset ℕ)))
          simpa using this
        · have h1 : (({ {a} } : Finset (Finset ℕ)).filter (fun A => a ∈ A)).card = 1 := by
            have hfilter : ({ {a} } : Finset (Finset ℕ)).filter (fun A => a ∈ A) = { {a} } := by
              ext A
              rw [Finset.mem_filter, Finset.mem_singleton]
              constructor
              · exact fun h => h.1
              · intro h; subst h; simp
            rw [hfilter]; simp
          have h2 := Finset.le_sup (s := Audit.A4068s15.ground n)
            (f := fun i => (({ {a} } : Finset (Finset ℕ)).filter (fun A => i ∈ A)).card) hag
          omega
      simp [hsup]
  unfold Audit.A4068.claim_15 Audit.A4068s15.claim_1
  constructor
  · intro H n k hk hn F hF hI hS
    by_cases hk2 : 2 ≤ k
    · have h0 := H n k hk hn F ((hU n k F).mpr hF) ((hM F).mpr hI) ((hSh n F).mpr hS)
      rw [hD n F, hbin n k hk2 hn] at h0
      exact h0
    · have hk1 : k = 1 := by omega
      have hd0 := hdiv0 n F (by simpa [hk1] using hF) (by simpa [hk1] using hI)
      rw [hd0]
      exact Nat.zero_le _
  · intro H n k hk hn F hF hI hS
    by_cases hk2 : 2 ≤ k
    · have h0 := H n k hk hn F ((hU n k F).mp hF) ((hM F).mp hI) ((hSh n F).mp hS)
      rw [hD n F, hbin n k hk2 hn]
      exact h0
    · have hk1 : k = 1 := by omega
      have hF1 : F ⊆ Audit.A4068s15.ksets n 1 := by simpa [hk1] using (hU n k F).mp hF
      have hI1 : Audit.A4068s15.isInter F := (hM F).mp hI
      have hd0 := hdiv0 n F hF1 hI1
      rw [hD n F, hd0]
      have hzero : Audit.A4068.binX ((n : ℤ) - 3) ((k : ℤ) - 2) = 0 := by
        unfold Audit.A4068.binX
        rw [if_neg]
        intro hc
        omega
      rw [hzero]

end Sub.S4460
