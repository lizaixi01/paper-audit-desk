import Mathlib
import Audit.A4068
import Audit.A4068s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4504

theorem solution : Audit.A4068.claim_12 ↔ Audit.A4068s12.claim_1 := by
  have hU : ∀ n k F, Audit.A4068.uniformFam n k F ↔ F ⊆ Audit.A4068s12.ksets n k := by
    intro n k F; rfl
  have hM : ∀ F, Audit.A4068.meetsFam F ↔ Audit.A4068s12.isInter F := by
    intro F
    unfold Audit.A4068.meetsFam Audit.A4068s12.isInter
    simp only [Finset.not_disjoint_iff_nonempty_inter]
  have hD : ∀ n F, Audit.A4068.diversityX n F = Audit.A4068s12.diversity n F := by
    intro n F
    unfold Audit.A4068.diversityX Audit.A4068.maxDegX Audit.A4068.haveX
      Audit.A4068s12.diversity Audit.A4068s12.deg
    rfl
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
  have hcard1 : ∀ n F, F ⊆ Audit.A4068s12.ksets n 1 →
      Audit.A4068s12.isInter F → F.card ≤ 1 := by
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
  have hdiv0 : ∀ n F, F ⊆ Audit.A4068s12.ksets n 1 →
      Audit.A4068s12.isInter F → Audit.A4068s12.diversity n F = 0 := by
    intro n F hF hI
    have hle1 := hcard1 n F hF hI
    have hcases : F.card = 0 ∨ F.card = 1 := by omega
    rcases hcases with h0 | h1
    · have hF0 : F = ∅ := Finset.card_eq_zero.mp h0
      subst hF0
      unfold Audit.A4068s12.diversity Audit.A4068s12.deg
      simp
    · obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp h1
      have hA_mem : A ∈ Audit.A4068s12.ksets n 1 := hF (Finset.mem_singleton_self A)
      have hsub : A ⊆ Audit.A4068s12.ground n := (Finset.mem_powersetCard.mp hA_mem).1
      have hAcard : A.card = 1 := (Finset.mem_powersetCard.mp hA_mem).2
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hAcard
      have hag : a ∈ Audit.A4068s12.ground n := hsub (by simp)
      unfold Audit.A4068s12.diversity Audit.A4068s12.deg
      have hsup : (Audit.A4068s12.ground n).sup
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
          have h2 := Finset.le_sup (s := Audit.A4068s12.ground n)
            (f := fun i => (({ {a} } : Finset (Finset ℕ)).filter (fun A => i ∈ A)).card) hag
          omega
      simp [hsup]
  unfold Audit.A4068.claim_12 Audit.A4068s12.claim_1
  constructor
  · intro H n k hk hn F hF hI
    have hF' : Audit.A4068.uniformFam n k F := (hU n k F).mpr hF
    have hI' : Audit.A4068.meetsFam F := (hM F).mpr hI
    by_cases hk2 : 2 ≤ k
    · have h0 := H n k hk hn F hF' hI'
      calc Audit.A4068s12.diversity n F
          = Audit.A4068.diversityX n F := (hD n F).symm
        _ ≤ Audit.A4068.binX ((n : ℤ) - 3) ((k : ℤ) - 2) := h0
        _ = Nat.choose (n - 3) (k - 2) := hbin n k hk2 hn
    · have hk1 : k = 1 := by omega
      have hcard := hcard1 n F (by simpa [hk1] using hF) (by simpa [hk1] using hI)
      have hch : Nat.choose (n - 3) (k - 2) = 1 := by rw [hk1]; simp
      calc Audit.A4068s12.diversity n F
          ≤ F.card := Nat.sub_le _ _
        _ ≤ 1 := hcard
        _ = Nat.choose (n - 3) (k - 2) := hch.symm
  · intro H n k hk hn F hF hI
    have hF' : F ⊆ Audit.A4068s12.ksets n k := (hU n k F).mp hF
    have hI' : Audit.A4068s12.isInter F := (hM F).mp hI
    by_cases hk2 : 2 ≤ k
    · have h0 := H n k hk hn F hF' hI'
      calc Audit.A4068.diversityX n F
          = Audit.A4068s12.diversity n F := hD n F
        _ ≤ Nat.choose (n - 3) (k - 2) := h0
        _ = Audit.A4068.binX ((n : ℤ) - 3) ((k : ℤ) - 2) := (hbin n k hk2 hn).symm
    · have hk1 : k = 1 := by omega
      have hF1 : F ⊆ Audit.A4068s12.ksets n 1 := by simpa [hk1] using hF'
      have hI1 : Audit.A4068s12.isInter F := hI'
      have hd0 := hdiv0 n F hF1 hI1
      have hzero : Audit.A4068.binX ((n : ℤ) - 3) ((k : ℤ) - 2) = 0 := by
        unfold Audit.A4068.binX
        rw [if_neg]
        intro hc
        omega
      calc Audit.A4068.diversityX n F
          = Audit.A4068s12.diversity n F := hD n F
        _ = 0 := hd0
        _ ≤ Audit.A4068.binX ((n : ℤ) - 3) ((k : ℤ) - 2) := le_of_eq hzero.symm

end Sub.S4504
