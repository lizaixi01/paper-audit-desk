import Mathlib
import Audit.A2546
import Audit.A2546s4

set_option autoImplicit false

namespace Sub.S2546s4

theorem solution : Audit.A2546.claim_4 ↔ Audit.A2546s4.claim_1 := by
  constructor
  · intro h k n hk hn K hc1 hc2
    let phi : Finset (Fin n) → Finset ℕ := fun A => A.image Fin.val
    have hphi_card : ∀ A : Finset (Fin n), (phi A).card = A.card := by
      intro A
      exact Finset.card_image_of_injective A Fin.val_injective
    have hphi_inter : ∀ A B : Finset (Fin n), phi (A ∩ B) = phi A ∩ phi B := by
      intro A B
      ext x
      constructor
      · intro hx
        obtain ⟨a, ha, hEq⟩ := Finset.mem_image.mp hx
        obtain ⟨haA, haB⟩ := Finset.mem_inter.mp ha
        exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨a, haA, hEq⟩,
          Finset.mem_image.mpr ⟨a, haB, hEq⟩⟩
      · intro hx
        obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
        obtain ⟨a, haA, hEqA⟩ := Finset.mem_image.mp hxA
        obtain ⟨b, hbB, hEqB⟩ := Finset.mem_image.mp hxB
        have hab : a = b := Fin.ext (hEqA.trans hEqB.symm)
        subst hab
        exact Finset.mem_image.mpr ⟨_, Finset.mem_inter.mpr ⟨haA, hbB⟩, hEqA⟩
    have hmem_phi : ∀ (A : Finset (Fin n)) (y : Fin n), y ∈ A ↔ Fin.val y ∈ phi A := by
      intro A y
      constructor
      · intro hy
        exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
      · intro hy
        obtain ⟨a, ha, hEq⟩ := Finset.mem_image.mp hy
        have hay : a = y := Fin.ext hEq
        subst hay
        exact ha
    have hphi_inj : Function.Injective phi := by
      intro A B hAB
      ext y
      rw [hmem_phi A y, hmem_phi B y, hAB]
    let K2 := K.image phi
    have hcardK2 : K2.card = K.card := Finset.card_image_of_injective K hphi_inj
    have havoid2 : Audit.A2546.avoid n K2 := by
      unfold Audit.A2546.avoid
      refine ⟨?_, ?_⟩
      · intro A2 hA2
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA2
        refine ⟨?_, ?_⟩
        · intro x hx
          obtain ⟨y, hy, hEq⟩ := Finset.mem_image.mp hx
          rw [← hEq]
          exact Finset.mem_range.mpr y.2
        · rw [hphi_card]
          exact hc1 A hA
      · intro A2 hA2 B2 hB2 hne
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA2
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB2
        have hAB : A ≠ B := fun e => hne (congrArg phi e)
        have hne2 := hc2 A hA B hB hAB
        rw [← hphi_inter, hphi_card]
        exact hne2
    have hbound := h k hk n hn K2 havoid2
    rwa [hcardK2] at hbound
  · intro h k hk n hn K havoid
    have hkpos : 0 < k := hk.pos
    have hnpos : 0 < n := by
      rw [hn]
      omega
    have hFam : ∀ A ∈ K, A ⊆ Finset.range n ∧ A.card = n / 2 := havoid.1
    have hAvoid : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≠ n / 4 := havoid.2
    let f : ℕ → Fin n := fun x => if hx : x < n then ⟨x, hx⟩ else ⟨0, hnpos⟩
    have hfval : ∀ x, x < n → (f x).val = x := by
      intro x hx
      show (if hxx : x < n then (⟨x, hxx⟩ : Fin n) else ⟨0, hnpos⟩).val = x
      rw [dif_pos hx]
    have hfinj : ∀ x y, x < n → y < n → f x = f y → x = y := by
      intro x y hx hy hxy
      have hv := congrArg Fin.val hxy
      rw [hfval x hx, hfval y hy] at hv
      exact hv
    let psi : Finset ℕ → Finset (Fin n) := fun A => A.image f
    have hpsi_card : ∀ A : Finset ℕ, A ⊆ Finset.range n → (psi A).card = A.card := by
      intro A hA
      apply Finset.card_image_of_injOn
      intro x hx y hy hxy
      have hxlt : x < n := Finset.mem_range.mp (hA (Finset.mem_coe.mp hx))
      have hylt : y < n := Finset.mem_range.mp (hA (Finset.mem_coe.mp hy))
      exact hfinj x y hxlt hylt hxy
    have hpsi_inter : ∀ A B : Finset ℕ, A ⊆ Finset.range n → B ⊆ Finset.range n →
        psi (A ∩ B) = psi A ∩ psi B := by
      intro A B hA hB
      ext z
      constructor
      · intro hz
        obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp hz
        obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨x, hxA, hEq⟩,
          Finset.mem_image.mpr ⟨x, hxB, hEq⟩⟩
      · intro hz
        obtain ⟨hzA, hzB⟩ := Finset.mem_inter.mp hz
        obtain ⟨x, hxA, hEqx⟩ := Finset.mem_image.mp hzA
        obtain ⟨y, hyB, hEqy⟩ := Finset.mem_image.mp hzB
        have hxlt : x < n := Finset.mem_range.mp (hA hxA)
        have hylt : y < n := Finset.mem_range.mp (hB hyB)
        have hxy : x = y := hfinj x y hxlt hylt (hEqx.trans hEqy.symm)
        subst hxy
        exact Finset.mem_image.mpr ⟨_, Finset.mem_inter.mpr ⟨hxA, hyB⟩, hEqx⟩
    have hmem_psi : ∀ (A : Finset ℕ), A ⊆ Finset.range n → ∀ x, x < n →
        (x ∈ A ↔ f x ∈ psi A) := by
      intro A hA x hx
      constructor
      · intro hxA
        exact Finset.mem_image.mpr ⟨x, hxA, rfl⟩
      · intro hfx
        obtain ⟨y, hyA, hEq⟩ := Finset.mem_image.mp hfx
        have hylt : y < n := Finset.mem_range.mp (hA hyA)
        have hyx : y = x := hfinj y x hylt hx hEq
        subst hyx
        exact hyA
    have hpsi_inj : ∀ A B : Finset ℕ, A ⊆ Finset.range n → B ⊆ Finset.range n →
        psi A = psi B → A = B := by
      intro A B hA hB hAB
      ext x
      constructor
      · intro hx
        have hxlt : x < n := Finset.mem_range.mp (hA hx)
        have hfx : f x ∈ psi A := (hmem_psi A hA x hxlt).mp hx
        rw [hAB] at hfx
        exact (hmem_psi B hB x hxlt).mpr hfx
      · intro hx
        have hxlt : x < n := Finset.mem_range.mp (hB hx)
        have hfx : f x ∈ psi B := (hmem_psi B hB x hxlt).mp hx
        rw [← hAB] at hfx
        exact (hmem_psi A hA x hxlt).mpr hfx
    let K2 := K.image psi
    have hcardK2 : K2.card = K.card := by
      apply Finset.card_image_of_injOn
      intro A hA B hB hAB
      exact hpsi_inj A B (hFam A (Finset.mem_coe.mp hA)).1
        (hFam B (Finset.mem_coe.mp hB)).1 hAB
    have hc1 : ∀ A ∈ K2, A.card = n / 2 := by
      intro A2 hA2
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA2
      rw [hpsi_card A (hFam A hA).1]
      exact (hFam A hA).2
    have hc2 : ∀ A ∈ K2, ∀ B ∈ K2, A ≠ B → (A ∩ B).card ≠ n / 4 := by
      intro A2 hA2 B2 hB2 hne
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA2
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB2
      have hAB : A ≠ B := fun e => hne (congrArg psi e)
      have hne2 := hAvoid A hA B hB hAB
      rw [← hpsi_inter A B (hFam A hA).1 (hFam B hB).1,
        hpsi_card (A ∩ B) (Finset.Subset.trans Finset.inter_subset_left (hFam A hA).1)]
      exact hne2
    have hbound := h k n hk hn K2 hc1 hc2
    rwa [hcardK2] at hbound

end Sub.S2546s4
