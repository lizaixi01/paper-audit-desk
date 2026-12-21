import Mathlib
import Audit.A2546
import Audit.A2546s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2546s5

theorem solution : Audit.A2546.claim_5 ↔ Audit.A2546s5.claim_1 := by
  unfold Audit.A2546.claim_5 Audit.A2546.avoid Audit.A2546.Fam Audit.A2546s5.claim_1
  constructor
  · intro h5 n hn h4 K hK1 hK2
    let f : Finset ℕ → Finset ℕ := fun A => A.image (· - 1)
    let K' : Finset (Finset ℕ) := K.image f
    have h_inv : ∀ A ∈ K, (f A).image (· + 1) = A := by
      intro A hA
      ext z
      constructor
      · intro hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
        have hx1 : 1 ≤ x := (Finset.mem_Icc.mp ((hK1 A hA).1 hx)).1
        rw [Nat.sub_add_cancel hx1]
        exact hx
      · intro hz
        have hz1 : 1 ≤ z := (Finset.mem_Icc.mp ((hK1 A hA).1 hz)).1
        exact Finset.mem_image.mpr
          ⟨z - 1, Finset.mem_image.mpr ⟨z, hz, rfl⟩, Nat.sub_add_cancel hz1⟩
    have hf_inj : Set.InjOn f (K : Set (Finset ℕ)) := by
      intro A hA B hB hAB
      rw [← h_inv A hA, ← h_inv B hB, hAB]
    have hcardK : K'.card = K.card := Finset.card_image_of_injOn hf_inj
    have hK'_fam : ∀ A' ∈ K', A' ⊆ Finset.range n ∧ A'.card = n / 2 := by
      intro A' hA'
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
      dsimp only [f]
      constructor
      · intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        have hxIcc := Finset.mem_Icc.mp ((hK1 A hA).1 hx)
        exact Finset.mem_range.mpr (by omega)
      · have hinjA : Set.InjOn (· - 1) (A : Set ℕ) := by
          intro x hx y hy hxy; change x - 1 = y - 1 at hxy
          have hx1 : 1 ≤ x := (Finset.mem_Icc.mp ((hK1 A hA).1 (Finset.mem_coe.mp hx))).1
          have hy1 : 1 ≤ y := (Finset.mem_Icc.mp ((hK1 A hA).1 (Finset.mem_coe.mp hy))).1
          omega
        rw [Finset.card_image_of_injOn hinjA, (hK1 A hA).2]
    have hK'_inter : ∀ A' ∈ K', ∀ B' ∈ K', A' ≠ B' → (A' ∩ B').card ≠ n / 4 := by
      intro A' hA' B' hB' hne
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB'
      have hneAB : A ≠ B := fun h => hne (congrArg f h)
      have h_inter : f A ∩ f B = f (A ∩ B) := by
        ext z
        constructor
        · intro hz
          obtain ⟨hzA, hzB⟩ := Finset.mem_inter.mp hz
          obtain ⟨x, hx, hxz⟩ := Finset.mem_image.mp hzA
          obtain ⟨y, hy, hyz⟩ := Finset.mem_image.mp hzB
          have hx1 : 1 ≤ x := (Finset.mem_Icc.mp ((hK1 A hA).1 hx)).1
          have hy1 : 1 ≤ y := (Finset.mem_Icc.mp ((hK1 B hB).1 hy)).1
          have hxy : x = y := by omega
          rw [← hxy] at hy
          exact Finset.mem_image.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hy⟩, hxz⟩
        · intro hz
          obtain ⟨x, hxAB, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hxAB
          exact Finset.mem_inter.mpr
            ⟨Finset.mem_image.mpr ⟨x, hxA, rfl⟩, Finset.mem_image.mpr ⟨x, hxB, rfl⟩⟩
      have hinjAB : Set.InjOn (· - 1) ((A ∩ B : Finset ℕ) : Set ℕ) := by
        intro x hx y hy hxy; change x - 1 = y - 1 at hxy
        have hxA : x ∈ A := (Finset.mem_inter.mp (Finset.mem_coe.mp hx)).1
        have hyA : y ∈ A := (Finset.mem_inter.mp (Finset.mem_coe.mp hy)).1
        have hx1 : 1 ≤ x := (Finset.mem_Icc.mp ((hK1 A hA).1 hxA)).1
        have hy1 : 1 ≤ y := (Finset.mem_Icc.mp ((hK1 A hA).1 hyA)).1
        omega
      rw [h_inter]
      dsimp only [f]
      rw [Finset.card_image_of_injOn hinjAB]
      exact hK2 A hA B hB hneAB
    have hbound := h5 n hn h4 K' ⟨hK'_fam, hK'_inter⟩
    rwa [hcardK] at hbound
  · intro h1 n hn h4 K ⟨hK1, hK2⟩
    let g : Finset ℕ → Finset ℕ := fun A => A.image (· + 1)
    let K' : Finset (Finset ℕ) := K.image g
    have hsucc_inj : Function.Injective (· + 1) := fun _ _ h => Nat.succ.inj h
    have hg_inj : Function.Injective g := by
      intro A B hAB
      ext z
      have hmem : z + 1 ∈ g A ↔ z + 1 ∈ g B := by rw [hAB]
      constructor
      · intro hz
        obtain ⟨x, hx, hx_eq⟩ := Finset.mem_image.mp (hmem.mp (Finset.mem_image.mpr ⟨z, hz, rfl⟩))
        have hxz : x = z := Nat.succ.inj hx_eq
        rw [← hxz]
        exact hx
      · intro hz
        obtain ⟨x, hx, hx_eq⟩ := Finset.mem_image.mp (hmem.mpr (Finset.mem_image.mpr ⟨z, hz, rfl⟩))
        have hxz : x = z := Nat.succ.inj hx_eq
        rw [← hxz]
        exact hx
    have hcardK : K'.card = K.card := Finset.card_image_of_injective K hg_inj
    have hK'_fam : ∀ A' ∈ K', A' ⊆ Finset.Icc 1 n ∧ A'.card = n / 2 := by
      intro A' hA'
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
      dsimp only [g]
      constructor
      · intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        have hxn : x < n := Finset.mem_range.mp ((hK1 A hA).1 hx)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · rw [Finset.card_image_of_injective A hsucc_inj, (hK1 A hA).2]
    have hK'_inter : ∀ A' ∈ K', ∀ B' ∈ K', A' ≠ B' → (A' ∩ B').card ≠ n / 4 := by
      intro A' hA' B' hB' hne
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB'
      have hneAB : A ≠ B := fun h => hne (congrArg g h)
      have h_inter : g A ∩ g B = g (A ∩ B) := by
        ext z
        constructor
        · intro hz
          obtain ⟨hzA, hzB⟩ := Finset.mem_inter.mp hz
          obtain ⟨x, hx, hxz⟩ := Finset.mem_image.mp hzA
          obtain ⟨y, hy, hyz⟩ := Finset.mem_image.mp hzB
          have hxy : x = y := Nat.succ.inj (hxz.trans hyz.symm)
          rw [← hxy] at hy
          exact Finset.mem_image.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hy⟩, hxz⟩
        · intro hz
          obtain ⟨x, hxAB, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hxAB
          exact Finset.mem_inter.mpr
            ⟨Finset.mem_image.mpr ⟨x, hxA, rfl⟩, Finset.mem_image.mpr ⟨x, hxB, rfl⟩⟩
      rw [h_inter]
      dsimp only [g]
      rw [Finset.card_image_of_injective (A ∩ B) hsucc_inj]
      exact hK2 A hA B hB hneAB
    have hbound := h1 n hn h4 K' hK'_fam hK'_inter
    rwa [hcardK] at hbound

end Sub.S2546s5
