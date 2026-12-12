import Mathlib
import Audit.A2546
import Audit.A2546s2

set_option autoImplicit false

namespace Sub.S2546s2

open Finset
theorem solution : Audit.A2546.claim_2 ↔ Audit.A2546s2.claim_1 := by
  constructor
  · intro hlar
    unfold Audit.A2546.claim_2 Audit.A2546.Larman at hlar
    unfold Audit.A2546s2.claim_1
    intro n k t K hn hcard hinter
    have hInter : ∀ A B : Finset (Fin n),
        ((A.image Fin.val) ∩ (B.image Fin.val)).card = (A ∩ B).card := by
      intro A B
      apply Eq.symm
      apply card_bij (fun x _ => x.val)
      · intro x hx
        obtain ⟨hxA, hxB⟩ := mem_inter.mp hx
        exact mem_inter.mpr ⟨mem_image.mpr ⟨x, hxA, rfl⟩, mem_image.mpr ⟨x, hxB, rfl⟩⟩
      · intro x _ y _ hxy
        exact Fin.ext hxy
      · intro z hz
        obtain ⟨hzA, hzB⟩ := mem_inter.mp hz
        obtain ⟨x, hxA, hxz⟩ := mem_image.mp hzA
        obtain ⟨y, hyB, hyz⟩ := mem_image.mp hzB
        have hxy : x = y := Fin.ext (hxz.trans hyz.symm)
        refine ⟨x, mem_inter.mpr ⟨hxA, ?_⟩, hxz⟩
        rw [hxy]
        exact hyB
    have hInj : ∀ A B : Finset (Fin n), A.image Fin.val = B.image Fin.val → A = B := by
      intro A B hab
      ext x
      constructor
      · intro hxA
        have hv : x.val ∈ A.image Fin.val := mem_image.mpr ⟨x, hxA, rfl⟩
        rw [hab] at hv
        obtain ⟨y, hyB, hyx⟩ := mem_image.mp hv
        have hxy : y = x := Fin.ext hyx
        subst hxy
        exact hyB
      · intro hxB
        have hv : x.val ∈ B.image Fin.val := mem_image.mpr ⟨x, hxB, rfl⟩
        rw [← hab] at hv
        obtain ⟨y, hyA, hyx⟩ := mem_image.mp hv
        have hxy : y = x := Fin.ext hyx
        subst hxy
        exact hyA
    have hFam : ∀ A ∈ K.image (fun A : Finset (Fin n) => A.image Fin.val),
        A ⊆ range n ∧ A.card = k := by
      intro B hB
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
      change A.image Fin.val ⊆ range n ∧ (A.image Fin.val).card = k
      refine ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨y, hy, hyx⟩ := mem_image.mp hx
        rw [mem_range, ← hyx]
        exact y.2
      · rw [← hcard A hA]
        apply Eq.symm
        apply card_bij (fun x _ => x.val)
        · intro x hx
          exact mem_image.mpr ⟨x, hx, rfl⟩
        · intro x _ y _ hxy
          exact Fin.ext hxy
        · intro z hz
          obtain ⟨x, hx, hxz⟩ := mem_image.mp hz
          exact ⟨x, hx, hxz⟩
    have hEq : ∀ A ∈ K.image (fun A : Finset (Fin n) => A.image Fin.val),
        ∀ B ∈ K.image (fun A : Finset (Fin n) => A.image Fin.val),
        A ≠ B → t = (A ∩ B).card := by
      intro A hA B hB hne
      obtain ⟨A', hA', rfl⟩ := mem_image.mp hA
      obtain ⟨B', hB', rfl⟩ := mem_image.mp hB
      change t = ((A'.image Fin.val) ∩ (B'.image Fin.val)).card
      have hne' : A' ≠ B' :=
        fun he => hne (congrArg (fun X : Finset (Fin n) => X.image Fin.val) he)
      have ht := hinter A' hA' B' hB' hne'
      rw [hInter A' B']
      exact ht.symm
    obtain ⟨f, hf⟩ := hlar n k t hn _ hFam hEq
    refine ⟨fun A => f (A.image Fin.val), ?_⟩
    intro A hA B hB hne hfab
    have hne' : A.image Fin.val ≠ B.image Fin.val :=
      fun he => hne (hInj A B he)
    have hmemA : A.image Fin.val ∈ K.image (fun A : Finset (Fin n) => A.image Fin.val) :=
      mem_image.mpr ⟨A, hA, rfl⟩
    have hmemB : B.image Fin.val ∈ K.image (fun A : Finset (Fin n) => A.image Fin.val) :=
      mem_image.mpr ⟨B, hB, rfl⟩
    have hres := hf _ hmemA _ hmemB hne' hfab
    rw [hInter A B] at hres
    exact hres.symm
  · intro h
    unfold Audit.A2546s2.claim_1 at h
    unfold Audit.A2546.claim_2 Audit.A2546.Larman
    intro n k t hn K hFam hEq
    have hψcard : ∀ A : Finset ℕ, A ⊆ range n →
        (univ.filter (fun x : Fin n => x.val ∈ A)).card = A.card := by
      intro A hsub
      apply Eq.symm
      apply card_bij (fun x hx => (⟨x, mem_range.mp (hsub hx)⟩ : Fin n))
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _, hx⟩
      · intro x _ y _ hxy
        exact congrArg Fin.val hxy
      · intro y hy
        obtain ⟨_, hyA⟩ := mem_filter.mp hy
        refine ⟨y.val, hyA, ?_⟩
        exact Fin.ext rfl
    have hψInter : ∀ A B : Finset ℕ, A ⊆ range n → B ⊆ range n →
        ((univ.filter (fun x : Fin n => x.val ∈ A)) ∩
          (univ.filter (fun x : Fin n => x.val ∈ B))).card = (A ∩ B).card := by
      intro A B hsubA hsubB
      apply Eq.symm
      apply card_bij (fun x hx => (⟨x, mem_range.mp (hsubA (mem_inter.mp hx).1)⟩ : Fin n))
      · intro x hx
        obtain ⟨hxA, hxB⟩ := mem_inter.mp hx
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxA⟩, mem_filter.mpr ⟨mem_univ _, hxB⟩⟩
      · intro x _ y _ hxy
        exact congrArg Fin.val hxy
      · intro y hy
        obtain ⟨hyA, hyB⟩ := mem_inter.mp hy
        obtain ⟨_, hyA'⟩ := mem_filter.mp hyA
        obtain ⟨_, hyB'⟩ := mem_filter.mp hyB
        refine ⟨y.val, mem_inter.mpr ⟨hyA', hyB'⟩, ?_⟩
        exact Fin.ext rfl
    have hψInj : ∀ A B : Finset ℕ, A ⊆ range n → B ⊆ range n →
        (univ.filter (fun x : Fin n => x.val ∈ A)) =
          (univ.filter (fun x : Fin n => x.val ∈ B)) → A = B := by
      intro A B hsubA hsubB hab
      ext x
      constructor
      · intro hxA
        have hyA : (⟨x, mem_range.mp (hsubA hxA)⟩ : Fin n) ∈
            univ.filter (fun x : Fin n => x.val ∈ A) :=
          mem_filter.mpr ⟨mem_univ _, hxA⟩
        rw [hab] at hyA
        exact (mem_filter.mp hyA).2
      · intro hxB
        have hyB : (⟨x, mem_range.mp (hsubB hxB)⟩ : Fin n) ∈
            univ.filter (fun x : Fin n => x.val ∈ B) :=
          mem_filter.mpr ⟨mem_univ _, hxB⟩
        rw [← hab] at hyB
        exact (mem_filter.mp hyB).2
    have hcardK : ∀ A ∈ K.image (fun A : Finset ℕ =>
        univ.filter (fun x : Fin n => x.val ∈ A)), A.card = k := by
      intro B hB
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
      change (univ.filter (fun x : Fin n => x.val ∈ A)).card = k
      rw [hψcard A (hFam A hA).1]
      exact (hFam A hA).2
    have hEqK : ∀ A ∈ K.image (fun A : Finset ℕ =>
        univ.filter (fun x : Fin n => x.val ∈ A)),
        ∀ B ∈ K.image (fun A : Finset ℕ =>
        univ.filter (fun x : Fin n => x.val ∈ A)),
        A ≠ B → (A ∩ B).card = t := by
      intro A hA B hB hne
      obtain ⟨A', hA', rfl⟩ := mem_image.mp hA
      obtain ⟨B', hB', rfl⟩ := mem_image.mp hB
      change ((univ.filter (fun x : Fin n => x.val ∈ A')) ∩
        (univ.filter (fun x : Fin n => x.val ∈ B'))).card = t
      have hne' : A' ≠ B' := fun he => hne
        (congrArg (fun X : Finset ℕ => univ.filter (fun x : Fin n => x.val ∈ X)) he)
      have ht := hEq A' hA' B' hB' hne'
      rw [hψInter A' B' (hFam A' hA').1 (hFam B' hB').1]
      exact ht.symm
    obtain ⟨c, hc⟩ := h n k t _ hn hcardK hEqK
    refine ⟨fun A => c (univ.filter (fun x : Fin n => x.val ∈ A)), ?_⟩
    intro A hA B hB hne hfab
    have hsubA : A ⊆ range n := (hFam A hA).1
    have hsubB : B ⊆ range n := (hFam B hB).1
    have hne' : (univ.filter (fun x : Fin n => x.val ∈ A)) ≠
        (univ.filter (fun x : Fin n => x.val ∈ B)) :=
      fun he => hne (hψInj A B hsubA hsubB he)
    have hmemA : (univ.filter (fun x : Fin n => x.val ∈ A)) ∈
        K.image (fun A : Finset ℕ => univ.filter (fun x : Fin n => x.val ∈ A)) :=
      mem_image.mpr ⟨A, hA, rfl⟩
    have hmemB : (univ.filter (fun x : Fin n => x.val ∈ B)) ∈
        K.image (fun A : Finset ℕ => univ.filter (fun x : Fin n => x.val ∈ A)) :=
      mem_image.mpr ⟨B, hB, rfl⟩
    have hres := hc _ hmemA _ hmemB hne' hfab
    rw [hψInter A B hsubA hsubB] at hres
    exact hres.symm

end Sub.S2546s2
