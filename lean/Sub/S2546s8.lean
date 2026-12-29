import Mathlib
import Audit.A2546
import Audit.A2546s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2546s8

open Audit.A2546 Audit.A2546s8 Finset

private theorem powIff (k : ℕ) : IsPrimePow k ↔ PrimePower k := by
  rw [isPrimePow_def]
  constructor
  · rintro ⟨p,n,h,u,rfl⟩
    exact ⟨p,n,Nat.prime_iff.mpr h,u,rfl⟩
  · rintro ⟨p,n,h,u,rfl⟩
    exact ⟨p,n,Nat.prime_iff.mp h,u,rfl⟩

private def edge {m : ℕ} (p : Fin m × Fin m) : Finset ℕ := {p.1.val,p.2.val}

private theorem inc {m : ℕ} {x y : Fin m} :
    (x,y) ∈ pairs m ↔ x.val < y.val := by
  simp [pairs]

private theorem inj {m : ℕ} : Set.InjOn (@edge m) (pairs m : Set (Fin m × Fin m)) := by
  rintro ⟨x,y⟩ h ⟨s,t⟩ a p
  have g := inc.mp h
  have j := inc.mp a
  have lx : x.val ∈ edge (s,t) := p ▸ (show x.val ∈ edge (x,y) by simp [edge])
  have ly : y.val ∈ edge (s,t) := p ▸ (show y.val ∈ edge (x,y) by simp [edge])
  simp only [edge,mem_insert,mem_singleton] at lx ly
  exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

private theorem ground (m : ℕ) :
    (pairs m).image edge = (range m).powersetCard 2 := by
  ext T
  rw [mem_powersetCard]
  constructor
  · rintro h
    obtain ⟨⟨x,y⟩,a,rfl⟩ := mem_image.mp h
    have b := inc.mp a
    refine ⟨?_, card_eq_two.mpr ⟨x.val,y.val,b.ne,rfl⟩⟩
    intro z hz
    simp only [edge,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact mem_range.mpr x.isLt
    · exact mem_range.mpr y.isLt
  · rintro ⟨sub,card⟩
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp card
    have a := mem_range.mp (sub (show x ∈ ({x,y} : Finset ℕ) by simp))
    have b := mem_range.mp (sub (show y ∈ ({x,y} : Finset ℕ) by simp))
    apply mem_image.mpr
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨(⟨x,a⟩,⟨y,b⟩),inc.mpr l,rfl⟩
    · exact ⟨(⟨y,b⟩,⟨x,a⟩),inc.mpr l,pair_comm _ _⟩

private def indices {m : ℕ} (A : Finset (Fin m)) := A.image Fin.val

private theorem hit {m : ℕ} (A : Finset (Fin m)) (x : Fin m) :
    x.val ∈ indices A ↔ x ∈ A := by
  constructor
  · intro h
    obtain ⟨y,hy,e⟩ := mem_image.mp h
    exact (Fin.ext e : y = x) ▸ hy
  · exact mem_image_of_mem _

private theorem indexSub {m : ℕ} (A : Finset (Fin m)) :
    indices A ⊆ range m := by
  intro x h
  obtain ⟨y,_,rfl⟩ := mem_image.mp h
  exact mem_range.mpr y.isLt

private theorem indexCard {m : ℕ} (A : Finset (Fin m)) :
    (indices A).card = A.card := card_image_of_injective _ Fin.val_injective

private theorem cuts (k : ℕ) (A : Finset (Fin (4*k))) :
    (cutSet (4*k) A Aᶜ).image edge = cut k (indices A) := by
  ext T
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,a,rfl⟩ := mem_image.mp h
    have f := (mem_filter.mp a).2
    simp only [mem_compl] at f
    apply mem_image.mpr
    rcases f with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact ⟨(x.val,y.val),mem_product.mpr ⟨(hit A x).mpr hx,mem_sdiff.mpr
        ⟨mem_range.mpr y.isLt, fun e => hy ((hit A y).mp e)⟩⟩,rfl⟩
    · exact ⟨(y.val,x.val),mem_product.mpr ⟨(hit A y).mpr hy,mem_sdiff.mpr
        ⟨mem_range.mpr x.isLt, fun e => hx ((hit A x).mp e)⟩⟩,pair_comm _ _⟩
  · intro h
    obtain ⟨⟨i,j⟩,a,rfl⟩ := mem_image.mp h
    obtain ⟨hi,hj⟩ := mem_product.mp a
    obtain ⟨hj1,hj2⟩ := mem_sdiff.mp hj
    let x : Fin (4*k) := ⟨i,mem_range.mp (indexSub A hi)⟩
    let y : Fin (4*k) := ⟨j,mem_range.mp hj1⟩
    have hx : x ∈ A := (hit A x).mp hi
    have hy : y ∈ Aᶜ := mem_compl.mpr (fun v => hj2 ((hit A y).mpr v))
    have ne : i ≠ j := by
      change i ∈ indices A at hi
      change j ∉ indices A at hj2
      intro e
      exact hj2 (e ▸ hi)
    apply mem_image.mpr
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨(x,y),mem_filter.mpr ⟨inc.mpr l,Or.inl ⟨hx,hy⟩⟩,rfl⟩
    · exact ⟨(y,x),mem_filter.mpr ⟨inc.mpr l,Or.inr ⟨hy,hx⟩⟩,pair_comm _ _⟩

private theorem cutCard (k : ℕ) (A : Finset (Fin (4*k))) :
    (cutSet (4*k) A Aᶜ).card = (cut k (indices A)).card := by
  rw [← cuts]
  symm
  apply card_image_of_injOn
  apply inj.mono
  intro x hx
  exact (mem_filter.mp hx).1

private theorem allIndices (m : ℕ) (T : Finset ℕ) (h : T ⊆ range m) :
    ∃ A : Finset (Fin m), indices A = T := by
  refine ⟨univ.filter (fun x : Fin m => x.val ∈ T),?_⟩
  ext x
  constructor
  · intro a
    obtain ⟨y,b,rfl⟩ := mem_image.mp a
    exact (mem_filter.mp b).2
  · intro a
    exact mem_image.mpr ⟨⟨x,mem_range.mp (h a)⟩,mem_filter.mpr ⟨mem_univ _,a⟩,rfl⟩

theorem solution : Audit.A2546.claim_8 ↔ Audit.A2546s8.claim_1 := by
  constructor
  · rintro h m k rfl p
    have base := h k ((powIff k).mpr p)
    have sizes (A : Finset (Fin (4*k))) (u : A.card = 2*k) :
        (cutSet (4*k) A Aᶜ).card = 4*k*(4*k)/4 := by
      rw [cutCard,← pow_two]
      exact (base (indices A) ⟨indexSub A,(indexCard A).trans u⟩).2.1
    refine ⟨?_,?_,sizes,?_,?_⟩
    · intro A B _ _ x hx
      exact (mem_filter.trans (and_iff_right hx))
    · have hs : side k (range (2*k)) := ⟨range_mono (by omega),card_range _⟩
      have a := (base (range (2*k)) hs).2.2
      rwa [← ground, card_image_of_injOn inj] at a
    · intro A hA
      exact mem_image.mpr ⟨A,mem_filter.mpr ⟨mem_univ _,hA⟩,rfl⟩
    · intro X x
      obtain ⟨A,a,rfl⟩ := mem_image.mp x
      exact ⟨sizes A (mem_filter.mp a).2,fun _ hx => (mem_filter.mp hx).1⟩
  · intro h k p T ht
    obtain ⟨A,rfl⟩ := allIndices _ T ht.1
    obtain ⟨_,a,b,_⟩ := h (4*k) k rfl ((powIff k).mp p)
    refine ⟨?_,?_,?_⟩
    · rw [← cuts,← ground]
      apply Finset.image_mono
      intro x hx
      exact (mem_filter.mp hx).1
    · rw [← cutCard,pow_two]
      exact b A ((indexCard A).symm.trans ht.2)
    · rw [← ground,card_image_of_injOn inj]
      exact a

end Sub.S2546s8
