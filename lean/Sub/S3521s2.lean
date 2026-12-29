import Mathlib
import Audit.A3521
import Audit.A3521s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3521s2

open Finset Audit.A3521 Audit.A3521s2
variable {n k : ℕ}

private def pack (f : Fin n → Bool) : Finset ℕ :=
  (univ.filter fun i => f i = true).image fun i => i.val + 1

private def readBits (n : ℕ) (s : Finset ℕ) (i : Fin n) : Bool :=
  decide (i.val + 1 ∈ s)

private theorem coord (f : Fin n → Bool) (i : Fin n) :
    i.val + 1 ∈ pack f ↔ f i = true := by
  constructor
  · intro h
    obtain ⟨u, hu, he⟩ := mem_image.mp h
    have : u = i := Fin.ext (Nat.add_right_cancel he)
    subst u
    exact (mem_filter.mp hu).2
  · intro h
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i,h⟩, rfl⟩

private theorem interval (f : Fin n → Bool) : pack f ⊆ Icc 1 n := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact mem_Icc.mpr ⟨by omega, i.isLt⟩

private theorem left (f : Fin n → Bool) : readBits n (pack f) = f := by
  funext i
  simp [readBits, coord]

private theorem right {s : Finset ℕ} (h : s ⊆ Icc 1 n) : pack (readBits n s) = s := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact of_decide_eq_true (mem_filter.mp hi).2
  · intro hx
    obtain ⟨hl,hu⟩ := mem_Icc.mp (h hx)
    refine mem_image.mpr ⟨⟨x-1,by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp; omega⟩
    simpa [readBits, Nat.sub_add_cancel hl] using hx

private theorem injectivePack : Function.Injective (pack (n := n)) :=
  Function.LeftInverse.injective (g := readBits n) left

private theorem bitInter (a b u : Fin n → Bool) :
    pack a ∩ pack b = pack u ↔ ∀ i, (a i && b i) = u i := by
  constructor
  · intro h i
    rw [Bool.eq_iff_iff, Bool.and_eq_true]
    rw [← coord, ← coord, ← coord, ← mem_inter, h]
  · intro h
    have h1 : pack a ∩ pack b ⊆ Icc 1 n :=
      fun _ hx => interval a (mem_inter.mp hx).1
    rw [← right h1]
    congr 1
    funext i
    simp [readBits, coord, ← h i]

private theorem preserved (S : Finset (Fin n → Bool)) :
    SunflowerFreeBool k S ↔ IsKSunflowerFree k (S.image pack) := by
  constructor
  · rintro h ⟨F, hs, hc, core, hh⟩
    let e : Fin k ≃ F := (equivFinOfCardEq hc).symm
    have he (i : Fin k) : readBits n (e i).val ∈ S ∧ pack (readBits n (e i).val) = (e i).val := by
      obtain ⟨x,hx,hxe⟩ := mem_image.mp (hs (e i).property)
      rw [← hxe,left]
      exact ⟨hx,rfl⟩
    apply h (fun i => readBits n (e i).val) (fun i => (he i).1)
    · intro i j hij
      apply e.injective
      apply Subtype.ext
      rw [← (he i).2, ← (he j).2]
      exact congrArg pack hij
    · refine ⟨readBits n core, ?_⟩
      intro i j hij x
      have hc' := hh (e i).val (e i).property (e j).val (e j).property
        (fun h => hij (e.injective (Subtype.ext h)))
      simp [readBits, ← hc']
  · intro h t ht hi
    rintro ⟨u,hu⟩
    let w := fun i => pack (t i)
    have hw : Function.Injective w := injectivePack.comp hi
    apply h
    refine ⟨univ.image w, ?_, ?_, pack u, ?_⟩
    · intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact mem_image_of_mem pack (ht i)
    · rw [card_image_of_injective _ hw, card_univ, Fintype.card_fin]
    · intro A hA B hB hne
      obtain ⟨i,_,rfl⟩ := mem_image.mp hA
      obtain ⟨j,_,rfl⟩ := mem_image.mp hB
      exact (bitInter _ _ _).mpr (hu i j (fun he => hne (congrArg w he)))

theorem solution : Audit.A3521.claim_2 ↔ Audit.A3521s2.claim_1 := by
  constructor
  · intro h k hk
    obtain ⟨c,_,hc,ht⟩ := h k hk
    refine ⟨c,hc,?_⟩
    intro n S hs hf
    have he : (S.image (readBits n)).image pack = S := by
      rw [image_image]
      exact image_congr (g := id) (fun x hx => right (mem_powerset.mp (hs hx))) |>.trans image_id
    have hn : ((S.image (readBits n)).image pack).card = (S.image (readBits n)).card :=
      card_image_of_injective _ injectivePack
    rw [he] at hn
    rw [hn]
    exact ht n _ ((preserved _).mpr (by rw [he]; exact hf))
  · intro h k hk
    obtain ⟨c,hc,ht⟩ := h k hk
    have hf : IsKSunflowerFree k ∅ := by
      rintro ⟨F,hs,he,_⟩
      have hz := card_le_card hs
      simp only [he, card_empty] at hz
      omega
    have hp : 0 < c := by simpa using ht 1 ∅ (empty_subset _) hf
    refine ⟨c,hp,hc,?_⟩
    intro n S hs
    have hi : S.image pack ⊆ (Icc 1 n).powerset := by
      intro v hv
      obtain ⟨f,_,rfl⟩ := mem_image.mp hv
      exact mem_powerset.mpr (interval f)
    have hh := ht n _ hi ((preserved S).mp hs)
    rw [card_image_of_injective _ injectivePack] at hh
    exact hh

end Sub.S3521s2
