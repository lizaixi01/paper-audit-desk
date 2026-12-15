import Audit.A2974
import Audit.A2974s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4134

open Audit.A2974 Audit.A2974s10
open scoped Classical
open Finset

theorem same_deletion (F : Family) (i : ℕ) : deletedFamily F i = dropPoint F i := by
  simp only [deletedFamily,dropPoint,sdiff_singleton_eq_erase]

theorem interval_delete (m : ℕ) : (Icc 1 m).erase 1 = Icc 2 m := by
  ext i
  simp only [mem_erase,mem_Icc]
  omega

theorem relabel_point (S : Finset ℕ) (i : ℕ) (hi : i ∈ S) :
    ∃ e : Equiv.Perm ℕ, e i = 1 ∧ S.map e.toEmbedding = Icc 1 S.card := by
  let T := Icc 1 S.card
  have ht : T.card = S.card := by simp [T,Nat.card_Icc]
  have h1 : 1 ∈ T := mem_Icc.mpr ⟨le_rfl,card_pos.mpr ⟨i,hi⟩⟩
  let u : S ≃ T := equivOfCardEq ht.symm
  let e := u.trans (Equiv.swap (u ⟨i,hi⟩) ⟨1,h1⟩)
  let p := e.extendSubtype
  have hp (j : ℕ) (hj : j ∈ S) : p j = ↑(e ⟨j,hj⟩) :=
    Equiv.extendSubtype_apply_of_mem e j hj
  refine ⟨p,?_,?_⟩
  · rw [hp i hi]
    simp [e]
  · apply eq_of_subset_of_card_le _ (by rw [card_map];exact ht.le)
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hj
    change p x ∈ T
    rw [hp x hx]
    exact (e ⟨x,hx⟩).property

def renamed (F : Family) (e : Equiv.Perm ℕ) : Family :=
  F.image (Finset.map e.toEmbedding)

theorem rename_union (F : Family) (e : Equiv.Perm ℕ) : uc (renamed F e) ↔ uc F := by
  constructor
  · intro h A ha B hb
    have h' := h _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb)
    rw [← map_union] at h'
    obtain ⟨C,hc,eq⟩ := mem_image.mp h'
    rwa [← map_inj.mp eq]
  · intro h A ha B hb
    obtain ⟨U,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hb
    rw [← map_union]
    exact mem_image_of_mem _ (h _ hu _ hv)

theorem rename_ground (F : Family) (e : Equiv.Perm ℕ) :
    ground (renamed F e) = (ground F).map e.toEmbedding := by
  ext j
  rw [inGround,mem_map_equiv,inGround]
  constructor
  · rintro ⟨C,hc,hj⟩
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hc
    exact ⟨A,ha,mem_map_equiv.mp hj⟩
  · rintro ⟨C,hc,hj⟩
    exact ⟨_,mem_image_of_mem _ hc,mem_map_equiv.mpr hj⟩

theorem rename_drop (F : Family) (e : Equiv.Perm ℕ) (i : ℕ) :
    renamed (dropPoint F i) e = dropPoint (renamed F e) (e i) := by
  simp only [renamed,dropPoint,image_image,Function.comp_def,map_erase,Equiv.coe_toEmbedding]

theorem singleton_case (F : Family) (i : ℕ) (hi : i ∈ ground F)
    (hc : (ground F).card ≤ 1) :
    uc (dropPoint F i) ∧ ground (dropPoint F i) = (ground F).erase i := by
  have emp : ∀ A ∈ dropPoint F i, A = ∅ := by
    intro A ha
    obtain ⟨T,ht,rfl⟩ := mem_image.mp ha
    apply eq_empty_of_forall_notMem
    intro k hk
    obtain ⟨ne,mem⟩ := mem_erase.mp hk
    exact ne (card_le_one.mp hc _ (supported ht mem) _ hi)
  constructor
  · intro A ha B hb
    rw [emp B hb,union_empty]
    exact ha
  · ext x
    rw [inGround,mem_erase]
    constructor
    · rintro ⟨A,ha,hx⟩
      rw [emp A ha] at hx
      exact (notMem_empty x hx).elim
    · rintro ⟨h,hm⟩
      exact (h (card_le_one.mp hc _ hm _ hi)).elim

theorem solution : Audit.A2974.claim_10 ↔ Audit.A2974s10.claim_1 := by
  constructor
  · intro h m F hm _ hs hu
    change ground F = Icc 1 m at hs
    have h1 : 1 ∈ ground F := hs.symm ▸ mem_Icc.mpr ⟨le_rfl,by omega⟩
    rw [same_deletion]
    obtain ⟨huc,hg⟩ := h F 1 hu h1
    exact ⟨huc,hg.trans (by rw [hs,interval_delete])⟩
  · intro h F i hF hi
    by_cases hm : 2 ≤ (ground F).card
    · obtain ⟨e,he,heF⟩ := relabel_point _ i hi
      have eq := (rename_ground F e).trans heF
      have sub : ∀ A ∈ renamed F e, A ⊆ Icc 1 (ground F).card := by
        intro A hA
        rw [← eq]
        exact supported hA
      obtain ⟨hu,hg⟩ := h _ _ hm sub eq ((rename_union F e).mpr hF)
      rw [same_deletion,← he,← rename_drop] at hu hg
      refine ⟨(rename_union _ e).mp hu,map_inj (f:=e.toEmbedding) |>.mp ?_⟩
      rw [← rename_ground,map_erase,Equiv.coe_toEmbedding,he,heF,interval_delete]
      exact hg
    · exact singleton_case F i hi (by omega)

end Sub.S4134
