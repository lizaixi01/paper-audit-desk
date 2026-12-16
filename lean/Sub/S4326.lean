import Audit.A3081
import Audit.A3081s27

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4326

open Audit.A3081 Audit.A3081s27 Finset

theorem same_shift (i j : ℕ) (F : Finset (Finset ℕ)) : shiftFam i j F = moveF i j F := by
  rw [move_image,shiftFam]
  exact image_congr (fun A _ => by rw [pickMove,move_formula]; rfl)

theorem same_model (n r : ℕ) : hFam n r = modelH n r := by
  ext A
  rw [modelH, mem_hilton,hFam,mem_insert,mem_filter,not_disjoint_iff_nonempty_inter]
  rfl

variable {n r z i j : ℕ} {X : Finset ℕ} {F : Finset (Finset ℕ)}

theorem mapped_mem (e : ℕ ≃ ℕ) (s : Finset ℕ) (x : ℕ) : e x ∈ s.image e ↔ x ∈ s := by
  simp only [mem_image, e.injective.eq_iff, exists_eq_right]

theorem image_layer (e : ℕ ≃ ℕ) (he : ∀ x, x ∈ initialN n ↔ e x ∈ initialN n) :
    X.image e ∈ layer (initialN n) r ↔ X ∈ layer (initialN n) r := by
  rw [in_layer,in_layer,card_image_of_injective _ e.injective, image_subset_iff]
  exact and_congr (by simp_rw [← he]; rfl) Iff.rfl

theorem image_hilton (e : ℕ ≃ ℕ) (he : ∀ x, x ∈ initialN n ↔ e x ∈ initialN n)
    (r z : ℕ) (X : Finset ℕ) :
    (hilton n r z X).image (image e) = hilton n r (e z) (X.image e) := by
  ext Y
  obtain ⟨B,rfl⟩ : ∃ B, B.image e = Y := ⟨Y.image e.symm, by simp [image_image]⟩
  rw [mem_image]
  simp only [(image_injective e.injective).eq_iff, exists_eq_right,mem_hilton,
    image_layer e he, mapped_mem, not_disjoint_iff_nonempty_inter,
    ← image_inter _ _ e.injective,image_nonempty]

theorem match_pair {Y : Finset ℕ} {w : ℕ} (hX : X ∈ layer (initialN n) r)
    (hY : Y ∈ layer (initialN n) r) (hz : z ∈ initialN n) (hw : w ∈ initialN n)
    (hzX : z ∉ X) (hwY : w ∉ Y) :
    ∃ e : ℕ ≃ ℕ, (∀ x, x ∈ initialN n ↔ e x ∈ initialN n) ∧ e z = w ∧ X.image e = Y := by
  obtain ⟨hx,hcx⟩ := in_layer.mp hX
  obtain ⟨hy,hcy⟩ := in_layer.mp hY
  let t : X ≃ Y := equivOfCardEq (hcx.trans hcy.symm)
  let f : X → initialN n := fun a => ⟨a.val,hx a.property⟩
  let g : X → initialN n := fun a => ⟨(t a).val,hy (t a).property⟩
  obtain ⟨s,hs⟩ := Equiv.Perm.exists_extending_pair f g
    (fun _ _ h => Subtype.ext (congrArg (fun b : ↥(initialN n) => b.val) h))
    (fun _ _ h => t.injective (Subtype.ext (congrArg (fun b : ↥(initialN n) => b.val) h)))
  let e := Equiv.Perm.ofSubtype (p := fun x => x ∈ initialN n) s
  have he (x : ℕ) : x ∈ initialN n ↔ e x ∈ initialN n := by
    by_cases h : x ∈ initialN n
    · exact ⟨fun _ => by
        rw [show e x = (s ⟨x,h⟩).val from Equiv.Perm.ofSubtype_apply_of_mem s h]
        exact (s ⟨x,h⟩).property, fun _ => h⟩
    · rw [show e x = x from Equiv.Perm.ofSubtype_apply_of_not_mem s h]
  have eX : X.image e = Y := by
    apply eq_of_subset_of_card_le
    · rw [image_subset_iff]
      intro x h
      have h1 := Equiv.Perm.ofSubtype_apply_coe s (f ⟨x,h⟩)
      rw [hs] at h1
      change e x = (t ⟨x,h⟩).val at h1
      rw [h1]
      exact (t ⟨x,h⟩).property
    · rw [card_image_of_injective _ e.injective,hcx,hcy]
  have en : e z ∉ Y := by rw [← eX,mapped_mem]; exact hzX
  refine ⟨e.trans (Equiv.swap (e z) w), fun x => (he x).trans
    (swap_initial ((he z).mp hz) hw).symm, Equiv.swap_apply_left _ _, ?_⟩
  rw [← eX]
  refine image_congr fun x hx' => Equiv.swap_apply_of_ne_of_ne ?_ ?_
  · exact fun h => en (h ▸ eX ▸ mem_image_of_mem e hx')
  · exact fun h => hwY (h ▸ eX ▸ mem_image_of_mem e hx')

theorem type_iso (hn : r+1 ≤ n) :
    ofTypeH n r F ↔ famIso n F (hFam n r) := by
  rw [same_model]
  constructor
  · rintro ⟨a,ha,B,hB,hz,rfl⟩
    obtain ⟨e,he,h1,h2⟩ := match_pair hB (c_layer hn) ha (in_initial.mpr (by omega))
      hz (c_no_one r)
    refine ⟨e,he,?_⟩
    rw [image_hilton e he,h1,h2]
    rfl
  · rintro ⟨e,he,hf⟩
    have hh (x) : x ∈ initialN n ↔ e.symm x ∈ initialN n := by
      change x ∈ intervalNs n ↔ e.symm x ∈ intervalNs n
      rw [he (e.symm x),e.apply_symm_apply]
    have ht := (image_layer e.symm hh).mpr (c_layer hn)
    refine ⟨e.symm 1,(hh 1).mp (in_initial.mpr (by omega)),(specialC r).image e.symm,
      ht,mt (mapped_mem _ _ _).mp (c_no_one r),?_⟩
    rw [← image_hilton e.symm hh]
    change F = (modelH n r).image (image e.symm)
    rw [hf,image_image]
    conv_lhs => rw [← image_id (s := F)]
    apply image_congr
    intro A _
    simp [Function.comp,image_image]

theorem uniform_preimage (hi : i ∈ initialN n) (h : ofTypeH n r (moveF i j F)) :
    uniformFam n r F := by
  obtain ⟨a,_,B,hB,_,he⟩ := h
  have hu : uniformFam n r (moveF i j F) := by
    rw [he]
    intro X hx
    rcases mem_hilton.mp hx with rfl | ⟨ht,_,_⟩
    · exact hB
    · exact ht
  intro X hx
  have hm : pickMove i j F X ∈ moveF i j F := by
    rw [move_image]
    exact mem_image_of_mem _ hx
  have hz := in_layer.mp (hu hm)
  unfold pickMove at hz
  split at hz
  · exact in_layer.mpr hz
  apply in_layer.mpr
  refine ⟨?_,(move_card i j X).symm.trans hz.2⟩
  intro t ht
  by_cases t0 : t = i
  · exact t0.symm ▸ hi
  apply hz.1
  rw [move_formula]
  split
  · exact mem_insert_of_mem (mem_erase.mpr ⟨t0,ht⟩)
  · exact ht

theorem solution : Audit.A3081.claim_27 ↔ Audit.A3081s27.claim_1 := by
  constructor
  · intro h n r hr hn i hi j hj G hG F hF
    subst G
    rw [same_shift] at hG
    have ht := (type_iso (n := n) (r := r) (F := moveF i j F) (by omega)).mpr hG
    exact (type_iso (by omega)).mp (h n r hr hn i hi j hj F (uniform_preimage hi ht) ht)
  · intro h n r hr hn i hi j hj F _ hf
    exact (type_iso (by omega)).mpr (h n r hr hn i hi j hj (moveF i j F)
      ((type_iso (by omega)).mp hf) F (same_shift i j F))

end Sub.S4326
