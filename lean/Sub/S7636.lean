import Mathlib
import Audit.A6843

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7636

theorem prove_claim_13 : Audit.A6843.claim_13 := by
  intro p hp F hField hFintype hcard b H1 H2 hb hle
  classical
  let S : Finset (Fˣ × Fˣ) := Finset.univ.filter fun xy =>
    xy.1 ∈ H1 ∧ xy.2 ∈ H2 ∧
      (xy.1 : F) + b / (xy.1 : F) = (xy.2 : F) + ((xy.2 : F))⁻¹
  have hS : Nat.card {xy : Fˣ × Fˣ // xy.1 ∈ H1 ∧ xy.2 ∈ H2 ∧
      (xy.1 : F) + b / (xy.1 : F) = (xy.2 : F) + ((xy.2 : F))⁻¹} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let t : Finset Fˣ := Finset.univ.filter fun y => y ∈ H2
  have ht : t.card = Nat.card H2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hS, ← ht]
  apply Finset.card_le_mul_card_image_of_maps_to (f := Prod.snd) (t := t)
  · intro a ha
    have hPa : a.1 ∈ H1 ∧ a.2 ∈ H2 ∧
        (a.1 : F) + b / (a.1 : F) = (a.2 : F) + ((a.2 : F))⁻¹ := by
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using ha
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hPa.2.1
  · intro y hy
    change (S.filter fun a => a.2 = y).card ≤ 2
    let R : Finset Fˣ := Finset.univ.filter fun x =>
      (x : F) + b / (x : F) = (y : F) + ((y : F))⁻¹
    have hR : R.card ≤ 2 := by
      by_cases hne : R.Nonempty
      · obtain ⟨x1, hx1⟩ := hne
        have hx1' : (x1 : F) + b / (x1 : F) = (y : F) + ((y : F))⁻¹ := by
          simpa only [R, Finset.mem_filter, Finset.mem_univ, true_and] using hx1
        have quad : ∀ x : Fˣ, (x : F) + b / (x : F) = (y : F) + ((y : F))⁻¹ →
            (x : F) ^ 2 - ((y : F) + ((y : F))⁻¹) * (x : F) + b = 0 := by
          intro x hx
          have hx0 : (x : F) ≠ 0 := Units.ne_zero x
          have hmul : (x : F) * ((x : F) + b / (x : F)) =
              (x : F) * ((y : F) + ((y : F))⁻¹) := by rw [hx]
          rw [mul_add, mul_div_cancel₀ b hx0] at hmul
          linear_combination hmul
        have hx1q := quad x1 hx1'
        have hsub2 : ∀ x ∈ R, (x : F) = (x1 : F) ∨
            (x : F) = ((y : F) + ((y : F))⁻¹) - (x1 : F) := by
          intro x hx
          have hx' : (x : F) + b / (x : F) = (y : F) + ((y : F))⁻¹ := by
            simpa only [R, Finset.mem_filter, Finset.mem_univ, true_and] using hx
          have hxq := quad x hx'
          have hz : ((x : F) - (x1 : F)) *
              ((x : F) + (x1 : F) - ((y : F) + ((y : F))⁻¹)) = 0 := by
            linear_combination hxq - hx1q
          rcases mul_eq_zero.mp hz with h | h
          · left
            linear_combination h
          · right
            linear_combination h
        have himage : R.image (fun x : Fˣ => (x : F)) ⊆
            ({(x1 : F), ((y : F) + ((y : F))⁻¹) - (x1 : F)} : Finset F) := by
          intro z hz
          obtain ⟨x, hxR, rfl⟩ := Finset.mem_image.mp hz
          rcases hsub2 x hxR with h | h
          · simp [h]
          · simp [h]
        calc R.card = (R.image fun x : Fˣ => (x : F)).card :=
              (Finset.card_image_of_injOn (f := fun x : Fˣ => (x : F)) (s := R)
                (fun a _ c _ h => Units.ext h)).symm
          _ ≤ ({(x1 : F), ((y : F) + ((y : F))⁻¹) - (x1 : F)} : Finset F).card :=
              Finset.card_le_card himage
          _ ≤ 2 := Finset.card_le_two
      · have hR0 : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        rw [hR0]
        simp
    have hsub : (S.filter fun a => a.2 = y).image Prod.fst ⊆ R := by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      have ha' : a ∈ S ∧ a.2 = y := Finset.mem_filter.mp ha
      have hPa : a.1 ∈ H1 ∧ a.2 ∈ H2 ∧
          (a.1 : F) + b / (a.1 : F) = (a.2 : F) + ((a.2 : F))⁻¹ := by
        simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using ha'.1
      have hay : a.2 = y := ha'.2
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hay]
      exact hPa.2.2
    have hinj : Set.InjOn Prod.fst (↑(S.filter fun a => a.2 = y) : Set (Fˣ × Fˣ)) := by
      intro a ha c hc heq
      simp only [Finset.mem_coe, Finset.mem_filter] at ha hc
      have h1 : a.2 = y := ha.2
      have h2 : c.2 = y := hc.2
      exact Prod.ext heq (h1.trans h2.symm)
    calc (S.filter fun a => a.2 = y).card
        = ((S.filter fun a => a.2 = y).image Prod.fst).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ R.card := Finset.card_le_card hsub
      _ ≤ 2 := hR

end Sub.S7636
