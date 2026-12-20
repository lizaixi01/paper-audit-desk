import Mathlib
import Audit.A4123
import Audit.A4123s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4123s16

open Finset Audit.A4123

private theorem codeInter {n : ℕ} (A B : Finset ℕ) :
    codeX n (A ∩ B) = codeX n A ∩ codeX n B := by
  ext i
  simp only [codeX_mem,mem_inter]

private theorem decodeInterCard {n : ℕ} (A B : Finset (Fin n)) :
    (decodeX A ∩ decodeX B).card = (A ∩ B).card := by
  have he : codeX n (decodeX A ∩ decodeX B) = A ∩ B := by
    rw [codeInter,codeX_decodeX,codeX_decodeX]
  rw [← he,codeX_card (fun _ h => decodeX_sub A (mem_inter.mp h).1)]

private theorem decodeFamilyCard {n : ℕ} (A : Finset (Finset (Fin n))) :
    (A.image decodeX).card = A.card := by
  apply card_image_of_injective
  intro X Y h
  exact (codeX_decodeX X).symm.trans ((congrArg (codeX n) h).trans (codeX_decodeX Y))

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4123.claim_16 ↔ Audit.A4123s16.claim_1 := by
  unfold Audit.A4123.claim_16 Audit.A4123s16.claim_1
  constructor
  · intro h n k l q hn hk hl hq hnl he hc A B hA hB ha hb hcross
    have hfa : uniformFam n k (A.image decodeX) := by
      intro X hX
      obtain ⟨a,ha',rfl⟩ := mem_image.mp hX
      exact in_layer.mpr ⟨decodeX_sub a,(decodeX_card a).trans (ha a ha')⟩
    have hfb : uniformFam n l (B.image decodeX) := by
      intro X hX
      obtain ⟨b,hb',rfl⟩ := mem_image.mp hX
      exact in_layer.mpr ⟨decodeX_sub b,(decodeX_card b).trans (hb b hb')⟩
    have hna : (A.image decodeX).Nonempty := by
      obtain ⟨a,ha'⟩ := hA
      exact ⟨decodeX a,mem_image_of_mem _ ha'⟩
    have hnb : (B.image decodeX).Nonempty := by
      obtain ⟨b,hb'⟩ := hB
      exact ⟨decodeX b,mem_image_of_mem _ hb'⟩
    have hx : qCross5 q (A.image decodeX) (B.image decodeX) := by
      intro X hX Y hY
      obtain ⟨a,ha',rfl⟩ := mem_image.mp hX
      obtain ⟨b,hb',rfl⟩ := mem_image.mp hY
      rw [decodeInterCard]
      exact hcross a ha' b hb'
    have z := h n k l q hn hk hl hq hnl he hc _ _ hfa hfb hna hnb hx
    rw [decodeFamilyCard,decodeFamilyCard] at z
    exact z
  · intro h n k l q hn hk hl hq hnl he hc F G hf hg hF hG hx
    have hfa : ∀ A ∈ F.image (codeX n), A.card = k := by
      intro X hX
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hX
      exact (codeX_card (in_layer.mp (hf ha)).1).trans (in_layer.mp (hf ha)).2
    have hfb : ∀ B ∈ G.image (codeX n), B.card = l := by
      intro Y hY
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hY
      exact (codeX_card (in_layer.mp (hg hb)).1).trans (in_layer.mp (hg hb)).2
    have hna : (F.image (codeX n)).Nonempty := by
      obtain ⟨a,ha⟩ := hF
      exact ⟨codeX n a,mem_image_of_mem _ ha⟩
    have hnb : (G.image (codeX n)).Nonempty := by
      obtain ⟨b,hb⟩ := hG
      exact ⟨codeX n b,mem_image_of_mem _ hb⟩
    have hab : ∀ A ∈ F.image (codeX n), ∀ B ∈ G.image (codeX n), q ≤ (A ∩ B).card := by
      intro X hX Y hY
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hX
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hY
      rw [← codeInter, codeX_card (fun _ h => (in_layer.mp (hf ha)).1 (mem_inter.mp h).1)]
      exact hx a ha b hb
    have z := h n k l q hn hk hl hq hnl he hc _ _ hna hnb hfa hfb hab
    rw [codeFamily_card hf,codeFamily_card hg] at z
    exact z

end Sub.S4123s16
