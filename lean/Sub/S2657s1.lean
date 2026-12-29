import Mathlib
import Audit.A2657
import Audit.A2657s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2657s1

open Classical Finset

private noncomputable def number {α : Type} (S : Finset α) (a : α) : ℕ :=
  if h : a ∈ S then (S.equivFin ⟨a,h⟩).val else 0

private theorem numberInj {α : Type} (S : Finset α) :
    Set.InjOn (number S) (↑S : Set α) := by
  intro x hx y hy e
  have hx' : x ∈ S := hx
  have hy' : y ∈ S := hy
  simp only [number, dif_pos hx', dif_pos hy'] at e
  exact congrArg Subtype.val (S.equivFin.injective (Fin.ext e))

private theorem countImage {α β : Type} (S : Finset α) (f : α → β)
    (hf : Set.InjOn f ↑S) (p : β → Prop) (q : α → Prop)
    [DecidableEq β] [DecidablePred p] [DecidablePred q]
    (e : ∀ x ∈ S, p (f x) ↔ q x) :
    ((S.image f).filter p).card = (S.filter q).card := by
  rw [filter_image, filter_congr e]
  exact card_image_of_injOn (fun x hx y hy h => hf (mem_filter.mp hx).1 (mem_filter.mp hy).1 h)

private theorem realLabels {α β : Type} (P : Finset α) (L : Finset β) :
    ∃ (f : α → Fin 1 → ℝ) (g : β → Set (Fin 1 → ℝ)),
      Set.InjOn f ↑P ∧ Set.InjOn g ↑L ∧ ∀ x y, f x ∈ g y := by
  let f : α → Fin 1 → ℝ := fun x _ => number P x
  let g : β → Set (Fin 1 → ℝ) := fun y => {p | 0 ≤ p 0 ∨ p 0 = -((number L y : ℝ) + 1)}
  refine ⟨f,g,?_,?_,fun x y => Or.inl (Nat.cast_nonneg _)⟩
  · intro x hx y hy e
    apply numberInj P hx hy
    have h := congrFun e 0
    exact Nat.cast_injective (R := ℝ) h
  · intro x hx y hy e
    let z : Fin 1 → ℝ := fun _ => -((number L x : ℝ) + 1)
    have ex : z ∈ g x := Or.inr rfl
    have ey : z ∈ g y := e ▸ ex
    have hn : ¬0 ≤ z 0 := by
      dsimp [z]
      have h : 0 ≤ (number L x : ℝ) := Nat.cast_nonneg _
      linarith
    have eq : -((number L x : ℝ) + 1) = -((number L y : ℝ) + 1) := ey.resolve_left hn
    exact numberInj L hx hy (Nat.cast_injective (R := ℝ) (add_right_cancel (neg_injective eq)))

private theorem copyBound {α : Type} {P : Finset α} {p : α → Prop}
    {d e : DecidablePred p} {C : ℝ}
    (h : ((@Finset.filter α p d P).card : ℝ) ≤ C) :
    ((@Finset.filter α p e P).card : ℝ) ≤ C := by
  rwa [Subsingleton.elim e d]

private theorem boundEmpty {α : Type} {P : Finset α} {p : α → Prop}
    {d : DecidablePred p} {C : ℝ} (hc : 1 ≤ C) (h : ∀ x ∈ P, ¬p x) :
    ((@Finset.filter α p d P).card : ℝ) ≤ C := by
  have emp : @Finset.filter α p d P = ∅ := Finset.filter_eq_empty_iff.mpr h
  rw [emp]
  simpa using (show 0 ≤ C by linarith)

theorem solution : Audit.A2657.claim_1 ↔ Audit.A2657s1.claim_1 := by
  constructor
  · intro h α β P L I C hc hi hp hl
    obtain ⟨f,g,hf,hg,fg⟩ := realLabels P L
    let k : α × β → (Fin 1 → ℝ) × Set (Fin 1 → ℝ) := Prod.map f g
    have sub : ∀ z ∈ I, z.1 ∈ P ∧ z.2 ∈ L := fun _ hz => mem_product.mp (hi hz)
    have hk : Set.InjOn k ↑I := by
      intro z hz w hw e
      exact Prod.ext (hf (sub z hz).1 (sub w hw).1 (congrArg Prod.fst e))
        (hg (sub z hz).2 (sub w hw).2 (congrArg Prod.snd e))
    have mem : ∀ x ∈ P, ∀ y ∈ L, (f x,g y) ∈ I.image k ↔ (x,y) ∈ I := by
      intro x hx y hy
      constructor
      · intro a
        obtain ⟨z,hz,e⟩ := mem_image.mp a
        have ez : z = (x,y) := Prod.ext (hf (sub z hz).1 hx (congrArg Prod.fst e))
          (hg (sub z hz).2 hy (congrArg Prod.snd e))
        exact ez ▸ hz
      · exact fun a => mem_image.mpr ⟨(x,y),a,rfl⟩
    have geo := h 1 C hc (P.image f) (L.image g) (I.image k)
    have inside : ∀ z ∈ I.image k, z.1 ∈ P.image f ∧ z.2 ∈ L.image g ∧ z.1 ∈ z.2 := by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact ⟨mem_image_of_mem f (sub w hw).1,mem_image_of_mem g (sub w hw).2,fg _ _⟩
    have aux := geo inside
    have counted := aux (by
      intro s hs t ht ne
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
      rw [countImage P f hf _ (fun x => (x,y) ∈ I ∧ (x,z) ∈ I)
        (fun x hx => and_congr (mem x hx y hy) (mem x hx z hz))]
      by_cases hn : P.Nonempty
      · exact copyBound (hp hn.choose y z (fun e => ne (congrArg g e)))
      · rw [not_nonempty_iff_eq_empty.mp hn]
        simpa using (show 0 ≤ C by linarith)) (by
      intro s hs t ht ne
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
      obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
      rw [countImage L g hg _ (fun y => (x,y) ∈ I ∧ (w,y) ∈ I)
        (fun y hy => and_congr (mem x hx y hy) (mem w hw y hy))]
      by_cases hn : L.Nonempty
      · exact copyBound (hl x w hn.choose (fun e => ne (congrArg f e)))
      · rw [not_nonempty_iff_eq_empty.mp hn]
        simpa using (show 0 ≤ C by linarith))
    rw [card_image_of_injOn hk,card_image_of_injOn hf,card_image_of_injOn hg] at counted
    simpa only [Real.sqrt_eq_rpow] using counted
  · intro h d C hc P L I hi hp hl
    have sub : I ⊆ P.product L := by
      intro z hz
      exact mem_product.mpr ⟨(hi z hz).1,(hi z hz).2.1⟩
    have bound := h _ _ P L I C hc sub (by
      intro _ s t ne
      by_cases a : s ∈ L ∧ t ∈ L
      · exact copyBound (hp s a.1 t a.2 ne)
      · exact boundEmpty hc fun _ _ e => a ⟨(hi _ e.1).2.1,(hi _ e.2).2.1⟩) (by
      intro x y _ ne
      by_cases a : x ∈ P ∧ y ∈ P
      · exact copyBound (hl x a.1 y a.2 ne)
      · exact boundEmpty hc fun _ _ e => a ⟨(hi _ e.1).1,(hi _ e.2).1⟩)
    simpa only [Real.sqrt_eq_rpow] using bound

end Sub.S2657s1
