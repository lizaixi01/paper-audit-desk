import Mathlib
import Audit.A3636
import Audit.A3636s59

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s59

open Finset Audit.A3636 Audit.A3636s59
variable {I : Type} {n : ℕ}

private def bits (e : I ≃ Fin n) (b : I → Bool) (i : Fin n) : ℕ :=
  if b (e.symm i) then 1 else 0

private theorem binj (e : I ≃ Fin n) : Function.Injective (bits e) := by
  intro b c he
  funext i
  have h := congrFun he (e i)
  simp only [bits,e.symm_apply_apply] at h
  cases hb : b i <;> cases hc : c i <;> simp_all

private theorem unit [DecidableEq I] (e : I ≃ Fin n) (i : I) : bits e (rdUnit i) = basisVector n (e i) := by
  funext j
  simp only [bits,rdUnit,decide_eq_true_eq,basisVector,Equiv.symm_apply_eq]

private theorem cart [DecidableEq I] [Fintype I] (e : I ≃ Fin n) : (rdCart I).image (bits e) = cartesianBasis n := by
  rw [rdCart,image_image,cartesianBasis]
  ext b
  simp only [mem_image,mem_univ,true_and,Function.comp_apply,unit]
  constructor
  · exact fun ⟨i,hi⟩ => ⟨e i,hi⟩
  · rintro ⟨j,hj⟩
    exact ⟨e.symm j,by simpa⟩

private theorem wt [Fintype I] (e : I ≃ Fin n) (b : I → Bool) : vectorWeight n (bits e b) = rdWeight b := by
  rw [vectorWeight,← e.sum_comp]
  simp only [bits,e.symm_apply_apply,sum_boole, Nat.cast_id,rdWeight]

private theorem base [Fintype I] (e : I ≃ Fin n) (B : Finset (I → Bool)) :
    rdBasis B ↔ isCvetBasis n (B.image (bits e)) := by
  constructor
  · intro h
    constructor
    · intro v hv
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
      constructor
      · intro i
        unfold bits
        split <;> simp
      · intro hz
        obtain ⟨i,hi⟩ := h.2 b hb
        have := hz (e i)
        simp [bits,hi] at this
    · intro j
      obtain ⟨b,hb,hi⟩ := h.1 (e.symm j)
      exact ⟨bits e b,mem_image_of_mem _ hb,by simp [bits,hi]⟩
  · intro h
    constructor
    · intro i
      obtain ⟨v,hv,hi⟩ := h.2 (e i)
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
      exact ⟨b,hb,by simpa [bits] using hi⟩
    · intro b hb
      have hn := (h.1 _ (mem_image_of_mem (bits e) hb)).2
      by_contra! hh
      exact hn fun i => by simp [bits,hh]

private theorem allbits (B : Finset (Fin n → ℕ)) (h : isCvetBasis n B) :
    ∃ C : Finset (Fin n → Bool), C.image (bits (Equiv.refl _)) = B := by
  let d := fun b : Fin n → ℕ => fun i => decide (b i = 1)
  refine ⟨B.image d,?_⟩
  rw [image_image]
  apply image_congr (g := fun b => b) ?_ |>.trans (by simp)
  intro b hb
  funext i
  rcases (h.1 b hb).1 i with he | he <;> simp [bits,d,he]

theorem solution : Audit.A3636.claim_59 ↔ Audit.A3636s59.claim_1 := by
  constructor
  · intro h m B hb hw
    obtain ⟨C,rfl⟩ := allbits B hb
    let e := Equiv.refl (Fin m)
    have he := (base e C).mpr hb
    by_cases hm : 0 < m
    · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
      have hl (b) (hbc : b ∈ C) : rdWeight b ≤ 1 := by
        rw [← wt e b]
        exact le_of_not_gt (fun hh => hw ⟨bits e b,mem_image_of_mem _ hbc,hh⟩)
      rw [(h _ C he).mp hl,cart]
    · obtain rfl := Nat.eq_zero_of_not_pos hm
      have hc : C = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro b hb'
        obtain ⟨i,_⟩ := he.2 _ hb'
        exact Fin.elim0 i
      simp [hc,cartesianBasis]
  · intro h J _ _ _ B hb
    let e := Fintype.equivFin J
    constructor
    · intro hw
      have he : ¬ ∃ v ∈ B.image (bits e), 1 < vectorWeight _ v := by
        rintro ⟨v,hv,hv'⟩
        obtain ⟨b,hb',rfl⟩ := mem_image.mp hv
        rw [wt] at hv'
        exact (hw b hb').not_gt hv'
      apply image_injective (binj e)
      rw [cart]
      exact h _ _ ((base e B).mp hb) he
    · rintro rfl b hb'
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb'
      have h₁ : univ.filter (fun i => rdUnit j i = true) = {j} := by
        ext k
        simp [rdUnit]
      exact le_of_eq (by rw [rdWeight,h₁,card_singleton])

end Sub.S3636s59
