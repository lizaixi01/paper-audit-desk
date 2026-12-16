import Audit.A5082
import Audit.A5082s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5116

open Audit.A5082
open Audit.A5082s1 (faceSum)

private theorem goodTuple {n m : ℕ} (K : Audit.A5082.SimplicialComplex n)
    (v : Fin (m+1) → Fin n) :
    Finset.univ.image v ∈ K.simplicesOfDim m ↔
      Finset.univ.image v ∈ K.simplices ∧ Function.Injective v := by
  rw [SimplicialComplex.simplicesOfDim, Finset.mem_filter]
  have h : (Finset.univ.image v).card = m+1 ↔ Function.Injective v := by
    simpa using (Finset.card_image_iff (s := Finset.univ) (f := v))
  rw [h]

private theorem evalTwice {n k : ℕ} (K : Audit.A5082.SimplicialComplex n)
    (f : Cochain K k) (w : Fin (k+3) → Fin n)
    (hw : Finset.univ.image w ∈ K.simplicesOfDim (k+2)) :
    (coboundary K (k+1) (coboundary K k f)).val w =
      faceSum (faceSum f.val) w := by
  change coboundaryRaw K (k+1) (coboundaryRaw K k f.val) w = _
  rw [coboundaryRaw, if_pos hw]
  obtain ⟨hs, hi⟩ := (goodTuple K w).mp hw
  apply Finset.sum_congr rfl
  intro j _
  have hj : Finset.univ.image (w ∘ j.succAbove) ∈ K.simplicesOfDim (k+1) := by
    apply (goodTuple K _).mpr
    refine ⟨K.down_closed _ hs _ ?_ ?_, hi.comp Fin.succAbove_right_injective⟩
    · intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨j.succAbove a, Finset.mem_univ _, rfl⟩
    · exact Finset.univ_nonempty.image _
  rw [coboundaryRaw, if_pos hj]
  rfl

private def allFaces (n : ℕ) : Audit.A5082.SimplicialComplex n where
  simplices := Finset.univ
  down_closed := by intros; exact Finset.mem_univ _

theorem solution : Audit.A5082.claim_1 ↔ Audit.A5082s1.claim_1 := by
  classical
  constructor
  · intro h V _ K _ _ k f hz ha w hw _
    let A := allFaces (k+3)
    let g : Cochain A k := ⟨fun v => f (w ∘ v), by
      constructor
      · intro t σ
        change f ((w ∘ t) ∘ σ) = _
        rw [ha, zsmul_eq_mul]
      · intro t ht
        apply hz
        left
        intro hi
        apply ht
        exact (goodTuple A t).mpr ⟨Finset.mem_univ _, Function.Injective.of_comp hi⟩⟩
    have hid : Finset.univ.image (id : Fin (k+3) → Fin (k+3)) ∈ A.simplicesOfDim (k+2) :=
      (goodTuple A _).mpr ⟨Finset.mem_univ _, Function.injective_id⟩
    have hg : (coboundary A (k+1) (coboundary A k g)).val id = 0 :=
      congrArg (fun L : Cochain A k →ₗ[ℝ] Cochain A (k+2) => (L g).val id) (h _ A k)
    rw [evalTwice A g id hid] at hg
    exact hg
  · intro h n K k
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext w
    change (coboundary K (k+1) (coboundary K k f)).val w = 0
    by_cases hw : Finset.univ.image w ∈ K.simplicesOfDim (k+2)
    · rw [evalTwice K f w hw]
      apply h (Fin n) Set.univ (by simp) (by simp) k f.val _ _ w
        ((goodTuple K w).mp hw).2 (Set.mem_univ _)
      · intro v hv
        apply f.property.2
        intro hm
        exact hv.elim (fun hn => hn ((goodTuple K v).mp hm).2) (fun hn => hn (Set.mem_univ _))
      · intro v σ
        rw [zsmul_eq_mul]
        exact f.property.1 v σ
    · exact (coboundary K (k+1) (coboundary K k f)).property.2 w hw

end Sub.S5116
