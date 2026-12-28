import Mathlib
import Audit.A3500
import Audit.A3500s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3500s9

theorem solution : Audit.A3500.claim_9 ↔ Audit.A3500s9.claim_1 := by
  classical
  let E (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Fin 2) :=
    Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm
  have bit (b : Bool) : finTwoEquiv.symm (!b) =
      Audit.A3500s9.flipBit (finTwoEquiv.symm b) := by cases b <;> decide
  have flip (n) (x : Fin n → Bool) (i : Fin n) :
      E n (Audit.A3500.flipAt x i) = Audit.A3500s9.flipAt (E n x) i := by
    funext j
    change finTwoEquiv.symm (if j = i then !(x j) else x j) =
      if j = i then Audit.A3500s9.flipBit (finTwoEquiv.symm (x i)) else finTwoEquiv.symm (x j)
    by_cases h : j = i
    · subst j; simp [bit]
    · simp [h]
  have bridge (n) (S : Finset (Fin n → Bool)) (V : Set (Fin n → Fin 2))
      (mem : ∀ x, E n x ∈ V ↔ x ∈ S) :
      (∀ i, i ∈ Audit.A3500s9.coordD V ↔ i ∈ Audit.A3500.coordDiff S) ∧
      (∀ x, E n x ∈ Audit.A3500s9.cubeHull V ↔ x ∈ Audit.A3500.cubeOf S) := by
    have diff (i) : i ∈ Audit.A3500s9.coordD V ↔ i ∈ Audit.A3500.coordDiff S := by
      rw [Audit.A3500.coordDiff, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
      constructor
      · rintro ⟨u,hu,w,hw,h⟩
        obtain ⟨x,rfl⟩ := (E n).surjective u
        obtain ⟨y,rfl⟩ := (E n).surjective w
        exact ⟨x,(mem x).mp hu,y,(mem y).mp hw,fun he => h (congrArg finTwoEquiv.symm he)⟩
      · rintro ⟨x,hx,y,hy,h⟩
        exact ⟨E n x,(mem x).mpr hx,E n y,(mem y).mpr hy,finTwoEquiv.symm.injective.ne h⟩
    refine ⟨diff,fun x => ?_⟩
    rw [Audit.A3500.cubeOf, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    constructor
    · intro h y hy j hj
      exact finTwoEquiv.symm.injective (h (E n y) ((mem y).mpr hy) j (mt (diff j).mp hj))
    · intro h w hw j hj
      obtain ⟨y,rfl⟩ := (E n).surjective w
      exact congrArg finTwoEquiv.symm (h y ((mem y).mp hw) j (mt (diff j).mpr hj))
  constructor
  · intro H n V v i hv hi
    let S := Finset.univ.filter (fun x => E n x ∈ V)
    have m : ∀ x, E n x ∈ V ↔ x ∈ S := by simp [S]
    obtain ⟨x,rfl⟩ := (E n).surjective v
    obtain ⟨hd,hc⟩ := bridge n S V m
    have hx : x ∈ Audit.A3500.cubeOf S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro y hy j hj
      by_contra h
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,(m x).mp hv,y,hy,h⟩)
    refine ⟨?_, ?_, fun j h => by simp [Audit.A3500s9.flipAt,h]⟩
    · rw [← flip]
      exact (hc _).mpr (H S x i hx ((hd i).mp hi))
    · have hn : ∀ b, Audit.A3500s9.flipBit b ≠ b := by decide
      rw [Audit.A3500s9.flipAt,if_pos rfl]
      exact hn (E n x i)
  · intro H n S x i hx hi
    let T := insert x S
    let V : Set (Fin n → Fin 2) := {v | (E n).symm v ∈ T}
    obtain ⟨hd,hc⟩ := bridge n T V (by simp [V])
    have ht : i ∈ Audit.A3500.coordDiff T := by
      obtain ⟨a,ha,b,hb,h⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,Finset.mem_insert_of_mem ha,b,Finset.mem_insert_of_mem hb,h⟩
    have hv : E n x ∈ V := by simp [V,T]
    have hm := (H n V (E n x) i hv ((hd i).mpr ht)).1
    rw [← flip] at hm
    have hf := (Finset.mem_filter.mp ((hc _).mp hm)).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro u hu j hj
    apply hf u (Finset.mem_insert_of_mem hu) j
    have fixed : ∀ y ∈ T, y j = x j := by
      intro y hy
      rcases Finset.mem_insert.mp hy with h|h
      · rw [h]
      · exact ((Finset.mem_filter.mp hx).2 y h j hj).symm
    intro h
    obtain ⟨a,ha,b,hb,hne⟩ := (Finset.mem_filter.mp h).2
    exact hne ((fixed a ha).trans (fixed b hb).symm)

end Sub.S3500s9
