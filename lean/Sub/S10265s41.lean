import Mathlib
import Audit.A10265
import Audit.A10265s41

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s41

open Audit.A10265 Audit.A10265s41 Matrix

private theorem both41 {n : ℕ} (A : Design n n) (h : OrthogonalMatrix n A) : ort A :=
  ⟨h,mul_eq_one_comm.mp h⟩

private theorem norm41 {n : ℕ} {A : Design n n} (h : ort A) (x : Col n) :
    mag (A *ᵥ x) = mag x := by
  have dot (u : Col n) : mag u = dotProduct u u := by simp [mag,dotProduct,sq]
  rw [dot,dot,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec,h.1,Matrix.one_mulVec]

private theorem same41 (n : ℕ) (A : Design n n) :
    AllSingularValuesOne n A ↔ allOne A := by
  constructor
  · intro h t ht x hx e
    apply h t
    exact ⟨ht,x,hx,by rw [← mulVec_mulVec];exact e⟩
  · rintro h t ⟨ht,x,hx,e⟩
    exact h t ht x hx (by rw [mulVec_mulVec];exact e)

theorem solution : Audit.A10265.claim_41 ↔ Audit.A10265s41.claim_1 := by
  constructor
  · intro h d _ n _ W hw
    have hb : ∀ A ∈ (List.ofFn W).reverse, ort A := by
      intro A ha
      rw [List.mem_reverse,List.mem_ofFn] at ha
      obtain ⟨i,rfl⟩ := ha
      exact both41 _ (hw i)
    obtain ⟨u,v,_⟩ := h n _ hb
    exact ⟨u.1,(same41 n _).mpr v⟩
  · intro h n L hL
    by_cases hn : 0 < n
    · have hw : ∀ i, OrthogonalMatrix n (L.reverse.get i) := by
        intro i
        exact (hL _ (List.mem_reverse.mp (List.get_mem _ i))).1
      have a := h (L.reverse.length + 1) (by omega) n hn L.reverse.get hw
      change OrthogonalMatrix n (List.ofFn L.reverse.get).reverse.prod ∧
        AllSingularValuesOne n (List.ofFn L.reverse.get).reverse.prod at a
      rw [List.ofFn_get,List.reverse_reverse] at a
      have o := both41 _ a.1
      exact ⟨o,(same41 _ _).mp a.2,fun x =>
        ⟨norm41 o x,norm41 (by rw [ort,transpose_transpose]; exact ⟨o.2,o.1⟩) x⟩⟩
    · obtain rfl : n = 0 := by omega
      have z (x : Col 0) : x = 0 := Subsingleton.elim _ _
      refine ⟨⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩,?_,?_⟩
      · intro t _ x hx
        exact (hx (z x)).elim
      · intro x
        simp [z x]

end Sub.S10265s41
