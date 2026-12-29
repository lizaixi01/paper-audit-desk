import Mathlib
import Audit.A3636
import Audit.A3636s41

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s41

open Audit.A3636 Audit.A3636s41
open scoped Classical

private noncomputable def adj {V : Type} (G : SignedGraph V) : SgM V :=
  Matrix.of fun i j => (G.adjMatrix i j : ℝ)

private theorem valid {V : Type} (G : SignedGraph V) : sgGraph (adj G) := by
  refine ⟨fun i => ?_,fun i j => ?_,fun i j => ?_⟩
  · simp [adj,SignedGraph.adjMatrix]
  · let same (e : Sym2 V) : ℤ :=
      @dite ℤ (e ∈ G.base.edgeSet) (Classical.propDecidable _)
        (fun he => signToInt (G.sign ⟨e,he⟩)) (fun _ => 0)
    change (same s(i,j) : ℝ) = (same s(j,i) : ℝ)
    rw [Sym2.eq_swap]
  · simp only [adj,Matrix.of_apply,SignedGraph.adjMatrix,sgEntry,sgSign]
    split
    · rename_i h
      cases he : G.sign ⟨s(i,j),h⟩ <;> simp [signToInt]
    · simp

private theorem opposite {V : Type} (G : SignedGraph V) (i j : V) :
    (adj G i j = 0 ↔ adj G.negate i j = 0) ∧
    (adj G i j ≠ 0 → adj G.negate i j = -adj G i j) := by
  have edge (H : SignedGraph V) (h : s(i,j) ∈ H.base.edgeSet) :
      adj H i j = (signToInt (H.sign ⟨s(i,j),h⟩) : ℝ) := by
    simp only [adj,Matrix.of_apply,SignedGraph.adjMatrix,dif_pos h]
  have missing (H : SignedGraph V) (h : s(i,j) ∉ H.base.edgeSet) : adj H i j = 0 := by
    simp only [adj,Matrix.of_apply,SignedGraph.adjMatrix,dif_neg h,Int.cast_zero]
  by_cases h : s(i,j) ∈ G.base.edgeSet
  · rw [edge G h,edge G.negate h]
    simp only [SignedGraph.negate]
    cases he : G.sign ⟨s(i,j),h⟩ <;> norm_num [signToInt]
  · rw [missing G h, missing G.negate h]
    simp

private theorem specializeNegation (h : Audit.A3636s41.claim_1) (b : Bool) :
    (signToInt (!b) : ℝ) = -(signToInt b : ℝ) := by
  let G : SignedGraph Bool := ⟨⊤,fun _ => b⟩
  have he := congrArg (fun A : Matrix Bool Bool ℤ => (A false true : ℝ))
    (h Bool inferInstance G)
  simpa [G,SignedGraph.adjMatrix,SignedGraph.negate] using he

private noncomputable def color (a : ℝ) : Bool := decide (a = 1)

private theorem roundTrip {a : ℝ} (ha : sgEntry a) (hne : a ≠ 0) :
    (signToInt (color a) : ℝ) = a := by
  rcases ha with h|h|h
  · exact (hne h).elim
  · norm_num [color,h,signToInt]
  · norm_num [color,h,signToInt]

private theorem signChange {a b : ℝ} (ha : sgEntry a) (hne : a ≠ 0) (hb : b = -a) :
    color b = !(color a) := by
  rcases ha with h|h|h
  · exact (hne h).elim
  · norm_num [color,hb,h]
  · norm_num [color,hb,h]

theorem solution : Audit.A3636.claim_41 ↔ Audit.A3636s41.claim_1 := by
  constructor
  · intro h V _ G
    have he := h V (adj G) (adj G.negate) (valid G) (valid G.negate) (opposite G)
    ext i j
    have e := congrArg (fun M : SgM V => M i j) he
    simp only [Matrix.neg_apply,adj,Matrix.of_apply] at e ⊢
    exact_mod_cast e
  · intro h V A B ha hb he
    ext i j
    rw [Matrix.neg_apply]
    obtain ⟨hz,hs⟩ := he i j
    by_cases e : A i j = 0
    · simp [e,hz.mp e]
    · have h' := mt hz.mpr e
      have rep := signChange (ha.2.2 i j) e (hs e)
      calc
        B i j = (signToInt (color (B i j)) : ℝ) := (roundTrip (hb.2.2 i j) h').symm
        _ = (signToInt (!(color (A i j))) : ℝ) := by rw [rep]
        _ = -(signToInt (color (A i j)) : ℝ) := specializeNegation h _
        _ = -A i j := by rw [roundTrip (ha.2.2 i j) e]

end Sub.S3636s41
