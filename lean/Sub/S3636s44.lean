import Mathlib
import Audit.A3636
import Audit.A3636s44

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s44

open Audit.A3636 Audit.A3636s44

def joins {V E : Type} (G : SignedGraph V E) (e : E) (x y : V) : Prop :=
  (G.left e = x ∧ G.right e = y) ∨ (G.left e = y ∧ G.right e = x)

theorem sameEdge {V E : Type} {G : SignedGraph V E} {e f : E} {x y : V}
    (he : joins G e x y) (hf : joins G f x y) : e = f := by
  apply G.simple
  rcases he with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases hf with ⟨c,d⟩ | ⟨c,d⟩ <;> simp [a,b,c,d]

theorem adjEdge {V E : Type} [Fintype E] (G : SignedGraph V E) (x y : V)
    (e : E) (he : joins G e x y) : adjacencyMatrix G x y = G.sign e := by
  classical
  unfold adjacencyMatrix adjacencyEntry
  rw [Fintype.sum_eq_single e]
  · exact ite_eq_left he
  · intro f hne
    exact ite_eq_right (fun hf => hne (sameEdge hf he))

theorem adjNone {V E : Type} [Fintype E] (G : SignedGraph V E) (x y : V)
    (h : ¬ ∃ e, joins G e x y) : adjacencyMatrix G x y = 0 := by
  classical
  unfold adjacencyMatrix adjacencyEntry
  apply Finset.sum_eq_zero
  intro e _
  exact ite_eq_right (fun he => h ⟨e,he⟩)

theorem encoded {V E : Type} [Fintype E] (G : SignedGraph V E) :
    sgGraph (adjacencyMatrix G) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x
    apply adjNone
    rintro ⟨e, ⟨a,b⟩ | ⟨a,b⟩⟩ <;> exact G.no_loop e (a.trans b.symm)
  · intro x y
    unfold adjacencyMatrix adjacencyEntry
    apply Finset.sum_congr rfl
    intro e _
    apply if_congr _ rfl rfl
    exact or_comm
  · intro x y
    by_cases h : ∃ e, joins G e x y
    · obtain ⟨e,he⟩ := h
      rw [adjEdge G x y e he]
      exact Or.inr (G.sign_value e)
    · exact Or.inl (adjNone G x y h)

theorem degreeEq {V E : Type} [Fintype V] [Fintype E] (G : SignedGraph V E) (x : V) :
    sgDeg (adjacencyMatrix G) x = vertexDegree G x := by
  classical
  have weight (y : V) : |adjacencyMatrix G x y| = ∑ e, if joins G e x y then (1 : ℝ) else 0 := by
    by_cases h : ∃ e, joins G e x y
    · obtain ⟨e,he⟩ := h
      rw [adjEdge G x y e he, Fintype.sum_eq_single e]
      · rw [ite_eq_left he]
        rcases G.sign_value e with a | a <;> simp [a]
      · intro f hne
        exact ite_eq_right (fun hf => hne (sameEdge hf he))
    · rw [adjNone G x y h, abs_zero]
      exact (Finset.sum_eq_zero (fun e _ => ite_eq_right (fun he => h ⟨e,he⟩))).symm
  unfold sgDeg vertexDegree
  simp_rw [weight]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have hn := G.no_loop e
  by_cases a : G.left e = x
  · have b : G.right e ≠ x := fun h => hn (a.trans h.symm)
    simp [joins, b, a]
  · by_cases b : G.right e = x
    · simp [joins, a, b]
    · simp [joins, a, b]

theorem lapEq {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : SignedGraph V E) :
    sgL (adjacencyMatrix G) = laplacianMatrix G := by
  ext i j
  by_cases h : i = j <;> simp [sgL, sgD, laplacianMatrix,
    adjacencyMatrix, h, degreeEq]

theorem psdEq {V : Type} [Fintype V] (M : Matrix V V ℝ) :
    M.PosSemidef ↔ IsPositiveSemidefinite M := by
  classical
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨h,k⟩
    constructor
    · intro x y
      simpa using congrArg (fun A : Matrix V V ℝ => A y x) h
    · intro x
      simpa [dotProduct, Matrix.mulVec] using k x
  · rintro ⟨h,k⟩
    constructor
    · change M.conjTranspose = M
      ext i j
      simpa using h j i
    · intro x
      simpa [dotProduct, Matrix.mulVec] using k x

theorem fromMatrix {V : Type} [Fintype V] (A : SgM V) (ha : sgGraph A) :
    ∃ (E : Type) (_ : Fintype E) (G : SignedGraph V E), adjacencyMatrix G = A := by
  classical
  let r := Fintype.equivFin V
  let E := {p : V × V // r p.1 < r p.2 ∧ A p.1 p.2 ≠ 0}
  let G : SignedGraph V E :=
    { left := fun e => e.val.1
      right := fun e => e.val.2
      no_loop := by
        intro e he
        exact (ne_of_lt e.property.1) (congrArg r he)
      simple := by
        intro e f hf
        rcases hf with ⟨a,b⟩ | ⟨a,b⟩
        · exact Subtype.ext (Prod.ext a b)
        · have lt := e.property.1
          rw [a,b] at lt
          exact (lt_asymm lt f.property.1).elim
      sign := fun e => A e.val.1 e.val.2
      sign_value := fun e => (ha.2.2 e.val.1 e.val.2).resolve_left e.property.2 }
  refine ⟨E, inferInstance, G, ?_⟩
  ext x y
  by_cases hx : A x y = 0
  · rw [hx]
    apply adjNone
    rintro ⟨e, ⟨a,b⟩ | ⟨a,b⟩⟩
    · change e.val.1 = x at a
      change e.val.2 = y at b
      exact e.property.2 (by rw [a,b,hx])
    · change e.val.1 = y at a
      change e.val.2 = x at b
      exact e.property.2 (by rw [a,b,ha.2.1 y x,hx])
  · have hne : r x ≠ r y := by
      intro he
      have eq := r.injective he
      exact hx (by rw [eq,ha.1])
    rcases lt_or_gt_of_ne hne with a|b
    · let e : E := ⟨(x,y),a,hx⟩
      exact adjEdge G x y e (Or.inl ⟨rfl,rfl⟩)
    · let e : E := ⟨(y,x),b,by rw [ha.2.1 y x]; exact hx⟩
      exact (adjEdge G x y e (Or.inr ⟨rfl,rfl⟩)).trans (ha.2.1 y x)

theorem solution : Audit.A3636.claim_44 ↔ Audit.A3636s44.claim_1 := by
  classical
  constructor
  · intro h V E _ _ G
    have hp := h V (adjacencyMatrix G) (encoded G)
    rw [lapEq] at hp
    exact (psdEq _).mp hp
  · intro h V _ _ A ha
    obtain ⟨E, iE, G, eq⟩ := fromMatrix A ha
    let _ : Fintype E := iE
    rw [← eq, lapEq]
    exact (psdEq _).mpr (h V E G)

end Sub.S3636s44
