import Mathlib
import Audit.A3465
import Audit.A3465s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3465s13

open Audit.A3465
open Audit.A3465s13

open SimpleGraph

theorem finDegree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    graphDegree G v = G.degree v := by
  change Nat.card (G.neighborSet v) = G.degree v
  rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree v]

theorem shortList {n : ℕ} {G : SimpleGraph (Fin n)} {a : Fin n} {p : G.Walk a a}
    (cycle : p.IsCycle) (hl : 3 ≤ p.length) (hu : p.length ≤ 4) : girthAtMostFour G := by
  have distinct (i j : ℕ) (hi : i < p.length) (hj : j < p.length) (hij : i ≠ j) :
      p.getVert i ≠ p.getVert j := by
    intro eq
    exact hij (cycle.getVert_injOn' (by simp only [Set.mem_setOf_eq]; omega)
      (by simp only [Set.mem_setOf_eq]; omega) eq)
  have e0 := p.adj_getVert_succ (i := 0) (by omega)
  have e1 := p.adj_getVert_succ (i := 1) (by omega)
  have e2 := p.adj_getVert_succ (i := 2) (by omega)
  have close : p.getVert p.length = p.getVert 0 := by simp
  by_cases h : p.length = 3
  · rw [h] at close
    refine Or.inl ⟨p.getVert 0,p.getVert 1,p.getVert 2,e0.ne,e1.ne,?_,e0,e1,?_⟩
    · exact distinct 2 0 (by omega) (by omega) (by decide)
    · rw [← close]
      exact e2
  · have e3 := p.adj_getVert_succ (i := 3) (by omega)
    rw [show p.length = 4 by omega] at close
    refine Or.inr ⟨p.getVert 0,p.getVert 1,p.getVert 2,p.getVert 3,
        e0.ne,?_,?_,e1.ne,?_,e2.ne,e0,e1,e2,?_⟩
    · exact distinct 0 2 (by omega) (by omega) (by decide)
    · exact distinct 0 3 (by omega) (by omega) (by decide)
    · exact distinct 1 3 (by omega) (by omega) (by decide)
    · rw [← close]
      exact e3

theorem degOnFin {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (e : Fin n ≃ V) (v : Fin n) :
    graphDegree (G.comap e) v = G.degree (e v) := by
  classical
  let f : {i : Fin n // (G.comap e).Adj v i} ≃ G.neighborSet (e v) :=
    { toFun := fun x => ⟨e x.val, x.property⟩
      invFun := fun x => ⟨e.symm x.val, by
        change G.Adj (e v) (e (e.symm x.val))
        rw [e.apply_symm_apply]
        exact x.property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply _) }
  unfold graphDegree
  rw [Nat.card_congr f, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]

theorem solution : Audit.A3465.claim_13 ↔ Audit.A3465s13.claim_1 := by
  classical
  constructor
  · intro h n G c hc hn hm
    have hpos : 0 < (n : ℝ) := lt_trans (by positivity : (0:ℝ) < (c^2)⁻¹) hn
    have hp : 0 < n := by exact_mod_cast hpos
    letI : Nonempty (Fin n) := ⟨⟨0,hp⟩⟩
    obtain ⟨v,hv⟩ := G.exists_minimal_degree_vertex
    have hd : c * (Fintype.card (Fin n) : ℝ) ≤ (G.minDegree : ℝ) := by
      rw [Fintype.card_fin,hv,← finDegree]
      exact hm v
    obtain ⟨m,hl,hu,a,p,hp,he⟩ := h (Fin n) G c hc hd (by simpa only [Fintype.card_fin, inv_pow] using hn)
    exact shortList hp (by omega) (by omega)
  · intro h V iV dV G dG c hc hm hn
    let e := (Fintype.equivFin V).symm
    have bound : minDegreeAtLeast (G.comap e) c := by
      intro v
      rw [degOnFin]
      exact hm.trans (by exact_mod_cast G.minDegree_le_degree (e v))
    have ht := h (Fintype.card V) (G.comap e) c hc (by simpa only [inv_pow] using hn) bound
    rcases ht with ⟨a,b,d,hab,hbd,hda,x,y,z⟩ | ⟨a,b,d,f,hab,had,haf,hbd,hbf,hdf,x,y,z,w⟩
    · refine ⟨3,by decide,by decide,e a,Walk.cons (show G.Adj (e a) (e b) from x)
        (.cons (show G.Adj (e b) (e d) from y) (.cons (show G.Adj (e d) (e a) from z) .nil)),?_,rfl⟩
      rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
      simp [Ne.symm hab,hbd,hda]
    · refine ⟨4,by decide,by decide,e a,Walk.cons (show G.Adj (e a) (e b) from x)
        (.cons (show G.Adj (e b) (e d) from y) (.cons (show G.Adj (e d) (e f) from z)
        (.cons (show G.Adj (e f) (e a) from w) .nil))),?_,rfl⟩
      rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
      simp [Ne.symm hab, Ne.symm had,Ne.symm haf,hbd,hbf,hdf]

end Sub.S3465s13
