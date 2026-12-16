import Audit.A4849
import Audit.A4849s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4952

open Finset
open scoped Classical
open Audit.A4849 Audit.A4849s15

variable {V : Type} [Fintype V]

theorem blend_eq [d : DecidableEq V] (G : SimpleGraph V) [i : DecidableRel G.Adj] (a : ℝ) :
    blend G a = aMatrix G a := by
  cases (Subsingleton.elim (Classical.decEq V) d)
  cases (Subsingleton.elim (Classical.decRel G.Adj) i)
  rfl

theorem top_eq (M : Matrix V V ℝ) : largest M = lambdaMax M := rfl

theorem common : Audit.A4849.claim_15.{0} ↔ Audit.A4849s15.claim_1 := by
  constructor
  · intro h V f ne G c a p q x hx u
    rw [blend_eq,top_eq] at hx
    exact ⟨x u,fun v g => (h V f _ G _ a p q c u v g x hx.2).symm⟩
  · intro h V f d G i a p q c u v g x hx
    have : Nonempty V := ⟨u⟩
    by_cases k : x = 0
    · simp [k]
    have hx' : vectorFor (blend G a) (largest (blend G a)) x := by
      rw [blend_eq,top_eq]
      exact ⟨k,hx⟩
    obtain ⟨r,hr⟩ := h V G c a p q x hx' u
    exact (hr u ⟨SimpleGraph.Iso.refl,rfl⟩).trans (hr v g).symm

universe u

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {G : SimpleGraph X} {J : SimpleGraph Y} [DecidableRel G.Adj] [DecidableRel J.Adj]

theorem entries (e : G ≃g J) (a : ℝ) (i j : X) :
    aMatrix J a (e i) (e j) = aMatrix G a i j := by
  simp [aMatrix,SimpleGraph.degMatrix,Matrix.diagonal_apply,SimpleGraph.adjMatrix_apply,
    e.degree_eq,e.injective.eq_iff,e.map_rel_iff]

theorem multiply (e : G ≃g J) (a : ℝ) (x : Y → ℝ) (v : X) :
    (aMatrix G a).mulVec (x ∘ e) v = (aMatrix J a).mulVec x (e v) := by
  simp only [Matrix.mulVec,dotProduct,Function.comp_apply]
  rw [← e.toEquiv.sum_comp (fun j => aMatrix J a (e v) j * x j)]
  exact sum_congr rfl fun j _ => congrArg (· * x (e j)) (entries e a v j).symm

theorem transferVec (e : G ≃g J) {a t : ℝ} {x : Y → ℝ}
    (h : (aMatrix J a).mulVec x = t • x) :
    (aMatrix G a).mulVec (x ∘ e) = t • (x ∘ e) := by
  funext v
  rw [multiply,h]
  rfl

theorem pullSet (e : G ≃g J) (a : ℝ) : eigenSet (aMatrix J a) ⊆ eigenSet (aMatrix G a) := by
  rintro t ⟨x,k,b⟩
  refine ⟨x ∘ e,fun h => k ?_,transferVec e b⟩
  funext y
  obtain ⟨v,rfl⟩ := e.surjective y
  exact congrFun h v

theorem sameSpectrum (e : G ≃g J) (a : ℝ) :
    eigenSet (aMatrix G a) = eigenSet (aMatrix J a) :=
  Set.Subset.antisymm (pullSet e.symm a) (pullSet e a)

theorem sameTop (e : G ≃g J) (a : ℝ) :
    lambdaMaxG G a = lambdaMaxG J a := congrArg sSup (sameSpectrum e a)


def law (G : SimpleGraph X) [DecidableRel G.Adj] :=
  ∀ a : ℝ, 0 ≤ a → a ≤ 1 → G.Connected →
    ∀ u v : X, (∃ d : G ≃g G, d u = v) →
    ∀ x : X → ℝ, (aMatrix G a).mulVec x = lambdaMaxG G a • x → x u = x v

theorem relabel (e : G ≃g J) (old : law G) : law J := by
  rintro a p q c u v ⟨d,h⟩ x k
  obtain ⟨i,rfl⟩ := e.surjective u
  obtain ⟨j,rfl⟩ := e.surjective v
  have g : ∃ b : G ≃g G, b i = j :=
    ⟨(e.trans d).trans e.symm,show e.symm (d (e i)) = j by rw [h,e.symm_apply_apply]⟩
  apply old a p q (e.connected_iff.mpr c) i j g (x ∘ e)
  rw [sameTop e]
  exact transferVec e k


theorem solution : Audit.A4849.claim_15.{u} ↔ Audit.A4849s15.claim_1 := by
  rw [← common]
  constructor
  · intro h Z f d H i
    let e := SimpleGraph.Iso.comap (Equiv.ulift.{u} (α:=Z)) H
    exact relabel e (h _ _ _ _ _)
  · intro h Z f d H i
    let e := SimpleGraph.Iso.comap (Fintype.equivFin Z).symm H
    exact relabel e (h _ _ _ _ _)

end Sub.S4952
