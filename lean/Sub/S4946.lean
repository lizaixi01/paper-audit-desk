import Audit.A4849
import Audit.A4849s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4946

open Finset
open scoped Classical
open Audit.A4849 Audit.A4849s10

variable {V : Type} [Fintype V]

theorem blend_eq [d : DecidableEq V] (G : SimpleGraph V) [i : DecidableRel G.Adj] (a : ℝ) :
    blend G a = aMatrix G a := by
  cases (Subsingleton.elim (Classical.decEq V) d)
  cases (Subsingleton.elim (Classical.decRel G.Adj) i)
  rfl

theorem top_eq (M : Matrix V V ℝ) : largest M = lambdaMax M := rfl

theorem zero_top : lambdaMax (0 : Matrix V V ℝ) = 0 := by
  rcases isEmpty_or_nonempty V with h|h
  · have e : eigenSet (0 : Matrix V V ℝ) = ∅ := by
      ext t
      simp [eigenSet,Subsingleton.elim (α := V → ℝ) _ 0]
    rw [lambdaMax,e,Real.sSup_empty]
  · have e : eigenSet (0 : Matrix V V ℝ) = {0} := by
      ext t
      change (∃ x : V → ℝ, x ≠ 0 ∧ (0 : Matrix V V ℝ).mulVec x = t • x) ↔ t = 0
      constructor
      · rintro ⟨x,hx,hh⟩
        rw [Matrix.zero_mulVec] at hh
        exact (smul_eq_zero.mp hh.symm).resolve_right hx
      · rintro rfl
        exact ⟨1,one_ne_zero,by simp⟩
    rw [lambdaMax,e,csSup_singleton]

theorem no_edges [DecidableEq V] [Subsingleton V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ) :
    lambdaMaxG G a = 0 := by
  have e : aMatrix G a = 0 := by
    have z : G = ⊥ := SimpleGraph.maxDegree_eq_zero_iff.mp G.maxDegree_of_subsingleton
    subst G
    ext i j
    simp [aMatrix,SimpleGraph.degMatrix,SimpleGraph.adjMatrix_apply]
  rw [lambdaMaxG,e,zero_top]

theorem common : Audit.A4849.claim_10.{0} ↔ Audit.A4849s10.claim_1 := by
  constructor
  · intro h V f ne G a
    dsimp only
    rw [blend_eq,top_eq]
    obtain ⟨l,r⟩ := h V f _ G _ a
    exact ⟨fun p => l p.1 p.2,fun p => r p.1 p.2⟩
  · intro h V f d G i a
    cases (Subsingleton.elim (Classical.decRel G.Adj) i)
    rcases isEmpty_or_nonempty V with e|e
    · have b := h Unit ⊥ a
      dsimp only at b
      rw [blend_eq,top_eq,← lambdaMaxG,no_edges,SimpleGraph.maxDegree_of_subsingleton] at b
      rw [no_edges,SimpleGraph.maxDegree_of_subsingleton]
      exact ⟨fun p q => b.1 ⟨p,q⟩,fun p q => b.2 ⟨p,q⟩⟩
    · have b := h V G a
      dsimp only at b
      rw [blend_eq,top_eq] at b
      exact ⟨fun p q => b.1 ⟨p,q⟩,fun p q => b.2 ⟨p,q⟩⟩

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
  ∀ a : ℝ,
    (0 ≤ a → a ≤ 1/2 → a*((G.maxDegree:ℝ)+1) ≤ lambdaMaxG G a) ∧
    (1/2 ≤ a → a < 1 → a * (G.maxDegree:ℝ) + 1 - a ≤ lambdaMaxG G a)

theorem relabel (e : G ≃g J) (old : law G) : law J := by
  intro a
  rw [← e.maxDegree_eq,← sameTop e]
  exact old a


theorem solution : Audit.A4849.claim_10.{u} ↔ Audit.A4849s10.claim_1 := by
  rw [← common]
  constructor
  · intro h Z f d H i
    let e := SimpleGraph.Iso.comap (Equiv.ulift.{u} (α:=Z)) H
    exact relabel e (h _ _ _ _ _)
  · intro h Z f d H i
    let e := SimpleGraph.Iso.comap (Fintype.equivFin Z).symm H
    exact relabel e (h _ _ _ _ _)

end Sub.S4946
