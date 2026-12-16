import Audit.A4849
import Audit.A4849s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5009

open Finset
open scoped Classical
open Audit.A4849 Audit.A4849s19

variable {V : Type} [Fintype V]

theorem blend_eq [d : DecidableEq V] (G : SimpleGraph V) [i : DecidableRel G.Adj] (a : ℝ) :
    blend G a = aMatrix G a := by
  cases (Subsingleton.elim (Classical.decEq V) d)
  cases (Subsingleton.elim (Classical.decRel G.Adj) i)
  rfl

theorem top_eq (M : Matrix V V ℝ) : largest M = lambdaMax M := rfl

theorem degree_eq [d : DecidableEq V] (G : SimpleGraph V) [i : DecidableRel G.Adj] (v : V) :
    deg G v = (G.degree v : ℝ) := by
  cases (Subsingleton.elim (Classical.decEq V) d)
  cases (Subsingleton.elim (Classical.decRel G.Adj) i)
  rfl

theorem edges [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (edgePairs G).Nonempty ↔ ∃ u v, G.Adj u v := by
  simp [edgePairs,Finset.Nonempty]

theorem images [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ) :
    (fun p : V × V => edgeTerm G a p.1 p.2) '' (edgePairs G : Set (V × V)) =
      {t : ℝ | ∃ u v, G.Adj u v ∧ t = a*deg G u + (1-a)*deg G v} := by
  ext t
  simp [Set.mem_image,edgePairs,degree_eq,edgeTerm,eq_comm]

theorem common : Audit.A4849.claim_19.{0} ↔ Audit.A4849s19.claim_1 := by
  constructor
  · intro h V f ne G g a p q
    have b := h V f _ G _ a p q ((edges G).mpr g)
    rw [sup'_eq_csSup_image,inf'_eq_csInf_image,images] at b
    dsimp only
    rw [blend_eq,top_eq]
    exact b
  · intro h V f d G i a p q e
    have g := (edges G).mp e
    have ne : Nonempty V := ⟨g.choose⟩
    have b := h V G g a p q
    dsimp only at b
    rw [blend_eq,top_eq] at b
    rw [sup'_eq_csSup_image,inf'_eq_csInf_image,images]
    exact b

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
  ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ b : (edgePairs G).Nonempty,
    lambdaMaxG G a ≤ (edgePairs G).sup' b (fun p => edgeTerm G a p.1 p.2) ∧
    (edgePairs G).inf' b (fun p => edgeTerm G a p.1 p.2) ≤ lambdaMaxG G a

omit [Fintype X] [DecidableEq X] [DecidableRel G.Adj] in
theorem sent (e : G ≃g J) {i j : X} (h : G.Adj i j) :
    (e i,e j) ∈ edgePairs J := by
  exact mem_filter.mpr ⟨mem_univ _,e.map_rel_iff.mpr h⟩

noncomputable def terms (G : SimpleGraph X) [DecidableRel G.Adj] (a : ℝ) :=
  (fun p : X × X => edgeTerm G a p.1 p.2) '' (edgePairs G : Set (X × X))

theorem sendTerms (e : G ≃g J) (a : ℝ) : terms G a ⊆ terms J a := by
  rintro _ ⟨⟨x,y⟩,h,rfl⟩
  refine ⟨(e x,e y),sent e (mem_filter.mp h).2,?_⟩
  simp [edgeTerm,e.degree_eq]

theorem relabel (e : G ≃g J) (old : law G) : law J := by
  intro a p q h
  obtain ⟨⟨x,y⟩,w⟩ := h
  have b := old a p q ⟨_,sent e.symm (mem_filter.mp w).2⟩
  have r : terms G a = terms J a := Set.Subset.antisymm (sendTerms e a) (sendTerms e.symm a)
  unfold terms at r
  erw [Finset.sup'_eq_csSup_image,Finset.inf'_eq_csInf_image,sameTop e,r] at b
  erw [Finset.sup'_eq_csSup_image,Finset.inf'_eq_csInf_image]
  exact b


theorem solution : Audit.A4849.claim_19.{u} ↔ Audit.A4849s19.claim_1 := by
  rw [← common]
  constructor
  · intro h Z f d H i
    let e := SimpleGraph.Iso.comap (Equiv.ulift.{u} (α:=Z)) H
    exact relabel e (h _ _ _ _ _)
  · intro h Z f d H i
    let e := SimpleGraph.Iso.comap (Fintype.equivFin Z).symm H
    exact relabel e (h _ _ _ _ _)

end Sub.S5009
