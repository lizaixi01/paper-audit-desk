import Audit.A4849
import Audit.A4849s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4938

open Finset
open scoped Classical
open Audit.A4849 Audit.A4849s1

variable {V : Type} [Fintype V]

theorem blend_eq [d : DecidableEq V] (G : SimpleGraph V) [i : DecidableRel G.Adj] (a : ℝ) :
    blend G a = aMatrix G a := by
  cases (Subsingleton.elim (Classical.decEq V) d)
  cases (Subsingleton.elim (Classical.decRel G.Adj) i)
  rfl

theorem top_eq (M : Matrix V V ℝ) : largest M = lambdaMax M := rfl

theorem nonnull {x : V → ℝ} (h : unitLen x) : x ≠ 0 := by
  rintro rfl
  simp [unitLen] at h

theorem sameQuad (M : Matrix V V ℝ) (x : V → ℝ) : quadratic M x = qform M x := by
  simp only [quadratic,qform,dotProduct]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem vecEq {x : V → ℝ} (h : unitLen x) (M : Matrix V V ℝ) (t : ℝ) :
    vectorFor M t x ↔ M.mulVec x = t • x := and_iff_right (nonnull h)

def values (M : Matrix V V ℝ) : Set ℝ := {s | ∃ x, unitLen x ∧ quadratic M x = s}

theorem sameValues (M : Matrix V V ℝ) :
    values M = {s | ∃ x, IsUnitVec x ∧ s = qform M x} := by
  ext t
  simp [values,unitLen,IsUnitVec,sameQuad,eq_comm]

theorem attained [Nonempty V] (M : Matrix V V ℝ) :
    IsGreatest (values M) (sSup (values M)) ∧ IsLeast (values M) (sInf (values M)) := by
  have co : IsCompact {x : V → ℝ | unitLen x} := by
    refine (isCompact_Icc (a:=fun _ => (-1:ℝ)) (b:=fun _ => (1:ℝ))).of_isClosed_subset ?_ ?_
    · unfold unitLen
      exact isClosed_eq (by fun_prop) continuous_const
    · intro x (h : ∑ i, (x i)^2 = 1)
      have sq (i : V) : (x i)^2 ≤ 1 :=
        (single_le_sum (f:=fun i => (x i)^2) (fun j _ => sq_nonneg _) (mem_univ i)).trans h.le
      exact ⟨fun i => show -1 ≤ x i by nlinarith [sq i],
        fun i => show x i ≤ 1 by nlinarith [sq i]⟩
  have cont : Continuous (quadratic M) := by
    unfold quadratic Matrix.mulVec dotProduct
    fun_prop
  have ci : IsCompact (values M) := co.image cont
  obtain ⟨i⟩ := ‹Nonempty V›
  let x : V → ℝ := fun j => if j = i then 1 else 0
  have ne : (values M).Nonempty := ⟨_,x,by simp [unitLen,x,ite_pow],rfl⟩
  obtain ⟨u,hu⟩ := ci.exists_isGreatest ne
  obtain ⟨v,hv⟩ := ci.exists_isLeast ne
  rw [hu.csSup_eq,hv.csInf_eq]
  exact ⟨hu,hv⟩

theorem bottom_eq (M : Matrix V V ℝ) : smallest M = lambdaMin M := rfl

theorem common : Audit.A4849.claim_1.{0} ↔ Audit.A4849s1.claim_1 := by
  constructor
  · intro h V f ne G a p q
    obtain ⟨u,v,w⟩ := h V f _ G _ a p q
    rw [← sameValues] at u v
    dsimp only
    rw [blend_eq,top_eq,bottom_eq,← lambdaMaxG,← lambdaMinG]
    refine ⟨u.symm ▸ (attained _).1,v.symm ▸ (attained _).2,?_⟩
    intro x hx
    rw [sameQuad,vecEq hx,vecEq hx]
    exact w x hx
  · intro h V f d G i a p q
    rcases isEmpty_or_nonempty V with em|ne
    · have ev : eigenSet (aMatrix G a) = ∅ := by
        ext t
        simp [eigenSet,Subsingleton.elim (α:=V → ℝ) _ 0]
      have r : {s | ∃ x, IsUnitVec x ∧ s = qform (aMatrix G a) x} = ∅ := by
        ext t
        simp [IsUnitVec]
      rw [r,lambdaMaxG,lambdaMinG,lambdaMax,lambdaMin,ev]
      exact ⟨rfl,rfl,fun x hx => (nonnull hx (Subsingleton.elim x 0)).elim⟩
    have b := h V G a p q
    dsimp only at b
    rw [blend_eq,top_eq,bottom_eq] at b
    obtain ⟨u,v,w⟩ := b
    rw [← sameValues]
    refine ⟨u.csSup_eq.symm,v.csInf_eq.symm,fun x hx => ?_⟩
    have z := w x hx
    rw [sameQuad,vecEq hx,vecEq hx] at z
    exact z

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


omit [DecidableEq X] [DecidableEq Y] [DecidableRel G.Adj] [DecidableRel J.Adj] in
theorem pullUnit (e : G ≃g J) {x : Y → ℝ} (p : IsUnitVec x) :
    IsUnitVec (x ∘ e) := (e.toEquiv.sum_comp (fun j => (x j)^2)).trans p

theorem pullQ (e : G ≃g J) (a : ℝ) (x : Y → ℝ) :
    qform (aMatrix G a) (x ∘ e) = qform (aMatrix J a) x := by
  simp only [qform,dotProduct,Function.comp_apply,multiply]
  exact e.toEquiv.sum_comp (fun j => x j * (aMatrix J a).mulVec x j)

def rangeQ (G : SimpleGraph X) [DecidableRel G.Adj] (a : ℝ) :=
  {s | ∃ x, IsUnitVec x ∧ s = qform (aMatrix G a) x}

theorem pullQSet (e : G ≃g J) (a : ℝ) : rangeQ J a ⊆ rangeQ G a := by
  rintro _ ⟨x,k,rfl⟩
  exact ⟨x ∘ e,pullUnit e k,(pullQ e a x).symm⟩

theorem vecIff (e : G ≃g J) (a t : ℝ) (x : Y → ℝ) :
    (aMatrix G a).mulVec (x ∘ e) = t • (x ∘ e) ↔ (aMatrix J a).mulVec x = t • x := by
  refine ⟨fun p => ?_,transferVec e⟩
  funext y
  obtain ⟨i,rfl⟩ := e.surjective y
  rw [← multiply,p]
  rfl

def law (G : SimpleGraph X) [DecidableRel G.Adj] :=
  ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
    lambdaMaxG G a = sSup (rangeQ G a) ∧ lambdaMinG G a = sInf (rangeQ G a) ∧
    ∀ x, IsUnitVec x →
      (lambdaMaxG G a = qform (aMatrix G a) x ↔ (aMatrix G a).mulVec x = lambdaMaxG G a • x) ∧
      (lambdaMinG G a = qform (aMatrix G a) x ↔ (aMatrix G a).mulVec x = lambdaMinG G a • x)

theorem relabel (e : G ≃g J) (old : law G) : law J := by
  intro a p q
  have r : rangeQ G a = rangeQ J a := Set.Subset.antisymm (pullQSet e.symm a) (pullQSet e a)
  have m : lambdaMinG G a = lambdaMinG J a := congrArg sInf (sameSpectrum e a)
  obtain ⟨k,l,w⟩ := old a p q
  rw [sameTop e,r] at k
  rw [m,r] at l
  refine ⟨k,l,fun x hx => ?_⟩
  have g := w (x ∘ e) (pullUnit e hx)
  rw [sameTop e,m,pullQ,vecIff,vecIff] at g
  exact g


theorem solution : Audit.A4849.claim_1.{u} ↔ Audit.A4849s1.claim_1 := by
  rw [← common]
  constructor
  · intro h Z f d H i
    let e := SimpleGraph.Iso.comap (Equiv.ulift.{u} (α:=Z)) H
    exact relabel e (h _ _ _ _ _)
  · intro h Z f d H i
    let e := SimpleGraph.Iso.comap (Fintype.equivFin Z).symm H
    exact relabel e (h _ _ _ _ _)

end Sub.S4938
