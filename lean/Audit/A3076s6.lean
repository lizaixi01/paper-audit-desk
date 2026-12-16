import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s6

structure BHyp (V : Type) where
  edges : Finset (Finset V)
  rels : Finset (Finset V × Finset V)

structure BHyper where
  V : Type
  fintypeInst : Fintype V
  decEqInst : DecidableEq V
  data : BHyp V

def subHyper {V : Type} [Fintype V] [DecidableEq V] (M : BHyp V) (L : Finset V) :
    BHyp {v // v ∈ L} where
  edges := (M.edges.filter (· ⊆ L)).image
    (fun K => Finset.univ.filter (fun v => v.1 ∈ K))
  rels := (M.rels.filter (fun p => p.1 ⊆ L ∧ p.2 ⊆ L)).image
    (fun p => (Finset.univ.filter (fun v => v.1 ∈ p.1),
      Finset.univ.filter (fun v => v.1 ∈ p.2)))

def rHyper {V : Type} [Fintype V] [DecidableEq V] (M : BHyp V)
    (L X : Finset V) :
    BHyp (V ⊕ {v // v ∈ L ∧ v ∉ X}) :=
  let N := subHyper M L
  let τ1 : V → V ⊕ {v // v ∈ L ∧ v ∉ X} := fun v => Sum.inl v
  let τ2 : {v // v ∈ L} → V ⊕ {v // v ∈ L ∧ v ∉ X} :=
    fun v => if hv : v.1 ∈ X then Sum.inl v.1
      else Sum.inr ⟨v.1, v.2, hv⟩
  let secondEdges := (M.edges ×ˢ N.edges).filter
    (fun p => X ⊆ p.1 ∧
      ∀ v ∈ (Finset.univ : Finset {v // v ∈ L}), v.1 ∈ X → v ∈ p.2)
  { edges :=
      (M.edges.image (fun K => K.image τ1) ∪
        N.edges.image (fun K => K.image τ2)) ∪
      secondEdges.image (fun p => p.1.image τ1 ∪ p.2.image τ2)
    rels :=
      (M.rels.image (fun p => (p.1.image τ1, p.2.image τ1)) ∪
        N.rels.image (fun p => (p.1.image τ2, p.2.image τ2))) ∪
      secondEdges.image (fun p => (p.1.image τ1, p.2.image τ2)) }

def glueStep (M : BHyper) (L X : Finset M.V) (hX : X ⊆ L) : BHyper :=
  letI := M.fintypeInst
  letI := M.decEqInst
  { V := M.V ⊕ {v // v ∈ L ∧ v ∉ X}
    fintypeInst := inferInstance
    decEqInst := inferInstance
    data := rHyper M.data L X }

def trivialB : BHyper where
  V := Fin 2
  fintypeInst := inferInstance
  decEqInst := inferInstance
  data := { edges := {Finset.univ}, rels := ∅ }

inductive ReflComplex : BHyper → Prop where
  | trivial : ReflComplex trivialB
  | step {M : BHyper} (hM : ReflComplex M) (L X : Finset M.V)
      (hL : L ∈ M.data.edges) (hX : X ⊆ L) :
      ReflComplex (glueStep M L X hX)

def TwoReducible (M : BHyper) : Prop :=
  letI := M.fintypeInst
  letI := M.decEqInst
  ((Finset.univ : Finset M.V) ∈ M.data.edges) ∧
    ∀ T : Finset M.V, T ∈ M.data.edges → 2 < T.card →
      ∃ A1 : Finset M.V, A1 ∈ M.data.edges ∧
        ∃ A2 : Finset M.V, A2 ∈ M.data.edges ∧
          T = (A1 ∪ A2) ∧
          ((Nat.max A1.card A2.card : Nat) < T.card) ∧
          (A1, A2) ∈ M.data.rels

def claim_1 : Prop :=
  ∀ M : BHyper, ReflComplex M → TwoReducible M

end Audit.A3076s6
