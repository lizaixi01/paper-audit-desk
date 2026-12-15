import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3748s31

def Supp {k : ℕ} {F : Type*} [Zero F] (v : Fin k → F) : Set (Fin k) :=
  {i | v i ≠ 0}

def Neighbors {k h : ℕ} (G : SimpleGraph (Fin k ⊕ Fin h))
    (J : Set (Fin h)) : Set (Fin k) :=
  {i | ∃ j ∈ J, G.Adj (Sum.inl i) (Sum.inr j)}

def RestrictedNeighbors {k h : ℕ} (G : SimpleGraph (Fin k ⊕ Fin h))
    (J : Set (Fin h)) (A : Set (Fin k)) : Set (Fin k) :=
  {i | i ∈ A ∧ ∃ j ∈ J, G.Adj (Sum.inl i) (Sum.inr j)}

def HasMatching {k h : ℕ} (G : SimpleGraph (Fin k ⊕ Fin h))
    (A : Set (Fin k)) (J : Set (Fin h)) : Prop :=
  ∃ f : A → J, Function.Injective f ∧
    ∀ i : A, G.Adj (Sum.inl i.1) (Sum.inr (f i).1)

def SupportsMatching {k h : ℕ} {F : Type*} [Zero F]
    (G : SimpleGraph (Fin k ⊕ Fin h)) (c : Fin h → Fin k → F) : Prop :=
  ∀ j, Supp (c j) = Neighbors G {j}

def GeneralPosition {k h : ℕ} {F : Type*} [Field F]
    (G : SimpleGraph (Fin k ⊕ Fin h)) (c : Fin h → Fin k → F) : Prop :=
  ∀ (A : Set (Fin k)) (J : Set (Fin h)), HasMatching G A J →
    LinearIndependent F (fun j : J => fun i : A => c j.1 i.1)

def SpannedSpace {k h : ℕ} {F : Type*} [Field F]
    (c : Fin h → Fin k → F) : Submodule F (Fin k → F) :=
  Submodule.span F (Set.range c)

def AdmissibleElimination {k h : ℕ} (G : SimpleGraph (Fin k ⊕ Fin h))
    (J : Set (Fin h)) (I : Set (Fin k)) : Prop :=
  ∀ A : Set (Fin k), A ⊆ I →
    (RestrictedNeighbors G J A).ncard > A.ncard

def claim_1 : Prop :=
  ∀ (k h : ℕ) (F : Type*) [Field F] [Fintype F]
    (G : SimpleGraph (Fin k ⊕ Fin h)) (c : Fin h → Fin k → F),
    Fintype.card F ≥ k + h →
    SupportsMatching G c →
    GeneralPosition G c →
    {S | ∃ v ∈ SpannedSpace c, Supp v = S} =
      {S | ∃ (J : Set (Fin h)) (I : Set (Fin k)),
        AdmissibleElimination G J I ∧ S = Neighbors G J \ I}

end Audit.A3748s31
