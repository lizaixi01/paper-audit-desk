import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3111s9

def HasCycleOfLength {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  3 ≤ k ∧ ∃ v : ZMod k → Fin n,
    Function.Injective v ∧ ∀ i : ZMod k, G.Adj (v i) (v (i + 1))

def HasOddCycle {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ k : ℕ, Odd k ∧ HasCycleOfLength G k

def HasEvenCycle {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ k : ℕ, Even k ∧ HasCycleOfLength G k

def IsUnicyclic {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  G.Connected ∧ Nonempty (Fin n ≃ {e : Sym2 (Fin n) // e ∈ G.edgeSet})

def IsOddUnicyclic {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  IsUnicyclic G ∧ HasOddCycle G

def IsEvenUnicyclic {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  IsUnicyclic G ∧ HasEvenCycle G

def incidenceMatrix {n m : ℕ} (G : SimpleGraph (Fin n))
    (edgeLabel : Fin m ≃ {e : Sym2 (Fin n) // e ∈ G.edgeSet}) :
    Matrix (Fin n) (Fin m) ℤ :=
  fun i j => if (i : Fin n) ∈ (edgeLabel j).1 then (1 : ℤ) else 0

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n))
    (edgeLabel : Fin n ≃ {e : Sym2 (Fin n) // e ∈ G.edgeSet}),
    (IsOddUnicyclic G →
      Matrix.det (incidenceMatrix G edgeLabel) = 2 ∨
      Matrix.det (incidenceMatrix G edgeLabel) = -2) ∧
    (IsEvenUnicyclic G →
      Matrix.det (incidenceMatrix G edgeLabel) = 0)

end Audit.A3111s9
