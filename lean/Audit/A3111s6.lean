import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3111s6

open scoped BigOperators Classical

noncomputable def equivByCard {α β : Type} [Fintype α] [Fintype β]
    (h : Fintype.card α = Fintype.card β) : α ≃ β :=
  (Fintype.equivFin α).trans ((finCongr h).trans (Fintype.equivFin β).symm)

noncomputable def selectedDet {α β R : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommRing R]
    (M : Matrix α β R) (S : Finset β) : R :=
  if h : Fintype.card {x : β // x ∈ S} = Fintype.card α then
    let e : α ≃ {x : β // x ∈ S} := (equivByCard h).symm
    Matrix.det (fun (a c : α) => M a (e c).1)
  else
    0

def isIncident {n m : ℕ} (E : Fin m → Fin n × Fin n) (v : Fin n) (j : Fin m) : Prop :=
  (E j).1 = v ∨ (E j).2 = v

def isAdj {n m : ℕ} (E : Fin m → Fin n × Fin n) (u v : Fin n) : Prop :=
  u ≠ v ∧ ∃ j : Fin m, isIncident E u j ∧ isIncident E v j

def IsSimpleEdgeFamily (n m : ℕ) (E : Fin m → Fin n × Fin n) : Prop :=
  Function.Injective E ∧ ∀ j : Fin m, (E j).1 < (E j).2

noncomputable def incMat (n m : ℕ) (E : Fin m → Fin n × Fin n) :
    Matrix (Fin n) (Fin m) ℤ :=
  fun v j => if isIncident E v j then (1 : ℤ) else 0

noncomputable def degVal (n m : ℕ) (E : Fin m → Fin n × Fin n) (v : Fin n) : ℤ :=
  ∑ j : Fin m, if isIncident E v j then (1 : ℤ) else 0

noncomputable def degMat (n m : ℕ) (E : Fin m → Fin n × Fin n) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun u v => if u = v then degVal n m E u else 0

noncomputable def adjMat (n m : ℕ) (E : Fin m → Fin n × Fin n) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun u v => if isAdj E u v then (1 : ℤ) else 0

noncomputable def signlessQ (n m : ℕ) (E : Fin m → Fin n × Fin n) :
    Matrix (Fin n) (Fin n) ℤ :=
  degMat n m E + adjMat n m E

def rowDelete {n m : ℕ} {R : Type} (M : Matrix (Fin n) (Fin m) R) (i : Fin n) :
    Matrix {k : Fin n // k ≠ i} (Fin m) R :=
  fun k j => M k.1 j

def rowColDelete {n : ℕ} {R : Type} (M : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    Matrix {k : Fin n // k ≠ i} {l : Fin n // l ≠ i} R :=
  fun k l => M k.1 l.1

def claim_1 : Prop :=
  ∀ (n m : ℕ), 2 ≤ n → n - 1 ≤ m →
    ∀ (E : Fin m → Fin n × Fin n), IsSimpleEdgeFamily n m E →
      let N := incMat n m E;
      let Q := signlessQ n m E;
      (Q = N * N.transpose) ∧
      (∀ i : Fin n,
        rowColDelete Q i = rowDelete N i * (rowDelete N i).transpose) ∧
      (∀ i : Fin n,
        Matrix.det (rowColDelete Q i) =
            Matrix.det (rowDelete N i * (rowDelete N i).transpose) ∧
          Matrix.det (rowDelete N i * (rowDelete N i).transpose) =
            ∑ S : Finset (Fin m),
              if S.card = n - 1 then
                (selectedDet (rowDelete N i) S) ^ 2
              else
                0)

end Audit.A3111s6
