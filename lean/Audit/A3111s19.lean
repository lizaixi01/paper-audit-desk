import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3111s19

def incidenceMatrix {n : ℕ} (G : SimpleGraph (Fin n))
    (edgeIndex : Fin n ≃ {p : Fin n × Fin n // p.1 < p.2 ∧ G.Adj p.1 p.2}) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun v j =>
    let p := (edgeIndex j).val
    if v = p.1 ∨ v = p.2 then 1 else 0

noncomputable def inducedEdgeCount {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) : ℕ :=
  Nat.card ({p : Fin n × Fin n // p.1 < p.2 ∧ p.1 ∈ C ∧ p.2 ∈ C ∧ G.Adj p.1 p.2})

def ConnectedOn {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C,
    Relation.ReflTransGen (fun x y => G.Adj x y ∧ x ∈ C ∧ y ∈ C) u v

def IsTreeComponent {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) : Prop :=
  (∃ v, v ∈ C) ∧
  (∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C) ∧
  ConnectedOn G C ∧
  inducedEdgeCount G C + 1 = C.card

def HasEdgeOutside {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) : Prop :=
  ∃ u v, G.Adj u v ∧ ¬ (u ∈ C ∧ v ∈ C)

def claim_1 : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n))
    (edgeIndex : Fin n ≃ {p : Fin n × Fin n // p.1 < p.2 ∧ H.Adj p.1 p.2}),
    (∃ C : Finset (Fin n), IsTreeComponent H C ∧ HasEdgeOutside H C) →
    Matrix.det (incidenceMatrix H edgeIndex) = 0

end Audit.A3111s19
