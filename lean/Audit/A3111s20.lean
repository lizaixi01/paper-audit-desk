import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3111s20

def Edge {n : ℕ} (G : SimpleGraph (Fin n)) : Type :=
  {p : Fin n × Fin n // p.1 < p.2 ∧ G.Adj p.1 p.2}

def edgeLeft {n : ℕ} {G : SimpleGraph (Fin n)} (e : Edge G) : Fin n :=
  e.1.1

def edgeRight {n : ℕ} {G : SimpleGraph (Fin n)} (e : Edge G) : Fin n :=
  e.1.2

def edgeIncident {n : ℕ} {G : SimpleGraph (Fin n)} (e : Edge G) (v : Fin n) : Prop :=
  v = edgeLeft e ∨ v = edgeRight e

noncomputable def incidenceMatrix {n m : ℕ} (G : SimpleGraph (Fin n))
    (edgeIndex : Fin m ≃ Edge G) : Matrix (Fin n) (Fin m) ℤ := by
  classical
  exact fun i j => if edgeIncident (edgeIndex j) i then (1 : ℤ) else 0

def Reach {n : ℕ} (H : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  Relation.ReflTransGen H.Adj u v

def componentVertices {n : ℕ} (H : SimpleGraph (Fin n)) (v : Fin n) : Set (Fin n) :=
  {w : Fin n | Reach H v w}

noncomputable def componentVertexCount {n : ℕ} (H : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  Nat.card ({w : Fin n // Reach H v w})

noncomputable def componentEdgeCount {n : ℕ} (H : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  Nat.card ({e : Edge H // Reach H v (edgeLeft e) ∧ Reach H v (edgeRight e)})

def IsTreeComponent {n : ℕ} (H : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  componentEdgeCount H v + 1 = componentVertexCount H v

def IsUnicyclicComponent {n : ℕ} (H : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  componentEdgeCount H v = componentVertexCount H v

def ComponentBipartite {n : ℕ} (H : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ∃ c : Fin n → Bool,
    ∀ u w : Fin n,
      Reach H v u → Reach H v w → H.Adj u w → c u ≠ c w

def IsEvenUnicyclicComponent {n : ℕ} (H : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  IsUnicyclicComponent H v ∧ ComponentBipartite H v

def IsOddUnicyclicComponent {n : ℕ} (H : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  IsUnicyclicComponent H v ∧ ¬ ComponentBipartite H v

noncomputable def numberOfComponents {n : ℕ} (H : SimpleGraph (Fin n)) : ℕ :=
  Nat.card ({C : Set (Fin n) // ∃ v : Fin n, C = componentVertices H v})

noncomputable def detOnColumns {n m : ℕ}
    (N : Matrix (Fin n) (Fin m) ℤ)
    (S : Finset (Fin m)) (hS : Fintype.card ↥S = n) : ℤ :=
  let e : ↥S ≃ Fin n := (Fintype.equivFin ↥S).trans (finCongr hS)
  Matrix.det (Matrix.of (fun a b : ↥S => N (e a) b.1))

def claim_1 : Prop :=
  ∀ (n m : ℕ), n ≤ m →
  ∀ (G : SimpleGraph (Fin n)) (edgeIndex : Fin m ≃ Edge G)
    (S : Finset (Fin m)) (hS : Fintype.card ↥S = n),
  ∀ (H : SimpleGraph (Fin n)),
    (∀ u v : Fin n, H.Adj u v → G.Adj u v) →
    (∀ j : Fin m, j ∈ S ↔ H.Adj (edgeLeft (edgeIndex j)) (edgeRight (edgeIndex j))) →
    let d : ℤ := detOnColumns (incidenceMatrix G edgeIndex) S hS;
    ((∃ v : Fin n, IsTreeComponent H v) ∧ d = 0) ∨
    (((∀ v : Fin n, IsUnicyclicComponent H v) ∧
      (∃ v : Fin n, IsEvenUnicyclicComponent H v)) ∧ d = 0) ∨
    (∃ k : ℕ,
      numberOfComponents H = k ∧
      (∀ v : Fin n, IsOddUnicyclicComponent H v) ∧
      (d = (2 : ℤ) ^ k ∨ d = -((2 : ℤ) ^ k)))

end Audit.A3111s20
