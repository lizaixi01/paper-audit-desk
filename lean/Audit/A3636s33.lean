import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s33

structure FinGraph (n : ℕ) where
  adj : Fin n → Fin n → Bool
  symm : ∀ i j : Fin n, adj i j = adj j i
  loopless : ∀ i : Fin n, adj i i = false

abbrev FinGraph.edgeType {n : ℕ} (G : FinGraph n) : Type :=
  {p : Fin n × Fin n // p.1.val < p.2.val ∧ G.adj p.1 p.2 = true}

def FinGraph.degree {n : ℕ} (G : FinGraph n) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => G.adj i j = true)).card

noncomputable def FinGraph.adjMatrix {n : ℕ} (G : FinGraph n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if G.adj i j = true then (1 : ℝ) else 0

noncomputable def FinGraph.degreeMatrix {n : ℕ} (G : FinGraph n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i : Fin n => (G.degree i : ℝ))

noncomputable def FinGraph.laplacian {n : ℕ} (G : FinGraph n) :
    Matrix (Fin n) (Fin n) ℝ :=
  G.degreeMatrix - G.adjMatrix

def FinGraph.edgeCount {n : ℕ} (G : FinGraph n) : ℕ :=
  Fintype.card (G.edgeType)

noncomputable def FinGraph.incidence {n : ℕ} (G : FinGraph n) :
    Matrix (Fin n) (G.edgeType) ℝ :=
  fun v e =>
    if v = e.val.1 then (1 : ℝ)
    else if v = e.val.2 then (-1 : ℝ)
    else 0

noncomputable def FinGraph.lineAdjacency {n : ℕ} (G : FinGraph n) :
    Matrix (G.edgeType) (G.edgeType) ℝ :=
  Matrix.diagonal (fun _ : G.edgeType => (2 : ℝ)) -
    (G.incidence).transpose * G.incidence

def FinGraph.reachWithin {n : ℕ} (G : FinGraph n) (k : ℕ) :
    Fin n → Fin n → Bool :=
  Nat.rec (motive := fun _ : ℕ => Fin n → Fin n → Bool)
    (fun u v => decide (u = v))
    (fun _ ih u v =>
      decide (u = v) ||
        decide (∃ w : Fin n, G.adj u w = true ∧ ih w v = true))
    k

def FinGraph.reachable {n : ℕ} (G : FinGraph n) (u v : Fin n) : Bool :=
  G.reachWithin n u v

def FinGraph.componentCount {n : ℕ} (G : FinGraph n) : ℕ :=
  (Finset.univ.filter (fun v : Fin n =>
    decide (∀ u : Fin n, G.reachable u v = true → v.val ≤ u.val) = true)).card

noncomputable def polyProd (s : List ℝ) : Polynomial ℝ :=
  (s.map (fun x : ℝ => Polynomial.X - Polynomial.C x)).prod

noncomputable def IsEigenList {α : Type} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (s : List ℝ) : Prop :=
  s.length = Fintype.card α ∧ Matrix.charpoly M = polyProd s

noncomputable def listEnergy (s : List ℝ) : ℝ :=
  (s.map (fun x : ℝ => |x|)).sum

def claim_1 : Prop :=
  ∀ (n m : ℕ) (G : FinGraph n),
    m = G.edgeCount →
      let c : ℕ := G.componentCount
      let extra : ℕ := m + c - n
      ∀ (lam : List ℝ),
        IsEigenList G.laplacian lam →
        (∀ x ∈ lam.take (n - c), 0 < x) →
        (∀ x ∈ lam.drop (n - c), x = 0) →
        let mu : List ℝ :=
          (lam.take (n - c)).map (fun x : ℝ => 2 - x) ++
            List.replicate extra (2 : ℝ)
        IsEigenList G.lineAdjacency mu ∧
        (∀ y ∈ (lam.take (n - c)).map (fun x : ℝ => 2 - x), y < 2) ∧
        listEnergy mu =
          ((lam.take (n - c)).map (fun x : ℝ => |x - 2|)).sum +
            2 * (extra : ℝ)

end Audit.A3636s33
