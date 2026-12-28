import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s34

abbrev EdgeType (n : ℕ) (G : SimpleGraph (Fin n)) : Type :=
  {p : Fin n × Fin n // p.1 < p.2 ∧ G.Adj p.1 p.2}

noncomputable def edgeFintype (n : ℕ) (G : SimpleGraph (Fin n)) :
    Fintype (EdgeType n G) :=
  Fintype.ofFinite {p : Fin n × Fin n // p.1 < p.2 ∧ G.Adj p.1 p.2}

noncomputable def edgeCount (n : ℕ) (G : SimpleGraph (Fin n)) : ℕ :=
  @Fintype.card (EdgeType n G) (edgeFintype n G)

noncomputable def edgeEquiv (n : ℕ) (G : SimpleGraph (Fin n)) :
    EdgeType n G ≃ Fin (edgeCount n G) :=
  @Fintype.equivFin (EdgeType n G) (edgeFintype n G)

def reach (n : ℕ) (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (fun x y => G.Adj x y) u v

def compBipartite (n : ℕ) (G : SimpleGraph (Fin n)) (u : Fin n) : Prop :=
  ∃ color : {v : Fin n // reach n G u v} → Bool,
    ∀ x y : {v : Fin n // reach n G u v}, G.Adj x.val y.val → color x ≠ color y

abbrev bipartiteComponentReps (n : ℕ) (G : SimpleGraph (Fin n)) : Type :=
  {u : Fin n // (∀ j : Fin n, j < u → ¬ reach n G j u) ∧ compBipartite n G u}

noncomputable def cb (n : ℕ) (G : SimpleGraph (Fin n)) : ℕ :=
  Nat.card (bipartiteComponentReps n G)

noncomputable def adjMat (n : ℕ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun v w =>
    letI : Decidable (G.Adj v w) := Classical.propDecidable (G.Adj v w)
    if G.Adj v w then (1 : ℝ) else 0

noncomputable def degree (n : ℕ) (G : SimpleGraph (Fin n)) (v : Fin n) : ℝ :=
  (Finset.univ : Finset (Fin n)).sum (fun w : Fin n => adjMat n G v w)

noncomputable def degreeMat (n : ℕ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun v w => if v = w then degree n G v else 0

noncomputable def signlessLap (n : ℕ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  degreeMat n G + adjMat n G

noncomputable def incidenceNeg (n : ℕ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin (edgeCount n G)) ℝ :=
  fun v e =>
    let p := ((edgeEquiv n G).symm e).val
    if v = p.1 ∨ v = p.2 then (1 : ℝ) else 0

noncomputable def lineNegAdj (n : ℕ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin (edgeCount n G)) (Fin (edgeCount n G)) ℝ :=
  (2 : ℝ) • (1 : Matrix (Fin (edgeCount n G)) (Fin (edgeCount n G)) ℝ) -
    Matrix.transpose (incidenceNeg n G) * incidenceNeg n G

noncomputable def linePosAdj (n : ℕ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin (edgeCount n G)) (Fin (edgeCount n G)) ℝ :=
  Matrix.transpose (incidenceNeg n G) * incidenceNeg n G -
    (2 : ℝ) • (1 : Matrix (Fin (edgeCount n G)) (Fin (edgeCount n G)) ℝ)

noncomputable def eigSpectrum {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) : Multiset ℝ :=
  letI : DecidableEq ℝ := Classical.decEq ℝ
  (Matrix.charpoly M).roots

noncomputable def matrixEnergy {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) : ℝ :=
  Multiset.sum ((eigSpectrum M).map (fun x => |x|))

noncomputable def extraMult (n : ℕ) (G : SimpleGraph (Fin n)) : ℕ :=
  edgeCount n G + cb n G - n

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n))
    (mu : Fin (n - cb n G) → ℝ),
    (∀ i : Fin (n - cb n G), 0 < mu i) →
    eigSpectrum (signlessLap n G) =
      (Finset.univ : Finset (Fin (n - cb n G))).val.map mu +
        Multiset.replicate (cb n G) (0 : ℝ) →
    ((∀ i : Fin (n - cb n G), 2 - mu i < 2) ∧
     eigSpectrum (lineNegAdj n G) =
       ((Finset.univ : Finset (Fin (n - cb n G))).val.map
           (fun i : Fin (n - cb n G) => 2 - mu i)) +
         Multiset.replicate (extraMult n G) (2 : ℝ) ∧
     matrixEnergy (lineNegAdj n G) =
       ((Finset.univ : Finset (Fin (n - cb n G))).sum
           (fun i : Fin (n - cb n G) => |mu i - 2|)) +
         (2 : ℝ) * (extraMult n G : ℝ) ∧
     (∀ i : Fin (n - cb n G), mu i - 2 > -2) ∧
     eigSpectrum (linePosAdj n G) =
       ((Finset.univ : Finset (Fin (n - cb n G))).val.map
           (fun i : Fin (n - cb n G) => mu i - 2)) +
         Multiset.replicate (extraMult n G) (-2 : ℝ) ∧
     matrixEnergy (linePosAdj n G) = matrixEnergy (lineNegAdj n G))

end Audit.A3636s34
