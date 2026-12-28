import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s74

def sgpEdgeSupport {V : Type} [Fintype V] (e : V → Bool) : Finset V :=
  Finset.univ.filter (fun v : V => e v = true)

abbrev sgpIsEdge {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V → Bool) : Prop :=
  (sgpEdgeSupport e).card = 2 ∧
    ∀ u v : V, e u = true → e v = true → u ≠ v → G.Adj u v

abbrev sgpEdge {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Type :=
  {e : V → Bool // sgpIsEdge G e}

def sgpLineRel {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e f : sgpEdge G) : Prop :=
  e ≠ f ∧ ∃ v : V, e.1 v = true ∧ f.1 v = true

noncomputable def sgpLineAdjMatrix {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (sgpEdge G) (sgpEdge G) ℝ :=
  letI : DecidableRel (fun e f : sgpEdge G => sgpLineRel G e f) :=
    fun e f => Classical.propDecidable (sgpLineRel G e f)
  fun e f => if sgpLineRel G e f then (1 : ℝ) else (0 : ℝ)

noncomputable def sgpLineDegree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : sgpEdge G) : ℕ :=
  letI : Fintype (sgpEdge G) := Fintype.ofFinite (sgpEdge G)
  letI : DecidablePred (fun f : sgpEdge G => sgpLineRel G e f) :=
    fun f => Classical.propDecidable (sgpLineRel G e f)
  (Finset.univ.filter (fun f : sgpEdge G => sgpLineRel G e f)).card

noncomputable def sgpLineAverageDegree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  letI : Fintype (sgpEdge G) := Fintype.ofFinite (sgpEdge G)
  ((Finset.univ.sum (fun e : sgpEdge G => (sgpLineDegree G e : ℝ))) /
    (Fintype.card (sgpEdge G) : ℝ))

noncomputable def sgpSignedLineLaplacian {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Matrix (sgpEdge G) (sgpEdge G) ℝ) :
    Matrix (sgpEdge G) (sgpEdge G) ℝ :=
  letI : DecidableEq (sgpEdge G) := Classical.decEq (sgpEdge G)
  Matrix.diagonal (fun e : sgpEdge G => (sgpLineDegree G e : ℝ)) - M

noncomputable def sgpLineLaplacian {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (sgpEdge G) (sgpEdge G) ℝ :=
  sgpSignedLineLaplacian G (sgpLineAdjMatrix G)

noncomputable def sgpAllPositiveLineAdj {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (sgpEdge G) (sgpEdge G) ℝ :=
  sgpLineAdjMatrix G

def sgpNegateSignedAdj {ι : Type} (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  -M

def sgpIsAllPositiveLineAdj {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Matrix (sgpEdge G) (sgpEdge G) ℝ) : Prop :=
  (∀ e f : sgpEdge G, sgpLineRel G e f → M e f = (1 : ℝ)) ∧
  (∀ e f : sgpEdge G, ¬ sgpLineRel G e f → M e f = (0 : ℝ))

def sgpIsAllNegativeLineAdj {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Matrix (sgpEdge G) (sgpEdge G) ℝ) : Prop :=
  (∀ e f : sgpEdge G, sgpLineRel G e f → M e f = (-1 : ℝ)) ∧
  (∀ e f : sgpEdge G, ¬ sgpLineRel G e f → M e f = (0 : ℝ))

def sgpIsIncidencePositive {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (eta : sgpEdge G → V → ℝ) : Prop :=
  (∀ (e : sgpEdge G) (v : V), e.1 v = true →
      eta e v = (1 : ℝ) ∨ eta e v = (-1 : ℝ)) ∧
  (∀ (e : sgpEdge G) (v : V), e.1 v = false → eta e v = (0 : ℝ)) ∧
  (∀ (e : sgpEdge G) (u v : V), u ≠ v → e.1 u = true → e.1 v = true →
      eta e u * eta e v = (-1 : ℝ))

def sgpNegativeIncidence {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : sgpEdge G) (v : V) : ℝ :=
  if e.1 v = true then (1 : ℝ) else (0 : ℝ)

noncomputable def sgpLineAdjOfIncidence {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (eta : sgpEdge G → V → ℝ) :
    Matrix (sgpEdge G) (sgpEdge G) ℝ :=
  letI : DecidableEq (sgpEdge G) := Classical.decEq (sgpEdge G)
  fun e f : sgpEdge G =>
    (if e = f then (2 : ℝ) else (0 : ℝ)) -
      Finset.univ.sum (fun v : V => eta e v * eta f v)

noncomputable def sgpIsPositiveLineAdj {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Matrix (sgpEdge G) (sgpEdge G) ℝ) : Prop :=
  ∃ eta : sgpEdge G → V → ℝ,
    sgpIsIncidencePositive G eta ∧ M = sgpLineAdjOfIncidence G eta

noncomputable def sgpCharPoly {ι : Type} [Fintype ι]
    (M : Matrix ι ι ℝ) : Polynomial ℝ :=
  letI : DecidableEq ι := Classical.decEq ι
  Matrix.det (Matrix.of (fun i j : ι =>
    (if i = j then (Polynomial.X : Polynomial ℝ) else (0 : Polynomial ℝ)) -
      Polynomial.C (M i j)))

noncomputable def sgpEigenvalues {ι : Type} [Fintype ι]
    (M : Matrix ι ι ℝ) : Multiset ℝ :=
  (sgpCharPoly M).roots

noncomputable def sgpMatrixEnergy {ι : Type} [Fintype ι]
    (M : Matrix ι ι ℝ) : ℝ :=
  Multiset.sum ((sgpEigenvalues M).map (fun x : ℝ => |x|))

noncomputable def sgpMatrixLaplacianEnergy {ι : Type} [Fintype ι]
    (M : Matrix ι ι ℝ) (dbar : ℝ) : ℝ :=
  Multiset.sum ((sgpEigenvalues M).map (fun x : ℝ => |x - dbar|))

noncomputable def sgpInvariants {ι : Type} [Fintype ι]
    (A L : Matrix ι ι ℝ) (dbar : ℝ) :
    (Multiset ℝ × ℝ) × (Multiset ℝ × ℝ) :=
  ((sgpEigenvalues A, sgpMatrixEnergy A),
   (sgpEigenvalues L, sgpMatrixLaplacianEnergy L dbar))

def claim_1 : Prop :=
  (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj],
    letI : Fintype (sgpEdge G) := Fintype.ofFinite (sgpEdge G)
    let U : Matrix (sgpEdge G) (sgpEdge G) ℝ := sgpLineAdjMatrix G
    let P : Matrix (sgpEdge G) (sgpEdge G) ℝ := sgpAllPositiveLineAdj G
    let L : Matrix (sgpEdge G) (sgpEdge G) ℝ := sgpLineLaplacian G
    let Lp : Matrix (sgpEdge G) (sgpEdge G) ℝ :=
      sgpSignedLineLaplacian G P
    let d : ℝ := sgpLineAverageDegree G
    sgpInvariants U L d = sgpInvariants P Lp d) ∧
  (¬ (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj] (M : Matrix (sgpEdge G) (sgpEdge G) ℝ),
        sgpIsPositiveLineAdj G M → sgpIsAllPositiveLineAdj G M)) ∧
  (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj],
    let N : Matrix (sgpEdge G) (sgpEdge G) ℝ :=
      sgpLineAdjOfIncidence G (sgpNegativeIncidence G)
    sgpIsAllNegativeLineAdj G N ∧
    sgpIsAllPositiveLineAdj G (sgpNegateSignedAdj N))

end Audit.A3636s74
