import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s18

structure SignedGraph (n : ℕ) where
  adj : Fin n → Fin n → Bool
  adj_symm : ∀ i j : Fin n, adj i j = adj j i
  loopless : ∀ i : Fin n, adj i i = false
  sign : Fin n → Fin n → ℤ
  sign_symm : ∀ i j : Fin n, sign i j = sign j i
  sign_adj : ∀ i j : Fin n, adj i j = true → sign i j = 1 ∨ sign i j = -1
  sign_nonadj : ∀ i j : Fin n, adj i j = false → sign i j = 0

noncomputable def adjMatrix {n : ℕ} (G : SignedGraph n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (G.sign i j : ℝ)

def vertexDegree {n : ℕ} (G : SignedGraph n) (i : Fin n) : ℕ :=
  Finset.univ.sum (fun j : Fin n => if G.adj i j = true then 1 else 0)

noncomputable def lapMatrix {n : ℕ} (G : SignedGraph n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then (vertexDegree G i : ℝ) else -(G.sign i j : ℝ)

noncomputable def eigMultiset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : Multiset ℝ :=
  letI : DecidableEq ℝ := Classical.decEq ℝ
  M.charpoly.roots

noncomputable def energyOfMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : ℝ :=
  ((eigMultiset M).map (fun x : ℝ => |x|)).sum

def signedWalk {n : ℕ} (G : SignedGraph n) (i j : Fin n) : Prop :=
  Relation.ReflTransGen (fun a b : Fin n => G.adj a b = true) i j

def closedWalkProduct {n : ℕ} (G : SignedGraph n) (k : ℕ)
    (w : Fin (k + 1) → Fin n) : ℤ :=
  Finset.univ.prod (fun i : Fin k =>
    G.sign (w (Fin.castSucc i)) (w (Fin.succ i)))

def balancedOnSet {n : ℕ} (G : SignedGraph n) (C : Finset (Fin n)) : Prop :=
  ∀ (k : ℕ) (w : Fin (k + 1) → Fin n),
    (∀ i : Fin (k + 1), w i ∈ C) →
    w (0 : Fin (k + 1)) = w (Fin.last k) →
    (∀ i : Fin k, G.adj (w (Fin.castSucc i)) (w (Fin.succ i)) = true) →
    closedWalkProduct G k w = 1

noncomputable def componentVertices {n : ℕ} (G : SignedGraph n) (i : Fin n) : Finset (Fin n) :=
  letI : DecidablePred (fun j : Fin n => signedWalk G i j) :=
    fun j => Classical.propDecidable (signedWalk G i j)
  Finset.univ.filter (fun j : Fin n => signedWalk G i j)

def isComponentRep {n : ℕ} (G : SignedGraph n) (i : Fin n) : Prop :=
  ∀ j : Fin n, signedWalk G i j → i ≤ j

noncomputable def balancedComponentCount {n : ℕ} (G : SignedGraph n) : ℕ :=
  letI : DecidablePred (fun i : Fin n =>
      isComponentRep G i ∧ balancedOnSet G (componentVertices G i)) :=
    fun i => Classical.propDecidable
      (isComponentRep G i ∧ balancedOnSet G (componentVertices G i))
  (Finset.univ.filter
    (fun i : Fin n => isComponentRep G i ∧ balancedOnSet G (componentVertices G i))).card

abbrev SignedEdge {n : ℕ} (G : SignedGraph n) :=
  {p : Fin n × Fin n // p.1 < p.2 ∧ G.adj p.1 p.2 = true}

noncomputable def edgeCount {n : ℕ} (G : SignedGraph n) : ℕ :=
  Fintype.card (SignedEdge G)

noncomputable def incidenceMatrix {n : ℕ} (G : SignedGraph n) :
    Matrix (Fin n) (SignedEdge G) ℝ :=
  fun i e =>
    if i = e.val.1 then 1
    else if i = e.val.2 then -(G.sign e.val.1 e.val.2 : ℝ)
    else 0

noncomputable def lineAdjMatrix {n : ℕ} (G : SignedGraph n) :
    Matrix (SignedEdge G) (SignedEdge G) ℝ :=
  (2 : ℝ) • (1 : Matrix (SignedEdge G) (SignedEdge G) ℝ) -
    Matrix.transpose (incidenceMatrix G) * incidenceMatrix G

noncomputable def lineSpectrum {n : ℕ} (G : SignedGraph n) : Multiset ℝ :=
  eigMultiset (lineAdjMatrix G)

noncomputable def lineEnergy {n : ℕ} (G : SignedGraph n) : ℝ :=
  energyOfMatrix (lineAdjMatrix G)

noncomputable def zeroMultiplicity (s : Multiset ℝ) : ℕ :=
  letI : DecidableEq ℝ := Classical.decEq ℝ
  s.count 0

noncomputable def nonzeroPart (s : Multiset ℝ) : Multiset ℝ :=
  letI : DecidablePred (fun x : ℝ => x ≠ 0) :=
    fun x => Classical.propDecidable (x ≠ 0)
  s.filter (fun x : ℝ => x ≠ 0)

noncomputable def positiveLaplacianSpectrum {n : ℕ} (G : SignedGraph n) : Multiset ℝ :=
  nonzeroPart (eigMultiset (lapMatrix G))

def claim_1 : Prop :=
  ∀ (n m : ℕ) (G : SignedGraph n),
    edgeCount G = m →
    let b := balancedComponentCount G
    let specL := eigMultiset (lapMatrix G)
    specL.card = n →
    zeroMultiplicity specL = b →
    (∀ x : ℝ, x ∈ specL → x ≠ 0 → 0 < x) →
    lineSpectrum G =
      (positiveLaplacianSpectrum G).map (fun x : ℝ => 2 - x) +
        Multiset.replicate (m + b - n) (2 : ℝ) ∧
    (∀ x : ℝ, x ∈ positiveLaplacianSpectrum G → 2 - x < 2) ∧
    lineEnergy G =
      ((positiveLaplacianSpectrum G).map (fun x : ℝ => |x - 2|)).sum +
        (2 : ℝ) * ((m + b - n : ℕ) : ℝ)

end Audit.A3636s18
