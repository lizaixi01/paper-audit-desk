import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8194

/-- Graph Laplacian L(A) of a weighted directed graph G(A):
    diagonal entry is sum of off-diagonal entries in row i,
    off-diagonal entry (i, j) is -A i j. -/
def graphLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => if i = j then ∑ k ∈ Finset.univ.erase i, A i k else -A i j

/-- Edge convention: (v_i, v_j) is an edge of G(A) iff A j i > 0. -/
def hasEdge {V : Type*} (A : Matrix V V ℝ) (i j : V) : Prop :=
  0 < A j i

/-- Directed path from u to v in G(A). -/
def hasPath {V : Type*} (A : Matrix V V ℝ) (u v : V) : Prop :=
  Relation.ReflTransGen (hasEdge A) u v

/-- Vertex r is a root of a spanning tree of G(A). -/
def isSpanningRoot {V : Type*} (A : Matrix V V ℝ) (r : V) : Prop :=
  ∀ v : V, hasPath A r v

/-- G(A) contains a directed spanning tree. -/
def hasSpanningTree {V : Type*} (A : Matrix V V ℝ) : Prop :=
  ∃ r : V, isSpanningRoot A r

/-- G(A) is strongly connected: any two distinct vertices have a directed path between them. -/
def isStronglyConnected {V : Type*} (A : Matrix V V ℝ) : Prop :=
  ∀ u v : V, u ≠ v → hasPath A u v

/-- G(A) is undirected and connected. -/
def isUndirectedConnected {V : Type*} (A : Matrix V V ℝ) : Prop :=
  A.IsSymm ∧ isStronglyConnected A

/-- Matrix A has all nonnegative entries. -/
def isNonnegMat {V : Type*} (A : Matrix V V ℝ) : Prop :=
  ∀ i j : V, 0 ≤ A i j

/-- Matrix A has all zero diagonal entries. -/
def hasZeroDiag {V : Type*} (A : Matrix V V ℝ) : Prop :=
  ∀ i : V, A i i = 0

/-- Matrix A has all strictly positive entries. -/
def isPosMat {V : Type*} (A : Matrix V V ℝ) : Prop :=
  ∀ i j : V, 0 < A i j

/-- Block-triangular irreducibility of a square matrix. -/
def isIrreducibleMat {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) : Prop :=
  ¬ ∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ i ∈ S, ∀ j ∉ S, A i j = 0

/-- Detailed balance condition: there exists positive weight vector omega with omega_i A_{ij} = omega_j A_{ji}. -/
def isDetailBalanced {V : Type*} (A : Matrix V V ℝ) : Prop :=
  ∃ ω : V → ℝ, (∀ i, 0 < ω i) ∧ ∀ i j, ω i * A i j = ω j * A j i

/-- Equivalence relation for strongly connected components of G(A). -/
def sameSCC {V : Type*} (A : Matrix V V ℝ) (u v : V) : Prop :=
  hasPath A u v ∧ hasPath A v u

/-- Graph Laplacian of a symmetric matrix is symmetric (Hermitian over ℝ). -/
lemma isHermitian_graphLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hS : A.IsSymm) : (graphLaplacian A).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, graphLaplacian, Matrix.of_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp only [h, h', ↓reduceIte, neg_inj]
    exact (congrArg (fun M => M j i) hS).symm

/-- k-th smallest eigenvalue (0-indexed) of a real symmetric matrix. -/
noncomputable def symEigAsc {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsHermitian) (k : Fin n) : ℝ :=
  hM.eigenvalues₀ ((finCongr (Fintype.card_fin n).symm) k.rev)

/-- Matrix with entries A_{ij}^{2/(1+α)}. -/
noncomputable def lapPowMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (A i j) ^ (2 / (1 + α))

/-- lapPowMat preserves symmetry. -/
lemma isSymm_lapPowMat {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hS : A.IsSymm) (α : ℝ) :
    (lapPowMat A α).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, lapPowMat, Matrix.of_apply]
  have h := congrArg (fun M => M j i) hS
  simp only [Matrix.transpose_apply] at h
  rw [h]

/-- Signed power function sig(r)^α = sign(r) * |r|^α. -/
noncomputable def sigPow (α r : ℝ) : ℝ :=
  if 0 < r then r ^ α else if r < 0 then -((-r) ^ α) else 0

/-- Protocol (2) [pro1]: u_i(x) = sig(∑_{j ≠ i} a_{ij}(x_j - x_i))^{α_i}. -/
noncomputable def protocol1 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => sigPow (α i) (∑ j ∈ Finset.univ.erase i, A i j * (x j - x i))

/-- Protocol (3) [pro2]: u_i(x) = ∑_{j ≠ i} a_{ij} sig(x_j - x_i)^{α_{ij}}. -/
noncomputable def protocol2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j ∈ Finset.univ.erase i, A i j * sigPow (α i j) (x j - x i)

/-- Protocol (4) [pro3]: u_i(x) = ∑_j a_{ij} (sig(x_j)^{α_j} - sig(x_i)^{α_i}). -/
noncomputable def protocol3 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin n, A i j * (sigPow (α j) (x j) - sigPow (α i) (x i))

/-- Solution of the autonomous ODE x' = f(x) on [0, ∞) (with right derivative at 0). -/
def isODESol {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : ℝ → Fin n → ℝ) : Prop :=
  ContinuousOn x (Set.Ici 0) ∧
    (∀ t : ℝ, 0 < t → HasDerivAt x (f (x t)) t) ∧
    HasDerivWithinAt x (f (x 0)) (Set.Ici 0) 0

/-- Piecewise constant and right-continuous function on [0, ∞). -/
def isPiecewiseConstRC {β : Type*} (f : ℝ → β) : Prop :=
  ∀ T : ℝ, 0 < T →
    ∃ (m : ℕ) (τ : Fin (m + 1) → ℝ),
      StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last m) = T ∧
      ∀ k : Fin m, ∀ t ∈ Set.Ico (τ k.castSucc) (τ k.succ), f t = f (τ k.castSucc)

/-- Solution of a switching ODE x'(t) = f(t, x(t)) on [0, ∞) with right derivatives. -/
def isSwitchingSol {n : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (x : ℝ → Fin n → ℝ) : Prop :=
  ContinuousOn x (Set.Ici 0) ∧
    ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (f t (x t)) (Set.Ici t) t

/-- Lyapunov function V_3(x) = (1/2) ∑_i (x_i - avg(x))^2. -/
noncomputable def lyapV3 {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, (x i - (∑ j : Fin n, x j) / (n : ℝ)) ^ 2

/-- Lyapunov function V_5(x) = (1/4) ∑_{i,j} a_{ij} (x_j - x_i)^2. -/
noncomputable def lyapV5 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A i j * (x j - x i) ^ 2

/-- Solvability of the finite-time consensus problem for x' = f(x). -/
def solvesFiniteTimeConsensus {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ x₀ : Fin n → ℝ,
    (∃ x : ℝ → Fin n → ℝ, isODESol f x ∧ x 0 = x₀) ∧
    ∀ x : ℝ → Fin n → ℝ, isODESol f x → x 0 = x₀ →
      (∀ j k : Fin n, Filter.Tendsto (fun t => |x t j - x t k|) Filter.atTop (nhds 0)) ∧
      ∃ tStar : ℝ, 0 ≤ tStar ∧ ∃ κ : ℝ, ∀ t : ℝ, tStar ≤ t → ∀ j : Fin n, x t j = κ

/-- Lemma 1 (yl2): Spectral and structural properties of the graph Laplacian L(A). -/
def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (A : Matrix (Fin n) (Fin n) ℝ), isNonnegMat A →
    let L := graphLaplacian A
    (L.mulVec (fun _ => 1) = 0 ∧ ∃ v : Fin n → ℝ, v ≠ 0 ∧ L.mulVec v = 0) ∧
    (hasSpanningTree A →
      Polynomial.rootMultiplicity 0 (L.map (algebraMap ℝ ℂ)).charpoly = 1 ∧
      ∀ μ : ℂ, μ ≠ 0 → (L.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → 0 < μ.re) ∧
    (isStronglyConnected A →
      ∃ ω : Fin n → ℝ, (∀ i, 0 < ω i) ∧ ∀ j : Fin n, ∑ i : Fin n, ω i * L i j = 0) ∧
    (∀ (hc : isUndirectedConnected A),
      (∀ ξ : Fin n → ℝ,
        dotProduct ξ (L.mulVec ξ) =
          (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A i j * (ξ j - ξ i) ^ 2) ∧
      L.PosSemidef ∧
      (∀ μ : ℂ, (L.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.im = 0 ∧ 0 ≤ μ.re) ∧
      ∀ (hn2 : 2 ≤ n),
        let hL := isHermitian_graphLaplacian hc.1
        let lam2 := symEigAsc L hL ⟨1, by omega⟩
        0 < lam2 ∧
        (∀ ξ : Fin n → ℝ, ξ ≠ 0 → ∑ i : Fin n, ξ i = 0 →
          lam2 ≤ dotProduct ξ (L.mulVec ξ) / dotProduct ξ ξ) ∧
        (∃ ξ : Fin n → ℝ, ξ ≠ 0 ∧ ∑ i : Fin n, ξ i = 0 ∧
          dotProduct ξ (L.mulVec ξ) / dotProduct ξ ξ = lam2) ∧
        (∀ ξ : Fin n → ℝ, ∑ i : Fin n, ξ i = 0 →
          lam2 * dotProduct ξ ξ ≤ dotProduct ξ (L.mulVec ξ)))

/-- Corollary 1 (tlwL): Symmetrized Laplacian diag(ω)L(A) + L(A)^T diag(ω). -/
def claim_2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (A : Matrix (Fin n) (Fin n) ℝ) (ω : Fin n → ℝ),
    isNonnegMat A → isStronglyConnected A →
    (∀ i : Fin n, 0 < ω i) →
    (∀ j : Fin n, ∑ i : Fin n, ω i * graphLaplacian A i j = 0) →
    let W := Matrix.diagonal ω * A + A.transpose * Matrix.diagonal ω
    let M := Matrix.diagonal ω * graphLaplacian A + (graphLaplacian A).transpose * Matrix.diagonal ω
    isNonnegMat W ∧ W.IsSymm ∧ M = graphLaplacian W ∧ M.PosSemidef ∧
    Polynomial.rootMultiplicity 0 (M.map (algebraMap ℝ ℂ)).charpoly = 1 ∧
    M.mulVec (fun _ => 1) = 0

/-- Corollary 2 (tlLb): L(A) + diag(b) is positive definite for connected undirected G(A) and b >= 0, b != 0. -/
def claim_3 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ),
    isNonnegMat A → isUndirectedConnected A →
    (∀ i : Fin n, 0 ≤ b i) → b ≠ 0 →
    (graphLaplacian A + Matrix.diagonal b).PosDef

/-- Property 1 (xz1): Continuity, global existence, and monotonicity of max, min, and l_infty norm. -/
def claim_4 : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ),
    isNonnegMat A → hasZeroDiag A →
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (∀ (α : Fin n → ℝ), (∀ i, 0 < α i ∧ α i < 1) →
      Continuous (protocol1 A α) ∧
      ∀ x₀ : Fin n → ℝ,
        (∃ x : ℝ → Fin n → ℝ, isODESol (protocol1 A α) x ∧ x 0 = x₀) ∧
        ∀ x : ℝ → Fin n → ℝ, isODESol (protocol1 A α) x → x 0 = x₀ →
          AntitoneOn (fun t => Finset.univ.sup' hne (fun i => x t i)) (Set.Ici 0) ∧
          MonotoneOn (fun t => Finset.univ.inf' hne (fun i => x t i)) (Set.Ici 0) ∧
          AntitoneOn (fun t => ‖x t‖) (Set.Ici 0) ∧
          ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ ‖x 0‖) ∧
    (∀ (α : Fin n → Fin n → ℝ), (∀ i j, 0 < α i j ∧ α i j < 1) →
      Continuous (protocol2 A α) ∧
      ∀ x₀ : Fin n → ℝ,
        (∃ x : ℝ → Fin n → ℝ, isODESol (protocol2 A α) x ∧ x 0 = x₀) ∧
        ∀ x : ℝ → Fin n → ℝ, isODESol (protocol2 A α) x → x 0 = x₀ →
          AntitoneOn (fun t => Finset.univ.sup' hne (fun i => x t i)) (Set.Ici 0) ∧
          MonotoneOn (fun t => Finset.univ.inf' hne (fun i => x t i)) (Set.Ici 0) ∧
          AntitoneOn (fun t => ‖x t‖) (Set.Ici 0) ∧
          ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ ‖x 0‖)

/-- Property 2 (xz2): Equilibrium set is span(1) under either protocol when G(A) has a spanning tree. -/
def claim_5 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    isNonnegMat A → hasZeroDiag A → hasSpanningTree A →
    (∀ (α : Fin n → ℝ), (∀ i, 0 < α i ∧ α i < 1) →
      ∀ ξ : Fin n → ℝ, protocol1 A α ξ = 0 ↔ ∃ r : ℝ, ξ = fun _ => r) ∧
    (∀ (α : Fin n → Fin n → ℝ), (∀ i j, 0 < α i j ∧ α i j < 1) →
      ∀ ξ : Fin n → ℝ, protocol2 A α ξ = 0 ↔ ∃ r : ℝ, ξ = fun _ => r)

/-- Lemma 2 (yl1): Power sum inequality for 0 < p <= 1. -/
def claim_6 : Prop :=
  ∀ (n : ℕ) (ξ : Fin n → ℝ) (p : ℝ),
    (∀ i : Fin n, 0 ≤ ξ i) → 0 < p → p ≤ 1 →
    (∑ i : Fin n, ξ i) ^ p ≤ ∑ i : Fin n, (ξ i) ^ p ∧
    ∑ i : Fin n, (ξ i) ^ p ≤ (n : ℝ) ^ (1 - p) * (∑ i : Fin n, ξ i) ^ p

/-- Lemma 3 (ylfinitetimeV): Finite-time Lyapunov stability inequality. -/
def claim_7 : Prop :=
  ∀ (V d : ℝ → ℝ) (K α : ℝ),
    0 < K → 0 < α → α < 1 →
    (∀ t : ℝ, 0 ≤ t → 0 ≤ V t) →
    (∀ t : ℝ, 0 < t → HasDerivAt V (d t) t) →
    HasDerivWithinAt V (d 0) (Set.Ici 0) 0 →
    (∀ t : ℝ, 0 ≤ t → d t ≤ -K * (V t) ^ α) →
    ∃ tStar : ℝ, 0 ≤ tStar ∧ tStar ≤ (V 0) ^ (1 - α) / (K * (1 - α)) ∧
      V tStar = 0 ∧ ∀ t : ℝ, tStar ≤ t → V t = 0

/-- Theorem 1 (dl1): Protocol (2) solves finite-time consensus when G(A) has a spanning tree. -/
def claim_8 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (α : Fin n → ℝ),
    isNonnegMat A → hasZeroDiag A → hasSpanningTree A →
    (∀ i : Fin n, 0 < α i ∧ α i < 1) →
    solvesFiniteTimeConsensus (protocol1 A α)

/-- Corollary 3 (unlabeled): Protocol (4) drives states to zero in finite time on strongly connected graphs when ω^T x(0) = 0. -/
def claim_9 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (A : Matrix (Fin n) (Fin n) ℝ) (ω α : Fin n → ℝ),
    isNonnegMat A → hasZeroDiag A → isStronglyConnected A →
    (∀ i : Fin n, 0 < ω i) →
    (∀ j : Fin n, ∑ i : Fin n, ω i * graphLaplacian A i j = 0) →
    (∀ i : Fin n, 0 < α i ∧ α i < 1) →
    ∀ x₀ : Fin n → ℝ, ∑ i : Fin n, ω i * x₀ i = 0 →
      (∃ x : ℝ → Fin n → ℝ, isODESol (protocol3 A α) x ∧ x 0 = x₀) ∧
      ∀ x : ℝ → Fin n → ℝ, isODESol (protocol3 A α) x → x 0 = x₀ →
        ∃ tStar : ℝ, 0 ≤ tStar ∧ ∀ t : ℝ, tStar ≤ t → ∀ j : Fin n, x t j = 0

/-- Theorem 2 (dl2): Protocol (3) solves finite-time average-consensus on connected undirected graphs. -/
def claim_10 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (A : Matrix (Fin n) (Fin n) ℝ) (α : Fin n → Fin n → ℝ),
    isNonnegMat A → hasZeroDiag A → isUndirectedConnected A →
    (∀ i j : Fin n, 0 < α i j ∧ α i j < 1) →
    (∀ i j : Fin n, i ≠ j → 0 < A i j → α i j = α j i) →
    ∀ x₀ : Fin n → ℝ,
      (∃ x : ℝ → Fin n → ℝ, isODESol (protocol2 A α) x ∧ x 0 = x₀) ∧
      ∀ x : ℝ → Fin n → ℝ, isODESol (protocol2 A α) x → x 0 = x₀ →
        (∀ j k : Fin n, Filter.Tendsto (fun t => |x t j - x t k|) Filter.atTop (nhds 0)) ∧
        ∃ tStar : ℝ, 0 ≤ tStar ∧
          ∀ t : ℝ, tStar ≤ t → ∀ j : Fin n, x t j = (∑ i : Fin n, x₀ i) / (n : ℝ)

/-- Theorem 3 (dlpro2leader): Protocol (3) solves finite-time consensus to the unique leader's state. -/
def claim_11 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℝ) (α : Fin n → Fin n → ℝ) (r : Fin n),
    isNonnegMat A → hasZeroDiag A →
    isSpanningRoot A r → (∀ j : Fin n, isSpanningRoot A j → j = r) →
    isUndirectedConnected (fun (i j : {k : Fin n // k ≠ r}) => A i.1 j.1) →
    (∀ i j : Fin n, 0 < α i j ∧ α i j < 1) →
    (∀ i j : Fin n, i ≠ j → 0 < A i j → 0 < A j i → α i j = α j i) →
    ∀ x₀ : Fin n → ℝ,
      (∃ x : ℝ → Fin n → ℝ, isODESol (protocol2 A α) x ∧ x 0 = x₀) ∧
      ∀ x : ℝ → Fin n → ℝ, isODESol (protocol2 A α) x → x 0 = x₀ →
        (∀ j k : Fin n, Filter.Tendsto (fun t => |x t j - x t k|) Filter.atTop (nhds 0)) ∧
        ∃ tStar : ℝ, 0 ≤ tStar ∧ ∀ t : ℝ, tStar ≤ t → ∀ j : Fin n, x t j = x₀ r

/-- Corollary 4 (tldl2): Protocol (3) solves finite-time consensus on strongly connected detail-balanced graphs. -/
def claim_12 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (A : Matrix (Fin n) (Fin n) ℝ) (α : Fin n → Fin n → ℝ),
    isNonnegMat A → hasZeroDiag A → isStronglyConnected A → isDetailBalanced A →
    (∀ i j : Fin n, 0 < α i j ∧ α i j < 1) →
    (∀ i j : Fin n, i ≠ j → 0 < A i j → α i j = α j i) →
    solvesFiniteTimeConsensus (protocol2 A α)

/-- Corollary 5 (tldlpro2leader): Protocol (3) solves finite-time consensus with one leader and strongly connected detail-balanced followers. -/
def claim_13 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℝ) (α : Fin n → Fin n → ℝ) (r : Fin n),
    isNonnegMat A → hasZeroDiag A →
    isSpanningRoot A r → (∀ j : Fin n, isSpanningRoot A j → j = r) →
    isStronglyConnected (fun (i j : {k : Fin n // k ≠ r}) => A i.1 j.1) →
    isDetailBalanced (fun (i j : {k : Fin n // k ≠ r}) => A i.1 j.1) →
    (∀ i j : Fin n, 0 < α i j ∧ α i j < 1) →
    (∀ i j : Fin n, i ≠ j → 0 < A i j → 0 < A j i → α i j = α j i) →
    solvesFiniteTimeConsensus (protocol2 A α)

/-- Theorem 4 (unlabeled): Protocol (3) solves finite-time consensus when G(A) has a spanning tree and every SCC is detail-balanced. -/
def claim_14 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (α : Fin n → Fin n → ℝ),
    isNonnegMat A → hasZeroDiag A → hasSpanningTree A →
    (∀ u : Fin n, isDetailBalanced (fun (i j : {k : Fin n // sameSCC A u k}) => A i.1 j.1)) →
    (∀ i j : Fin n, 0 < α i j ∧ α i j < 1) →
    (∀ i j : Fin n, i ≠ j → 0 < A i j → 0 < A j i → α i j = α j i) →
    solvesFiniteTimeConsensus (protocol2 A α)

/-- Theorem 5 (dlcomparea-1): Convergence rate comparison for protocol (2) with equal exponents. -/
def claim_15 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ),
    isNonnegMat A → hasZeroDiag A →
    ∀ (hc : isUndirectedConnected A) (α_lo α_hi : ℝ),
    0 < α_lo → α_lo < α_hi → α_hi < 1 →
    let L := graphLaplacian A
    let hL := isHermitian_graphLaplacian hc.1
    let lam2 := symEigAsc L hL ⟨1, by omega⟩
    let lamn := symEigAsc L hL ⟨n - 1, by omega⟩
    let epsHi := (1 / (2 * lam2)) * (n : ℝ) ^ ((1 - α_lo) / (α_hi - α_lo))
    let epsLo := 1 / (2 * lamn)
    0 < lam2 ∧ 0 < lamn ∧
    ∀ (x_lo x_hi : ℝ → Fin n → ℝ) (t d_lo d_hi : ℝ),
      0 ≤ t →
      isODESol (protocol1 A (fun _ => α_lo)) x_lo →
      isODESol (protocol1 A (fun _ => α_hi)) x_hi →
      x_lo t = x_hi t →
      HasDerivWithinAt (fun s => lyapV5 A (x_lo s)) d_lo (Set.Ici t) t →
      HasDerivWithinAt (fun s => lyapV5 A (x_hi s)) d_hi (Set.Ici t) t →
      (epsHi ≤ lyapV5 A (x_lo t) → d_hi ≤ d_lo) ∧
      (lyapV5 A (x_lo t) ≤ epsLo → d_lo ≤ d_hi)

/-- Theorem 6 (dlcomparea-2): Convergence rate comparison for protocol (3) with equal exponents. -/
def claim_16 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ),
    isNonnegMat A → hasZeroDiag A →
    ∀ (hc : isUndirectedConnected A) (α_lo α_hi : ℝ),
    0 < α_lo → α_lo < α_hi → α_hi < 1 →
    let L_lo := graphLaplacian (lapPowMat A α_lo)
    let L_hi := graphLaplacian (lapPowMat A α_hi)
    let hL_lo := isHermitian_graphLaplacian (isSymm_lapPowMat hc.1 α_lo)
    let hL_hi := isHermitian_graphLaplacian (isSymm_lapPowMat hc.1 α_hi)
    let lam2_lo := symEigAsc L_lo hL_lo ⟨1, by omega⟩
    let lamn_lo := symEigAsc L_lo hL_lo ⟨n - 1, by omega⟩
    let lam2_hi := symEigAsc L_hi hL_hi ⟨1, by omega⟩
    let lamn_hi := symEigAsc L_hi hL_hi ⟨n - 1, by omega⟩
    let epsHi := (2 : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (2 * (1 - α_lo) / (α_hi - α_lo)) *
      lamn_lo ^ ((1 + α_lo) / (α_hi - α_lo)) * lam2_hi ^ ((1 + α_hi) / (α_lo - α_hi))
    let epsLo := (2 : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (2 * (1 - α_hi) / (α_lo - α_hi)) *
      lamn_hi ^ ((1 + α_hi) / (α_lo - α_hi)) * lam2_lo ^ ((1 + α_lo) / (α_hi - α_lo))
    0 < lam2_lo ∧ 0 < lamn_lo ∧ 0 < lam2_hi ∧ 0 < lamn_hi ∧
    ∀ (x_lo x_hi : ℝ → Fin n → ℝ) (t d_lo d_hi : ℝ),
      0 ≤ t →
      isODESol (protocol2 A (fun _ _ => α_lo)) x_lo →
      isODESol (protocol2 A (fun _ _ => α_hi)) x_hi →
      x_lo t = x_hi t →
      HasDerivWithinAt (fun s => lyapV3 (x_lo s)) d_lo (Set.Ici t) t →
      HasDerivWithinAt (fun s => lyapV3 (x_hi s)) d_hi (Set.Ici t) t →
      (epsHi ≤ lyapV3 (x_lo t) → d_hi ≤ d_lo) ∧
      (lyapV3 (x_lo t) ≤ epsLo → d_lo ≤ d_hi)

/-- Theorem 7 (dl3): Protocol (3) solves finite-time average-agreement under switching topology. -/
def claim_17 : Prop :=
  ∀ (n : ℕ), 0 < n →
  ∀ (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (α : ℝ → Fin n → Fin n → ℝ),
    isPiecewiseConstRC A → isPiecewiseConstRC α →
    Set.Finite (A '' Set.Ici 0) → Set.Finite (α '' Set.Ici 0) →
    (∀ t : ℝ, 0 ≤ t → isNonnegMat (A t) ∧ hasZeroDiag (A t) ∧ isUndirectedConnected (A t)) →
    (∀ t : ℝ, 0 ≤ t → ∀ i j : Fin n, 0 < α t i j ∧ α t i j < 1 ∧ α t i j = α t j i) →
    ∀ x₀ : Fin n → ℝ,
      (∃ x : ℝ → Fin n → ℝ, isSwitchingSol (fun t => protocol2 (A t) (α t)) x ∧ x 0 = x₀) ∧
      ∀ x : ℝ → Fin n → ℝ, isSwitchingSol (fun t => protocol2 (A t) (α t)) x → x 0 = x₀ →
        (∀ j k : Fin n, Filter.Tendsto (fun t => |x t j - x t k|) Filter.atTop (nhds 0)) ∧
        ∃ tStar : ℝ, 0 ≤ tStar ∧
          ∀ t : ℝ, tStar ≤ t → ∀ j : Fin n, x t j = (∑ i : Fin n, x₀ i) / (n : ℝ)

/-- Lemma 4 (ylHorn6224): Equivalence of irreducibility, primitivity of I+A, and strong connectivity. -/
def claim_18 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (A : Matrix (Fin n) (Fin n) ℝ), isNonnegMat A →
    (isIrreducibleMat A ↔ isPosMat ((1 + A) ^ (n - 1))) ∧
    (isPosMat ((1 + A) ^ (n - 1)) ↔ isStronglyConnected A)

/- ======================================================================
   Block 1: sigPow, Lemma 2 (claim_6), Lemma 3 (claim_7), right-deriv helpers
   ====================================================================== -/

lemma sigPow_zero {α : ℝ} : sigPow α 0 = 0 := by
  simp [sigPow]

lemma finset_sum_neg_of_nonpos {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hle : ∀ i ∈ s, f i ≤ 0) {a : ι} (ha : a ∈ s) (hlt : f a < 0) :
    ∑ i ∈ s, f i < 0 := by
  have := Finset.sum_pos' (s := s) (f := fun i => -f i) (fun i hi => neg_nonneg.mpr (hle i hi)) ⟨a, ha, neg_pos.mpr hlt⟩
  rw [Finset.sum_neg_distrib] at this; linarith

private lemma alg_real_complex (r : ℝ) : (algebraMap ℝ ℂ) r = (r : ℂ) := rfl

private lemma symm_diag_lap_quad {V : Type*} [Fintype V] [DecidableEq V]
    (ω : V → ℝ) (A : Matrix V V ℝ) (s : V → ℝ) :
    dotProduct s ((Matrix.diagonal ω * graphLaplacian A).mulVec s) =
    dotProduct s (((graphLaplacian A).transpose * Matrix.diagonal ω).mulVec s) := by
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose,
    Matrix.transpose_mul, Matrix.diagonal_transpose]


lemma continuous_sum_univ {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have hadd : Continuous (fun a => f i a + ∑ j ∈ s, f j a) :=
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
    convert hadd using 1; ext a; exact Finset.sum_insert hi

lemma continuousOn_sum_univ {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {t : Set α} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun a => ∑ i ∈ s, f i a) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i s hi ih =>
    have hadd : ContinuousOn (fun a => f i a + ∑ j ∈ s, f j a) t :=
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
    convert hadd using 1; ext a; exact Finset.sum_insert hi

lemma bcf_continuous_eval {α β : Type*} [TopologicalSpace α] [PseudoMetricSpace β] (t : α) :
    Continuous (fun h : BoundedContinuousFunction α β => h t) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun f g => by
    simpa using BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) t).continuous



lemma sigPow_neg {α r : ℝ} : sigPow α (-r) = -sigPow α r := by
  unfold sigPow
  by_cases h1 : 0 < r
  · have h2 : ¬ 0 < -r := by linarith
    have h3 : -r < 0 := by linarith
    simp [h1, h2, h3]
  · by_cases h2 : r < 0
    · have h3 : 0 < -r := by linarith
      simp [h1, h2, h3]
    · have hr : r = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      subst hr; simp

lemma sigPow_pos_of_pos {α r : ℝ} (hr : 0 < r) : 0 < sigPow α r := by
  simp [sigPow, hr, Real.rpow_pos_of_pos hr]

lemma sigPow_neg_of_neg {α r : ℝ} (hr : r < 0) : sigPow α r < 0 := by
  have h1 : ¬ 0 < r := by linarith
  simp [sigPow, h1, hr, Real.rpow_pos_of_pos (by linarith : 0 < -r)]

lemma sigPow_nonneg_iff {α r : ℝ} : 0 ≤ sigPow α r ↔ 0 ≤ r := by
  constructor
  · intro h; by_contra hr; push Not at hr; linarith [sigPow_neg_of_neg hr (α := α)]
  · intro h
    rcases lt_or_eq_of_le h with hr | rfl
    · exact le_of_lt (sigPow_pos_of_pos hr)
    · simp [sigPow_zero]

lemma sigPow_pos_iff {α r : ℝ} : 0 < sigPow α r ↔ 0 < r := by
  constructor
  · intro h; by_contra hr; push Not at hr
    rcases lt_or_eq_of_le hr with hlt | heq
    · linarith [sigPow_neg_of_neg hlt (α := α)]
    · rw [heq, sigPow_zero] at h; exact lt_irrefl 0 h
  · exact sigPow_pos_of_pos

lemma sigPow_neg_iff {α r : ℝ} : sigPow α r < 0 ↔ r < 0 := by
  constructor
  · intro h; by_contra hr; push Not at hr
    linarith [(sigPow_nonneg_iff (α := α)).mpr hr]
  · exact sigPow_neg_of_neg

lemma sigPow_eq_zero_iff {α r : ℝ} : sigPow α r = 0 ↔ r = 0 := by
  constructor
  · intro h
    by_contra hr
    rcases lt_or_gt_of_ne hr with h1 | h1
    · linarith [sigPow_neg_of_neg h1 (α := α)]
    · linarith [sigPow_pos_of_pos h1 (α := α)]
  · intro h; subst h; exact sigPow_zero

lemma sigPow_mul_self {α r : ℝ} (hα : 0 < α) :
    r * sigPow α r = |r| ^ (1 + α) := by
  unfold sigPow
  by_cases h1 : 0 < r
  · simp only [h1, ↓reduceIte, abs_of_pos h1]
    rw [Real.rpow_add h1, Real.rpow_one]
  · by_cases h2 : r < 0
    · simp only [h1, h2, ↓reduceIte, abs_of_neg h2]
      rw [Real.rpow_add (by linarith : 0 < -r), Real.rpow_one]
      ring
    · have hr : r = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      subst hr
      simp [Real.zero_rpow (by linarith : (1 + α : ℝ) ≠ 0)]

lemma sigPow_sq {α r : ℝ} (hα : 0 < α) :
    (sigPow α r) ^ 2 = |r| ^ (2 * α) := by
  unfold sigPow
  by_cases h1 : 0 < r
  · simp only [h1, ↓reduceIte, abs_of_pos h1]
    rw [← Real.rpow_natCast (r ^ α) 2, ← Real.rpow_mul (le_of_lt h1)]
    congr 1; push_cast; ring
  · by_cases h2 : r < 0
    · simp only [h1, h2, ↓reduceIte, abs_of_neg h2, neg_sq]
      rw [← Real.rpow_natCast ((-r) ^ α) 2, ← Real.rpow_mul (by linarith : 0 ≤ -r)]
      congr 1; push_cast; ring
    · have hr : r = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      subst hr
      simp [Real.zero_rpow (by linarith : (2 * α : ℝ) ≠ 0)]

lemma continuous_sigPow {α : ℝ} (hα : 0 < α) : Continuous (sigPow α) := by
  rw [continuous_iff_continuousAt]
  intro r
  by_cases h1 : 0 < r
  · refine (ContinuousAt.rpow (g := fun _ : ℝ => α) continuousAt_id continuousAt_const (Or.inl (ne_of_gt h1))).congr ?_
    filter_upwards [Ioi_mem_nhds h1] with y hy
    simp [sigPow, Set.mem_Ioi.mp hy]
  · by_cases h2 : r < 0
    · have hc : ContinuousAt (fun y : ℝ => -((-y) ^ α)) r :=
        ((continuousAt_id.neg).rpow (g := fun _ : ℝ => α) continuousAt_const (Or.inl (by change -r ≠ 0; linarith))).neg
      refine hc.congr ?_
      filter_upwards [Iio_mem_nhds h2] with y hy
      have hy' : y < 0 := Set.mem_Iio.mp hy
      simp [sigPow, not_lt.mpr (le_of_lt hy'), hy']
    · have hr : r = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      subst hr
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε ^ (1 / α), Real.rpow_pos_of_pos hε _, fun y hy => ?_⟩
      simp only [Real.dist_eq, sub_zero, sigPow_zero] at hy ⊢
      have hbound : |sigPow α y| = |y| ^ α := by
        unfold sigPow
        by_cases hp : 0 < y
        · simp [hp, abs_of_pos hp, abs_of_pos (Real.rpow_pos_of_pos hp α)]
        · by_cases hn : y < 0
          · simp [hp, hn, abs_of_neg hn, abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < -y) α)]
          · have hy0 : y = 0 := le_antisymm (not_lt.mp hp) (not_lt.mp hn)
            subst hy0; simp [Real.zero_rpow (ne_of_gt hα)]
      rw [hbound]
      calc |y| ^ α < (ε ^ (1 / α)) ^ α := Real.rpow_lt_rpow (abs_nonneg y) hy hα
        _ = ε := by rw [← Real.rpow_mul (le_of_lt hε), one_div_mul_cancel (ne_of_gt hα), Real.rpow_one]

lemma hasDerivAt_abs_rpow_div {α : ℝ} (hα : 0 < α) (r : ℝ) :
    HasDerivAt (fun y : ℝ => |y| ^ (α + 1) / (α + 1)) (sigPow α r) r := by
  have hα1 : 0 < α + 1 := by linarith
  by_cases h1 : 0 < r
  · have hd : HasDerivAt (fun y : ℝ => y ^ (α + 1) / (α + 1)) (r ^ α) r := by
      have := (Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl (ne_of_gt h1))).div_const (α + 1)
      convert this using 1
      field_simp [ne_of_gt hα1]; ring
    rw [show sigPow α r = r ^ α by simp [sigPow, h1]]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h1] with y hy
    simp [abs_of_pos (Set.mem_Ioi.mp hy)]
  · by_cases h2 : r < 0
    · have hd : HasDerivAt (fun y : ℝ => (-y) ^ (α + 1) / (α + 1)) (-((-r) ^ α)) r := by
        have hneg : HasDerivAt (fun y : ℝ => -y) (-1) r := hasDerivAt_neg r
        have hp := (Real.hasDerivAt_rpow_const (x := -r) (p := α + 1) (Or.inl (by linarith))).comp r hneg
        have hpd := hp.div_const (α + 1)
        have hf_eq : (fun y : ℝ => (-y) ^ (α + 1) / (α + 1)) = ((fun x : ℝ => x ^ (α + 1)) ∘ Neg.neg) / (fun _ => α + 1) := rfl
        have hd_eq : -((-r) ^ α) = (α + 1) * (-r) ^ (α + 1 - 1) * -1 / (α + 1) := by
          rw [show α + 1 - 1 = α by ring]; field_simp [ne_of_gt hα1]
        rw [hd_eq]; exact hpd
      rw [show sigPow α r = -((-r) ^ α) by simp [sigPow, h1, h2]]
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h2] with y hy
      simp [abs_of_neg (Set.mem_Iio.mp hy)]
    · have hr : r = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      subst hr
      rw [sigPow_zero, hasDerivAt_iff_tendsto_slope_zero]
      have hsq : ∀ t : ℝ, t ≠ 0 →
          t⁻¹ • (|0 + t| ^ (α + 1) / (α + 1) - |0| ^ (α + 1) / (α + 1)) =
            (1 / (α + 1)) * (sigPow α t) := by
        intro t ht
        simp only [zero_add, abs_zero, Real.zero_rpow (ne_of_gt hα1), zero_div, sub_zero, smul_eq_mul]
        unfold sigPow
        by_cases hp : 0 < t
        · simp only [hp, ↓reduceIte, abs_of_pos hp]
          rw [Real.rpow_add hp, Real.rpow_one]
          field_simp [ne_of_gt hα1, ne_of_gt hp]
        · have hn : t < 0 := lt_of_le_of_ne (not_lt.mp hp) ht
          simp only [hp, hn, ↓reduceIte, abs_of_neg hn]
          rw [Real.rpow_add (by linarith : 0 < -t), Real.rpow_one]
          field_simp [ne_of_gt hα1, ne_of_lt hn]
      have htend : Filter.Tendsto (fun t : ℝ => (1 / (α + 1)) * sigPow α t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
        have hc : Filter.Tendsto (fun t : ℝ => (1 / (α + 1)) * sigPow α t) (nhds 0) (nhds ((1 / (α + 1)) * sigPow α 0)) :=
          ((continuous_const.mul (continuous_sigPow hα)).continuousAt).tendsto
        rw [sigPow_zero, mul_zero] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      refine htend.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hsq t (Set.mem_compl_singleton_iff.mp ht)).symm

lemma pow_sum_ineq {ι : Type*} (s : Finset ι) (ξ : ι → ℝ) (p : ℝ)
    (hξ : ∀ i ∈ s, 0 ≤ ξ i) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, ξ i) ^ p ≤ ∑ i ∈ s, (ξ i) ^ p ∧
    ∑ i ∈ s, (ξ i) ^ p ≤ (s.card : ℝ) ^ (1 - p) * (∑ i ∈ s, ξ i) ^ p := by
  set S := ∑ i ∈ s, ξ i
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg hξ
  by_cases hS0 : S = 0
  · have hzero : ∀ i ∈ s, ξ i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hξ).mp hS0
    have hsum0 : ∑ i ∈ s, (ξ i) ^ p = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hzero i hi, Real.zero_rpow (ne_of_gt hp0)]
    rw [hS0, hsum0, Real.zero_rpow (ne_of_gt hp0), mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  · have hSpos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    have hSp : 0 < S ^ p := Real.rpow_pos_of_pos hSpos p
    have hleft : S ^ p ≤ ∑ i ∈ s, (ξ i) ^ p := by
      have h1 : 1 ≤ ∑ i ∈ s, (ξ i / S) ^ p := by
        calc (1 : ℝ) = ∑ i ∈ s, ξ i / S := by rw [← Finset.sum_div, div_self (ne_of_gt hSpos)]
          _ ≤ ∑ i ∈ s, (ξ i / S) ^ p := by
            refine Finset.sum_le_sum fun i hi => ?_
            have h0 : 0 ≤ ξ i / S := div_nonneg (hξ i hi) (le_of_lt hSpos)
            have hle : ξ i / S ≤ 1 := (div_le_one hSpos).mpr (Finset.single_le_sum hξ hi)
            by_cases hz : ξ i / S = 0
            · rw [hz, Real.zero_rpow (ne_of_gt hp0)]
            · have hp' : 0 < ξ i / S := lt_of_le_of_ne h0 (Ne.symm hz)
              simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp' hle hp1
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hSp)
      rw [one_mul, Finset.sum_mul] at h2
      refine h2.trans_eq ?_
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Real.div_rpow (hξ i hi) (le_of_lt hSpos), div_mul_cancel₀ _ (ne_of_gt hSp)]
    have hright : ∑ i ∈ s, (ξ i) ^ p ≤ (s.card : ℝ) ^ (1 - p) * S ^ p := by
      have hcard_pos : 0 < (s.card : ℝ) := by
        by_contra hc
        push Not at hc
        have hce : s.card = 0 := by exact_mod_cast le_antisymm hc (Nat.cast_nonneg _)
        exact hS0 (by change ∑ i ∈ s, ξ i = 0; rw [Finset.card_eq_zero.mp hce, Finset.sum_empty])
      have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ p) :=
        Real.concaveOn_rpow (le_of_lt hp0) hp1
      have hj := hconc.le_map_sum (t := s) (w := fun _ => (s.card : ℝ)⁻¹) (p := ξ)
        (fun _ _ => inv_nonneg.mpr (le_of_lt hcard_pos))
        (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hcard_pos)])
        (fun i hi => hξ i hi)
      simp only [smul_eq_mul] at hj
      have hj' : (s.card : ℝ)⁻¹ * ∑ i ∈ s, (ξ i) ^ p ≤ ((s.card : ℝ)⁻¹ * S) ^ p := by
        rwa [Finset.mul_sum, Finset.mul_sum]
      have hmul := mul_le_mul_of_nonneg_left hj' (le_of_lt hcard_pos)
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hcard_pos), one_mul] at hmul
      refine hmul.trans_eq ?_
      rw [Real.mul_rpow (inv_nonneg.mpr (le_of_lt hcard_pos)) (le_of_lt hSpos), ← mul_assoc]
      congr 1
      rw [Real.inv_rpow (le_of_lt hcard_pos), ← Real.rpow_neg (le_of_lt hcard_pos)]
      have h1 : (s.card : ℝ) * (s.card : ℝ) ^ (-p) = (s.card : ℝ) ^ (1 - p) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (s.card : ℝ)]
        rw [← Real.rpow_add hcard_pos, sub_eq_add_neg]
      rw [h1]
    exact ⟨hleft, hright⟩

theorem prove_claim_6 : claim_6 := by
  intro n ξ p hξ hp0 hp1
  simpa [Finset.card_fin] using pow_sum_ineq Finset.univ ξ p (fun i _ => hξ i) hp0 hp1

/-- Antitonicity on [a, ∞) from continuous + nonpositive right derivative everywhere. -/
lemma antitoneOn_Ici_of_hasDerivWithinAt_nonpos {f d : ℝ → ℝ} {a : ℝ}
    (hcont : ContinuousOn f (Set.Ici a))
    (hderiv : ∀ t : ℝ, a ≤ t → HasDerivWithinAt f (d t) (Set.Ici t) t)
    (hnonpos : ∀ t : ℝ, a ≤ t → d t ≤ 0) :
    AntitoneOn f (Set.Ici a) := by
  intro x hx y hy hxy
  have hcont_xy : ContinuousOn f (Set.Icc x y) := hcont.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hx))
  have h := image_le_of_deriv_right_le_deriv_boundary (f := f) (f' := d) (B := fun _ => f x) (B' := fun _ => 0)
    hcont_xy (fun t ht => hderiv t (le_trans hx ht.1))
    le_rfl (continuousOn_const) (fun t _ => hasDerivWithinAt_const t _ (f x))
    (fun t ht => hnonpos t (le_trans hx ht.1))
  exact h ⟨hxy, le_rfl⟩

/-- Right-derivative version of Lemma 3 (finite-time Lyapunov inequality). -/
lemma finite_time_lyapunov_right (V d : ℝ → ℝ) (K α : ℝ)
    (hK : 0 < K) (hα0 : 0 < α) (hα1 : α < 1)
    (hV0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ V t)
    (hcont : ContinuousOn V (Set.Ici 0))
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt V (d t) (Set.Ici t) t)
    (hineq : ∀ t : ℝ, 0 ≤ t → d t ≤ -K * (V t) ^ α) :
    ∃ tStar : ℝ, 0 ≤ tStar ∧ tStar ≤ (V 0) ^ (1 - α) / (K * (1 - α)) ∧
      V tStar = 0 ∧ ∀ t : ℝ, tStar ≤ t → V t = 0 := by
  have hanti : AntitoneOn V (Set.Ici 0) :=
    antitoneOn_Ici_of_hasDerivWithinAt_nonpos hcont hderiv fun t ht =>
      (hineq t ht).trans (by
        have := mul_nonneg (le_of_lt hK) (Real.rpow_nonneg (hV0 t ht) α)
        linarith)
  have h1α : 0 < 1 - α := by linarith
  have hden : 0 < K * (1 - α) := mul_pos hK h1α
  set T := (V 0) ^ (1 - α) / (K * (1 - α))
  have hT_nonneg : 0 ≤ T := div_nonneg (Real.rpow_nonneg (hV0 0 le_rfl) _) (le_of_lt hden)
  have hex : ∃ tStar : ℝ, 0 ≤ tStar ∧ tStar ≤ T ∧ V tStar = 0 := by
    by_contra hno
    push Not at hno
    have hpos : ∀ t ∈ Set.Icc 0 T, 0 < V t := fun t ht =>
      lt_of_le_of_ne (hV0 t ht.1) (Ne.symm (hno t ht.1 ht.2))
    let g : ℝ → ℝ := fun t => (V t) ^ (1 - α) + K * (1 - α) * t
    have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
      ((hcont.mono Set.Icc_subset_Ici_self).rpow_const fun t ht => Or.inl (ne_of_gt (hpos t ht))).add
        (continuousOn_const.mul continuousOn_id)
    have hg_deriv : ∀ t ∈ Set.Ico 0 T,
        HasDerivWithinAt g ((1 - α) * (V t) ^ (-α) * d t + K * (1 - α)) (Set.Ici t) t := by
      intro t ht
      have hVt : 0 < V t := hpos t ⟨ht.1, le_of_lt ht.2⟩
      have hd1 : HasDerivWithinAt (fun s => (V s) ^ (1 - α)) ((1 - α) * (V t) ^ (-α) * d t) (Set.Ici t) t := by
        have hp := (Real.hasDerivAt_rpow_const (x := V t) (p := 1 - α) (Or.inl (ne_of_gt hVt))).comp_hasDerivWithinAt t (hderiv t ht.1)
        have hdeq : (1 - α) * (V t) ^ (-α) * d t = (1 - α) * (V t) ^ (1 - α - 1) * d t := by
          rw [show 1 - α - 1 = -α by ring]
        rw [hdeq]; exact hp
      have hd2 : HasDerivWithinAt (fun s => K * (1 - α) * s) (K * (1 - α)) (Set.Ici t) t := by
        simpa using (hasDerivWithinAt_id t (Set.Ici t)).const_mul (K * (1 - α))
      exact hd1.add hd2
    have hle := image_le_of_deriv_right_le_deriv_boundary
      (f := g) (f' := fun t => (1 - α) * (V t) ^ (-α) * d t + K * (1 - α))
      (B := fun _ => g 0) (B' := fun _ => 0)
      hg_cont (fun t ht => hg_deriv t ht)
      le_rfl continuousOn_const (fun t _ => hasDerivWithinAt_const t _ (g 0))
      (fun t ht => by
        have hVt : 0 < V t := hpos t ⟨ht.1, le_of_lt ht.2⟩
        have hmul := mul_le_mul_of_nonneg_left (hineq t ht.1)
          (mul_nonneg (le_of_lt h1α) (Real.rpow_nonneg (le_of_lt hVt) (-α)))
        have hcancel : (V t) ^ (-α) * (V t) ^ α = 1 := by
          rw [← Real.rpow_add hVt, neg_add_cancel, Real.rpow_zero]
        nlinarith)
    have hTle : g T ≤ g 0 := hle ⟨hT_nonneg, le_rfl⟩
    simp only [g, T, mul_zero, add_zero] at hTle
    rw [mul_div_cancel₀ _ (ne_of_gt hden)] at hTle
    have hVTr : 0 < (V T) ^ (1 - α) := Real.rpow_pos_of_pos (hpos T ⟨hT_nonneg, le_rfl⟩) _
    linarith
  obtain ⟨tStar, ht0, htT, hVt⟩ := hex
  refine ⟨tStar, ht0, htT, hVt, fun t ht => ?_⟩
  exact le_antisymm ((hanti ht0 (le_trans ht0 ht) ht).trans_eq hVt) (hV0 t (le_trans ht0 ht))

theorem prove_claim_7 : claim_7 := by
  intro V d K α hK hα0 hα1 hV0 hd h0 hineq
  have hcont : ContinuousOn V (Set.Ici 0) := by
    intro t ht
    rcases lt_or_eq_of_le (Set.mem_Ici.mp ht) with hpos | rfl
    · exact (hd t hpos).continuousAt.continuousWithinAt
    · exact h0.continuousWithinAt
  have hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt V (d t) (Set.Ici t) t := by
    intro t ht
    rcases lt_or_eq_of_le ht with hpos | rfl
    · exact (hd t hpos).hasDerivWithinAt
    · exact h0
  exact finite_time_lyapunov_right V d K α hK hα0 hα1 hV0 hcont hderiv hineq

/-- Right-derivative version of finite-time Lyapunov inequality using a uniform bound on V'(t). -/
lemma constant_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {a : ℝ}
    (hcont : ContinuousOn f (Set.Ici a))
    (hderiv : ∀ t : ℝ, a ≤ t → HasDerivWithinAt f 0 (Set.Ici t) t) :
    ∀ t : ℝ, a ≤ t → f t = f a := by
  intro t ht
  have h1 : f t ≤ f a :=
    antitoneOn_Ici_of_hasDerivWithinAt_nonpos hcont hderiv (fun _ _ => le_rfl) (a := a) (Set.mem_Ici.mpr le_rfl) ht ht
  have h2 : -f t ≤ -f a :=
    antitoneOn_Ici_of_hasDerivWithinAt_nonpos hcont.neg
      (fun s hs => by simpa using (hderiv s hs).neg) (fun _ _ => le_rfl) (a := a) (Set.mem_Ici.mpr le_rfl) ht ht
  linarith

/-- If x is continuous on [0, ∞), has right derivative d(t) everywhere on [0, ∞),
    and d(t)_i ≤ 0 whenever x(t)_i is a maximum, then max_i x(t)_i is antitone on [0, ∞). -/
lemma max_antitoneOn_of_right_deriv {n : ℕ} (hn : 0 < n)
    (x d : ℝ → Fin n → ℝ)
    (hcont : ContinuousOn x (Set.Ici 0))
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (d t) (Set.Ici t) t)
    (hmax : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin n, (∀ j : Fin n, x t j ≤ x t i) → d t i ≤ 0) :
    AntitoneOn (fun t => Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => x t i)) (Set.Ici 0) := by
  set hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  intro t₁ ht₁ t₂ ht₂ h12
  refine Finset.sup'_le hne _ fun j _ => ?_
  set M₁ := Finset.univ.sup' hne (fun i => x t₁ i)
  have hle_eps : ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, t₁ ≤ t → ∀ i : Fin n, x t i ≤ M₁ + ε * (t - t₁) := by
    intro ε hε
    by_contra hbad
    push Not at hbad
    let S : Set ℝ := {t : ℝ | t₁ ≤ t ∧ ∃ i : Fin n, M₁ + ε * (t - t₁) < x t i}
    have hSne : S.Nonempty := by obtain ⟨t, ht, i, hi⟩ := hbad; exact ⟨t, ht, i, hi⟩
    have hSbdd : BddBelow S := ⟨t₁, fun t ht => ht.1⟩
    set t₀ := sInf S
    have ht10 : t₁ ≤ t₀ := le_csInf hSne fun t ht => ht.1
    have ht0_nn : 0 ≤ t₀ := le_trans ht₁ ht10
    have hbefore : ∀ t : ℝ, t₁ ≤ t → t < t₀ → ∀ i : Fin n, x t i ≤ M₁ + ε * (t - t₁) := by
      intro t h1t htt0 i
      by_contra hgt; push Not at hgt
      have hmem : t ∈ S := ⟨h1t, i, hgt⟩
      exact not_le_of_gt htt0 (csInf_le hSbdd hmem)
    have hle_t0 : ∀ i : Fin n, x t₀ i ≤ M₁ + ε * (t₀ - t₁) := by
      intro i
      rcases eq_or_lt_of_le ht10 with heq10 | hlt
      · rw [← heq10]
        simp only [sub_self, mul_zero, add_zero]
        exact Finset.le_sup' (fun k => x t₁ k) (Finset.mem_univ i)
      · have hci : ContinuousWithinAt (fun t => x t i) (Set.Ico t₁ t₀) t₀ :=
          ((continuous_apply i).continuousAt.comp_continuousWithinAt (hcont t₀ ht0_nn)).mono
            (fun z hz => le_trans ht₁ hz.1)
        have hcr : ContinuousWithinAt (fun t => M₁ + ε * (t - t₁)) (Set.Ico t₁ t₀) t₀ :=
          (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousWithinAt
        have hIco : Set.Ico t₁ t₀ ∈ nhdsWithin t₀ (Set.Iio t₀) := Ico_mem_nhdsLT hlt
        have hci' : Filter.Tendsto (fun t => x t i) (nhdsWithin t₀ (Set.Iio t₀)) (nhds (x t₀ i)) :=
          hci.tendsto.mono_left (nhdsWithin_le_iff.mpr hIco)
        have hcr' : Filter.Tendsto (fun t => M₁ + ε * (t - t₁)) (nhdsWithin t₀ (Set.Iio t₀)) (nhds (M₁ + ε * (t₀ - t₁))) :=
          hcr.tendsto.mono_left (nhdsWithin_le_iff.mpr hIco)
        refine le_of_tendsto_of_tendsto hci' hcr' ?_
        filter_upwards [hIco] with t ht
        exact hbefore t ht.1 ht.2 i
    have hseq : ∀ k : ℕ, ∃ s ∈ S, s < t₀ + (1 : ℝ) / (k + 1 : ℕ) := by
      intro k
      have hk : (0 : ℝ) < (1 : ℝ) / (k + 1 : ℕ) := by positivity
      exact exists_lt_of_csInf_lt hSne (by linarith)
    choose s hs_mem hs_lt using hseq
    have hs_ge : ∀ k : ℕ, t₀ ≤ s k := fun k => csInf_le hSbdd (hs_mem k)
    have hs_gt : ∀ k : ℕ, t₀ < s k := by
      intro k
      rcases eq_or_lt_of_le (hs_ge k) with heq | hlt
      · obtain ⟨_, i, hi⟩ := hs_mem k
        rw [← heq] at hi
        linarith [hle_t0 i]
      · exact hlt
    have hs_tend : Filter.Tendsto s Filter.atTop (nhds t₀) := by
      have hup : Filter.Tendsto (fun k : ℕ => t₀ + (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds (t₀ + 0)) :=
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [add_zero] at hup
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hs_ge (fun k => ?_)
      simpa [one_div] using le_of_lt (hs_lt k)
    have hpick : ∀ k : ℕ, ∃ i : Fin n, M₁ + ε * (s k - t₁) < x (s k) i := fun k => (hs_mem k).2
    choose idx hidx using hpick
    obtain ⟨i₀, hi₀⟩ := Finite.exists_infinite_fiber idx
    have hinf : (idx ⁻¹' {i₀}).Infinite := Set.infinite_coe_iff.mp hi₀
    let subseq : ℕ → ℕ := Nat.nth (fun k => idx k = i₀)
    have hsub_mem : ∀ m : ℕ, idx (subseq m) = i₀ := fun m => Nat.nth_mem_of_infinite hinf m
    have hsub_tend : Filter.Tendsto (fun m => s (subseq m)) Filter.atTop (nhdsWithin t₀ (Set.Ici t₀)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hs_tend.comp (Nat.nth_strictMono hinf).tendsto_atTop,
        Filter.Eventually.of_forall fun m => hs_ge (subseq m)⟩
    have hci₀ : Filter.Tendsto (fun m => x (s (subseq m)) i₀) Filter.atTop (nhds (x t₀ i₀)) :=
      (((continuous_apply i₀).continuousAt.comp_continuousWithinAt (hcont t₀ ht0_nn)).tendsto).comp
        (hsub_tend.mono_right (nhdsWithin_mono t₀ (fun z hz => le_trans ht0_nn hz)))
    have hcr₀ : Filter.Tendsto (fun m => M₁ + ε * (s (subseq m) - t₁)) Filter.atTop (nhds (M₁ + ε * (t₀ - t₁))) :=
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousAt.tendsto.comp
        (hs_tend.comp (Nat.nth_strictMono hinf).tendsto_atTop)
    have hge_t0 : M₁ + ε * (t₀ - t₁) ≤ x t₀ i₀ :=
      le_of_tendsto_of_tendsto' hcr₀ hci₀ fun m => by
        have := hidx (subseq m)
        rw [hsub_mem m] at this
        exact le_of_lt this
    have heq_t0 : x t₀ i₀ = M₁ + ε * (t₀ - t₁) := le_antisymm (hle_t0 i₀) hge_t0
    have hdi0_le : d t₀ i₀ ≤ 0 := hmax t₀ ht0_nn i₀ fun k => (hle_t0 k).trans_eq heq_t0.symm
    have hhd : HasDerivWithinAt (fun t => x t i₀) (d t₀ i₀) (Set.Ici t₀) t₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i₀).hasFDerivAt.comp_hasDerivWithinAt t₀ (hderiv t₀ ht0_nn)
    rw [hasDerivWithinAt_iff_tendsto_slope] at hhd
    have hsub_ne : Filter.Tendsto (fun m => s (subseq m)) Filter.atTop (nhdsWithin t₀ (Set.Ici t₀ \ {t₀})) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hs_tend.comp (Nat.nth_strictMono hinf).tendsto_atTop,
        Filter.Eventually.of_forall fun m => ⟨hs_ge (subseq m), ne_of_gt (hs_gt (subseq m))⟩⟩
    have hslope_tend := hhd.comp hsub_ne
    have hslope_ge : ∀ m : ℕ, ε ≤ slope (fun t => x t i₀) t₀ (s (subseq m)) := by
      intro m
      rw [slope_def_field]
      have hpos : 0 < s (subseq m) - t₀ := sub_pos.mpr (hs_gt (subseq m))
      have hlt' : M₁ + ε * (s (subseq m) - t₁) < x (s (subseq m)) i₀ := by
        have := hidx (subseq m); rw [hsub_mem m] at this; exact this
      rw [le_div_iff₀ hpos]
      linarith
    have hge_eps : ε ≤ d t₀ i₀ := ge_of_tendsto' hslope_tend hslope_ge
    linarith
  by_contra hgt; push Not at hgt
  set δ := x t₂ j - M₁
  have hδ : 0 < δ := sub_pos.mpr hgt
  by_cases h12eq : t₂ = t₁
  · rw [h12eq] at hgt; linarith [Finset.le_sup' (fun k => x t₁ k) (Finset.mem_univ j)]
  · have hdt : 0 < t₂ - t₁ := sub_pos.mpr (lt_of_le_of_ne h12 (by intro heq; exact h12eq heq.symm))
    have := hle_eps (δ / (2 * (t₂ - t₁))) (by positivity) t₂ h12 j
    have heq : δ / (2 * (t₂ - t₁)) * (t₂ - t₁) = δ / 2 := by field_simp [ne_of_gt hdt]
    rw [heq] at this; linarith

lemma min_monotoneOn_of_right_deriv {n : ℕ} (hn : 0 < n)
    (x d : ℝ → Fin n → ℝ)
    (hcont : ContinuousOn x (Set.Ici 0))
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (d t) (Set.Ici t) t)
    (hmin : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin n, (∀ j : Fin n, x t i ≤ x t j) → 0 ≤ d t i) :
    MonotoneOn (fun t => Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => x t i)) (Set.Ici 0) := by
  set hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hanti := max_antitoneOn_of_right_deriv hn (fun t i => -x t i) (fun t i => -d t i)
    hcont.neg (fun t ht => (hderiv t ht).neg) (fun t ht i hi => by
      have := hmin t ht i fun j => by linarith [hi j]
      linarith)
  intro t₁ ht₁ t₂ ht₂ h12
  have h := hanti ht₁ ht₂ h12
  refine Finset.le_inf' hne _ fun j _ => ?_
  have hj : -x t₂ j ≤ Finset.univ.sup' hne (fun i => -x t₂ i) :=
    Finset.le_sup' (fun i => -x t₂ i) (Finset.mem_univ j)
  have h1 : Finset.univ.sup' hne (fun i => -x t₁ i) ≤ -(Finset.univ.inf' hne (fun i => x t₁ i)) :=
    Finset.sup'_le hne _ fun k _ => neg_le_neg (Finset.inf'_le (fun i => x t₁ i) (Finset.mem_univ k))
  linarith

lemma norm_antitoneOn_of_max_min {n : ℕ} (hn : 0 < n) (x : ℝ → Fin n → ℝ)
    (hmax : AntitoneOn (fun t => Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => x t i)) (Set.Ici 0))
    (hmin : MonotoneOn (fun t => Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => x t i)) (Set.Ici 0)) :
    AntitoneOn (fun t => ‖x t‖) (Set.Ici 0) := by
  set hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  intro t₁ ht₁ t₂ ht₂ h12
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (x t₁))).mpr fun i => ?_
  rw [Real.norm_eq_abs, abs_le]
  have hi_le : x t₂ i ≤ Finset.univ.sup' hne (fun k => x t₂ k) :=
    Finset.le_sup' (fun k => x t₂ k) (Finset.mem_univ i)
  have hi_ge : Finset.univ.inf' hne (fun k => x t₂ k) ≤ x t₂ i :=
    Finset.inf'_le (fun k => x t₂ k) (Finset.mem_univ i)
  have hs_le : Finset.univ.sup' hne (fun k => x t₁ k) ≤ ‖x t₁‖ :=
    Finset.sup'_le hne _ fun k _ => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x t₁) k)
  have hm_ge : -‖x t₁‖ ≤ Finset.univ.inf' hne (fun k => x t₁ k) :=
    Finset.le_inf' hne _ fun k _ => neg_le_of_abs_le (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x t₁) k)
  exact ⟨by linarith [hmin ht₁ ht₂ h12], by linarith [hmax ht₁ ht₂ h12]⟩

/- ======================================================================
   Block 2: Graph Laplacian, Hahn-Banach, Spectral, Claims 1, 2, 3, 18
   ====================================================================== -/

lemma graphLaplacian_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (x : V → ℝ) (i : V) :
    (graphLaplacian A).mulVec x i = ∑ j ∈ Finset.univ.erase i, A i j * (x i - x j) := by
  simp only [Matrix.mulVec, dotProduct, graphLaplacian, Matrix.of_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, Finset.sum_mul]
  have hsum : ∑ j ∈ Finset.univ.erase i, (if i = j then ∑ k ∈ Finset.univ.erase i, A i k else -A i j) * x j =
      ∑ j ∈ Finset.univ.erase i, -(A i j * x j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp [hne]
  rw [hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma graphLaplacian_mulVec_eq_neg {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (x : V → ℝ) (i : V) :
    (graphLaplacian A).mulVec x i = -∑ j ∈ Finset.univ.erase i, A i j * (x j - x i) := by
  rw [graphLaplacian_mulVec_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma graphLaplacian_mulVec_ones {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) : (graphLaplacian A).mulVec (fun _ => 1) = 0 := by
  ext i
  rw [graphLaplacian_mulVec_apply]
  simp

lemma graphLaplacian_quad_symm {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hS : A.IsSymm) (ξ : V → ℝ) :
    dotProduct ξ ((graphLaplacian A).mulVec ξ) =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, A i j * (ξ j - ξ i) ^ 2 := by
  have h1 : dotProduct ξ ((graphLaplacian A).mulVec ξ) =
      ∑ i : V, ∑ j : V, A i j * (ξ i * (ξ i - ξ j)) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [graphLaplacian_mulVec_apply, Finset.mul_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [sub_self, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i : V, ∑ j : V, A i j * (ξ i * (ξ i - ξ j)) =
      ∑ i : V, ∑ j : V, A i j * (ξ j * (ξ j - ξ i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : A j i = A i j := by
      have := congrArg (fun M => M i j) hS
      simpa [Matrix.transpose_apply] using this
    rw [hij]
  rw [h1]
  have hadd : (2 : ℝ) * ∑ i : V, ∑ j : V, A i j * (ξ i * (ξ i - ξ j)) =
      ∑ i : V, ∑ j : V, A i j * (ξ j - ξ i) ^ 2 := by
    rw [two_mul, h2]
    conv_lhs => rw [← h2]
    rw [h2]
    calc ∑ i : V, ∑ j : V, A i j * (ξ j * (ξ j - ξ i)) +
            ∑ i : V, ∑ j : V, A i j * (ξ j * (ξ j - ξ i))
        = ∑ i : V, ∑ j : V, A i j * (ξ i * (ξ i - ξ j)) +
            ∑ i : V, ∑ j : V, A i j * (ξ j * (ξ j - ξ i)) := by rw [← h2]
      _ = ∑ i : V, ∑ j : V, (A i j * (ξ i * (ξ i - ξ j)) + A i j * (ξ j * (ξ j - ξ i))) := by
            simp only [Finset.sum_add_distrib]
      _ = ∑ i : V, ∑ j : V, A i j * (ξ j - ξ i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith

lemma graphLaplacian_ker_const_of_spanningTree {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : isNonnegMat A) (hT : hasSpanningTree A)
    {u : V → ℝ} (hu : (graphLaplacian A).mulVec u = 0) :
    ∀ i j : V, u i = u j := by
  obtain ⟨r, hr⟩ := hT
  have hne : (Finset.univ : Finset V).Nonempty := ⟨r, Finset.mem_univ r⟩
  set m := Finset.univ.inf' hne u
  set M := Finset.univ.sup' hne u
  have hno_min : ∀ v : V, m < u v → ∀ w : V, hasPath A v w → m < u w := by
    intro v hv w hpath
    induction hpath with
    | refl => exact hv
    | @tail b c _ hbc ih =>
      by_contra hc; push Not at hc
      have hcb : u c = m := le_antisymm hc (Finset.inf'_le u (Finset.mem_univ c))
      have hne_bc : b ≠ c := by intro heq; subst heq; linarith
      have hrow : ∑ j ∈ Finset.univ.erase c, A c j * (u c - u j) = 0 := by
        simpa [graphLaplacian_mulVec_apply] using congrFun hu c
      have hterm_le : ∀ j ∈ Finset.univ.erase c, A c j * (u c - u j) ≤ 0 := fun j _ =>
        mul_nonpos_of_nonneg_of_nonpos (hA c j) (by rw [hcb]; linarith [Finset.inf'_le u (Finset.mem_univ j)])
      have hterm_lt : A c b * (u c - u b) < 0 :=
        mul_neg_of_pos_of_neg hbc (by linarith)
      have hsum_lt : ∑ j ∈ Finset.univ.erase c, A c j * (u c - u j) < 0 :=
        finset_sum_neg_of_nonpos hterm_le (Finset.mem_erase.mpr ⟨hne_bc, Finset.mem_univ b⟩) hterm_lt
      linarith
  have hno_max : ∀ v : V, u v < M → ∀ w : V, hasPath A v w → u w < M := by
    intro v hv w hpath
    have hnu : (graphLaplacian A).mulVec (-u) = 0 := by simp [Matrix.mulVec_neg, hu]
    induction hpath with
    | refl => exact hv
    | @tail b c _ hbc ih =>
      by_contra hc; push Not at hc
      have hcb : u c = M := le_antisymm (Finset.le_sup' u (Finset.mem_univ c)) hc
      have hne_bc : b ≠ c := by intro heq; subst heq; linarith
      have hrow : ∑ j ∈ Finset.univ.erase c, A c j * (u c - u j) = 0 := by
        simpa [graphLaplacian_mulVec_apply] using congrFun hu c
      have hterm_ge : ∀ j ∈ Finset.univ.erase c, 0 ≤ A c j * (u c - u j) := fun j _ =>
        mul_nonneg (hA c j) (by rw [hcb]; linarith [Finset.le_sup' u (Finset.mem_univ j)])
      have hterm_gt : 0 < A c b * (u c - u b) := mul_pos hbc (by linarith)
      have hsum_gt : 0 < ∑ j ∈ Finset.univ.erase c, A c j * (u c - u j) :=
        Finset.sum_pos' hterm_ge ⟨b, Finset.mem_erase.mpr ⟨hne_bc, Finset.mem_univ b⟩, hterm_gt⟩
      linarith
  have hmM : m = M := by
    by_contra hneq
    have hlt : m < M := lt_of_le_of_ne
      ((Finset.inf'_le u (Finset.mem_univ r)).trans (Finset.le_sup' u (Finset.mem_univ r))) hneq
    by_cases hrm : m < u r
    · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' hne u
      linarith [hno_min r hrm k (hr k)]
    · have hrM : u r < M := by linarith
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' hne u
      linarith [hno_max r hrM k (hr k)]
  intro i j
  have hi : u i = m := le_antisymm ((Finset.le_sup' u (Finset.mem_univ i)).trans_eq hmM.symm)
    (Finset.inf'_le u (Finset.mem_univ i))
  have hj : u j = m := le_antisymm ((Finset.le_sup' u (Finset.mem_univ j)).trans_eq hmM.symm)
    (Finset.inf'_le u (Finset.mem_univ j))
  rw [hi, hj]

lemma graphLaplacian_ker_const_complex {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : isNonnegMat A) (hT : hasSpanningTree A)
    {v : V → ℂ} (hv : ((graphLaplacian A).map (algebraMap ℝ ℂ)).mulVec v = 0) :
    ∃ c : ℂ, v = fun _ => c := by
  have hre : (graphLaplacian A).mulVec (fun i => (v i).re) = 0 := by
    ext i
    have h := congrArg Complex.re (congrFun hv i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, alg_real_complex,
      Pi.zero_apply, Complex.zero_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at h ⊢
    exact h
  have him : (graphLaplacian A).mulVec (fun i => (v i).im) = 0 := by
    ext i
    have h := congrArg Complex.im (congrFun hv i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, alg_real_complex,
      Pi.zero_apply, Complex.zero_im, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero] at h ⊢
    exact h
  obtain ⟨r, _⟩ := hT
  refine ⟨v r, funext fun i => Complex.ext ?_ ?_⟩
  · exact graphLaplacian_ker_const_of_spanningTree hA ⟨r, ‹_›⟩ hre i r
  · exact graphLaplacian_ker_const_of_spanningTree hA ⟨r, ‹_›⟩ him i r

lemma gersgorin_laplacian {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : isNonnegMat A)
    {μ : ℂ} (hroot : ((graphLaplacian A).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) :
    0 ≤ μ.re ∧ (μ.re = 0 → μ = 0) := by
  set L := graphLaplacian A
  set LC := L.map (algebraMap ℝ ℂ)
  have hdet : (Matrix.scalar V μ - LC).det = 0 := by
    have h := Matrix.eval_charpoly LC μ
    rw [Polynomial.IsRoot.def] at hroot
    rw [h] at hroot; exact hroot
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have heig : LC.mulVec v = μ • v := by
    have : (Matrix.scalar V μ).mulVec v - LC.mulVec v = 0 := by
      simpa [Matrix.sub_mulVec] using hv_eq
    have h1 := sub_eq_zero.mp this
    simpa [Matrix.scalar_apply, Matrix.diagonal_mulVec_single, Matrix.mulVec_diagonal] using h1.symm
  have hneV : (Finset.univ : Finset V).Nonempty := by
    by_contra hemp
    have : IsEmpty V := not_nonempty_iff.mp (fun h => hemp (Finset.univ_nonempty_iff.mpr h))
    exact hv_ne (Subsingleton.elim v 0)
  obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image Finset.univ (fun k => ‖v k‖) hneV
  have hvi_pos : 0 < ‖v i‖ := by
    by_contra hc; push Not at hc
    exact hv_ne (funext fun k => norm_le_zero_iff.mp ((hi_max k (Finset.mem_univ k)).trans hc))
  have hrow := congrFun heig i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, LC, Matrix.map_apply,
    alg_real_complex] at hrow
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrow
  have hdiff : (μ - (L i i : ℂ)) * v i = ∑ j ∈ Finset.univ.erase i, (L i j : ℂ) * v j := by
    linear_combination -hrow
  have hLii_nn : 0 ≤ L i i := by
    simp only [L, graphLaplacian, Matrix.of_apply, ↓reduceIte]
    exact Finset.sum_nonneg fun k _ => hA i k
  have hnorm_le : ‖μ - (L i i : ℂ)‖ * ‖v i‖ ≤ L i i * ‖v i‖ := by
    calc ‖μ - (L i i : ℂ)‖ * ‖v i‖ = ‖(μ - (L i i : ℂ)) * v i‖ := (norm_mul _ _).symm
      _ = ‖∑ j ∈ Finset.univ.erase i, (L i j : ℂ) * v j‖ := by rw [hdiff]
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖(L i j : ℂ) * v j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, A i j * ‖v i‖ := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hLij : L i j = -A i j := by
              simp [L, graphLaplacian, (Finset.ne_of_mem_erase hj).symm]
            rw [hLij, abs_neg, abs_of_nonneg (hA i j)]
            exact mul_le_mul_of_nonneg_left (hi_max j (Finset.mem_univ j)) (hA i j)
      _ = L i i * ‖v i‖ := by
            rw [← Finset.sum_mul]
            congr 1; simp [L, graphLaplacian]
  have hdisc : ‖μ - (L i i : ℂ)‖ ≤ L i i := le_of_mul_le_mul_right hnorm_le hvi_pos
  have hsq : (μ.re - L i i) ^ 2 + μ.im ^ 2 ≤ (L i i) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hdisc 2
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
    linarith
  have hre_nn : 0 ≤ μ.re := by nlinarith
  refine ⟨hre_nn, fun hre0 => ?_⟩
  rw [hre0] at hsq
  have him0 : μ.im = 0 := by nlinarith
  exact Complex.ext hre0 him0

lemma rootMult_zero_laplacian_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : isNonnegMat A) (hT : hasSpanningTree A) :
    Polynomial.rootMultiplicity 0 ((graphLaplacian A).map (algebraMap ℝ ℂ)).charpoly = 1 := by
  set L := graphLaplacian A
  set LC := L.map (algebraMap ℝ ℂ)
  obtain ⟨r, hr⟩ := hT
  have hne : (Finset.univ : Finset V).Nonempty := ⟨r, Finset.mem_univ r⟩
  let ones : V → ℂ := fun _ => 1
  have hones_ne : ones ≠ 0 := fun h => one_ne_zero (congrFun h r)
  have hker_eq : LinearMap.ker LC.mulVecLin = Submodule.span ℂ {ones} := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hv
      obtain ⟨c, hc⟩ := graphLaplacian_ker_const_complex hA ⟨r, hr⟩ hv
      exact ⟨c, by ext i; simp [ones, hc]⟩
    · rintro ⟨c, rfl⟩
      ext i
      have h1 := congrFun (graphLaplacian_mulVec_ones A) i
      simp only [Matrix.mulVec, dotProduct, LC, Matrix.map_apply, alg_real_complex,
        Pi.smul_apply, smul_eq_mul, ones, mul_one, Pi.zero_apply] at h1 ⊢
      have hsumc : ∑ j : V, (L i j : ℂ) = ((∑ j : V, L i j : ℝ) : ℂ) := by push_cast; rfl
      rw [← Finset.sum_mul, hsumc]
      simpa [Matrix.mulVec, dotProduct] using congrArg (fun x : ℝ => (x : ℂ) * c) h1
  have hker2 : ∀ v : V → ℂ, LC.mulVec (LC.mulVec v) = 0 → LC.mulVec v = 0 := by
    intro v hv
    obtain ⟨c, hc⟩ := graphLaplacian_ker_const_complex hA ⟨r, hr⟩ hv
    by_cases hc0 : c = 0
    · rw [hc, hc0]; rfl
    · exfalso
      let u : V → ℝ := fun i => (c⁻¹ * v i).re
      have hLu : L.mulVec u = fun _ => 1 := by
        ext i
        have hi := congrArg (fun x : ℂ => (c⁻¹ * x).re) (congrFun hc i)
        rw [inv_mul_cancel₀ hc0, Complex.one_re] at hi
        rw [← hi]
        simp only [Matrix.mulVec, dotProduct, LC, Matrix.map_apply, alg_real_complex,
          Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change L i j * (c⁻¹ * v j).re = (c⁻¹ * ((L i j : ℂ) * v j)).re
        rw [← mul_assoc, mul_comm c⁻¹ (L i j : ℂ), mul_assoc, Complex.re_ofReal_mul]
      classical
      let S : Finset V := Finset.univ.filter (fun x => isSpanningRoot A x)
      have hSne : S.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
      obtain ⟨i, hiS, hi_min⟩ := Finset.exists_min_image S u hSne
      have hrow : ∑ j ∈ Finset.univ.erase i, A i j * (u i - u j) = 1 := by
        have := congrFun hLu i
        rwa [graphLaplacian_mulVec_apply] at this
      have hle0 : ∑ j ∈ Finset.univ.erase i, A i j * (u i - u j) ≤ 0 := by
        refine Finset.sum_nonpos fun j _ => ?_
        by_cases haj : A i j = 0
        · simp [haj]
        · have hpos : 0 < A i j := lt_of_le_of_ne (hA i j) (Ne.symm haj)
          have hjS : j ∈ S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun w => ?_⟩
            have hi_root : isSpanningRoot A i := (Finset.mem_filter.mp hiS).2
            exact Relation.ReflTransGen.head hpos (hi_root w)
          exact mul_nonpos_of_nonneg_of_nonpos (hA i j) (by linarith [hi_min j hjS])
      linarith
  set K := LinearMap.ker LC.mulVecLin
  set R := LinearMap.range LC.mulVecLin
  have hdisj : Disjoint K R := by
    rw [Submodule.disjoint_def]
    intro v hvK hvR
    obtain ⟨w, rfl⟩ := hvR
    exact hker2 w hvK
  have hcompl : IsCompl K R := by
    refine ⟨hdisj, codisjoint_iff.mpr ?_⟩
    have hfin : Module.finrank ℂ R + Module.finrank ℂ K = Module.finrank ℂ (V → ℂ) :=
      LinearMap.finrank_range_add_finrank_ker LC.mulVecLin
    have hsup : Module.finrank ℂ (K ⊔ R : Submodule ℂ (V → ℂ)) = Module.finrank ℂ (V → ℂ) := by
      have := Submodule.finrank_sup_add_finrank_inf_eq K R
      rw [hdisj.eq_bot, finrank_bot, add_zero] at this
      omega
    exact Submodule.eq_top_of_finrank_eq hsup
  let e : (K × R) ≃ₗ[ℂ] (V → ℂ) := Submodule.prodEquivOfIsCompl K R hcompl
  have hK1 : Module.finrank ℂ K = 1 := by
    rw [hker_eq, finrank_span_singleton hones_ne]
  let bK : Module.Basis (Fin 1) ℂ K :=
    (Module.Basis.singleton (Fin 1) ℂ).map (LinearEquiv.ofBijective
      ((LinearMap.toSpanSingleton ℂ K ⟨ones, by rw [hker_eq]; exact Submodule.mem_span_singleton_self ones⟩))
      ⟨fun a b hab => by
          have := congrArg (fun x : K => x.1 r) hab
          simpa [ones] using this,
       fun ⟨v, hv⟩ => by
          rw [hker_eq, Submodule.mem_span_singleton] at hv
          obtain ⟨c, rfl⟩ := hv
          exact ⟨c, rfl⟩⟩)
  let bR : Module.Basis (Fin (Module.finrank ℂ R)) ℂ R := Module.finBasis ℂ R
  let b : Module.Basis (Fin 1 ⊕ Fin (Module.finrank ℂ R)) ℂ (V → ℂ) :=
    (bK.prod bR).map e
  let fR : R →ₗ[ℂ] R := LC.mulVecLin.restrict fun v _ => LinearMap.mem_range_self _ v
  have hfR_inj : Function.Injective fR := by
    rw [injective_iff_map_eq_zero]
    intro ⟨v, hvR⟩ hv0
    have hvK : v ∈ K := by
      change LC.mulVecLin v = 0
      simpa [fR] using congrArg Subtype.val hv0
    have hbot : v ∈ K ⊓ R := ⟨hvK, hvR⟩
    rw [hdisj.eq_bot] at hbot
    exact Subtype.ext (by simpa using hbot)
  have hfR_bij : Function.Bijective fR :=
    (LinearMap.injective_iff_surjective).mp hfR_inj |> fun hsurj => ⟨hfR_inj, hsurj⟩
  let B : Matrix (Fin (Module.finrank ℂ R)) (Fin (Module.finrank ℂ R)) ℂ :=
    LinearMap.toMatrix bR bR fR
  have hmat : LinearMap.toMatrix b b LC.mulVecLin = Matrix.fromBlocks 0 0 0 B := by
    have hb_inl : ∀ j1 : Fin 1, b (Sum.inl j1) = (bK j1).1 := fun j1 => by
      simp [b, Module.Basis.map_apply, Module.Basis.prod_apply, e]
    have hb_inr : ∀ j2 : Fin (Module.finrank ℂ R), b (Sum.inr j2) = (bR j2).1 := fun j2 => by
      simp [b, Module.Basis.map_apply, Module.Basis.prod_apply, e]
    have hK0 : ∀ x : K, LC.mulVecLin x.1 = 0 := fun x => x.2
    have he_inr : ∀ y : R, e.symm y.1 = (0, y) := fun y =>
      e.symm_apply_eq.mpr (by simp [e])
    ext i j
    rw [LinearMap.toMatrix_apply]
    cases i with
    | inl i1 => cases j with
      | inl j1 => rw [hb_inl j1, hK0 (bK j1), map_zero]; simp
      | inr j2 =>
        rw [hb_inr j2, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        have hmem : LC.mulVecLin (bR j2).1 ∈ R := LinearMap.mem_range_self _ _
        change ((bK.prod bR).repr (e.symm (LC.mulVecLin (bR j2).1))) (Sum.inl i1) = 0
        rw [he_inr ⟨LC.mulVecLin (bR j2).1, hmem⟩, Module.Basis.prod_repr_inl]
        simp
    | inr i2 => cases j with
      | inl j1 => rw [hb_inl j1, hK0 (bK j1), map_zero]; simp
      | inr j2 =>
        rw [hb_inr j2, Matrix.fromBlocks_apply₂₂]
        change ((bK.prod bR).repr (e.symm (fR (bR j2)).1)) (Sum.inr i2) = B i2 j2
        rw [he_inr (fR (bR j2)), Module.Basis.prod_repr_inr]
        simp [B, LinearMap.toMatrix_apply]
  have hchar : LC.charpoly = Polynomial.X * B.charpoly := by
    rw [← Matrix.charpoly_mulVecLin, ← LinearMap.charpoly_toMatrix LC.mulVecLin b, hmat,
      Matrix.charpoly_fromBlocks_zero₁₂]
    simp [Matrix.charpoly, Matrix.charmatrix]
  have hB_det : B.det ≠ 0 := by
    have hunit : IsUnit (LinearEquiv.ofBijective fR hfR_bij).toLinearMap := by
      exact isUnit_iff_exists_inv.mpr ⟨(LinearEquiv.ofBijective fR hfR_bij).symm.toLinearMap, by ext x; simp⟩
    have := LinearMap.isUnit_iff_isUnit_det (M := R) fR
    have hdu : IsUnit B.det := by
      have hd : LinearMap.det fR = B.det := (LinearMap.det_toMatrix bR fR).symm
      exact hd ▸ (LinearMap.isUnit_iff_isUnit_det fR).mp hunit
    exact hdu.ne_zero
  have hB_eval : B.charpoly.eval 0 ≠ 0 := by
    rw [Matrix.eval_charpoly]
    have : Matrix.scalar (Fin (Module.finrank ℂ R)) (0 : ℂ) - B = -B := by simp
    rw [this, Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hB_det
  rw [hchar, Polynomial.rootMultiplicity_mul (mul_ne_zero Polynomial.X_ne_zero
      (Matrix.charpoly_monic B).ne_zero),
    show (Polynomial.X : Polynomial ℂ) = Polynomial.X - Polynomial.C 0 by simp,
    Polynomial.rootMultiplicity_X_sub_C_self,
    Polynomial.rootMultiplicity_eq_zero (p := B.charpoly) hB_eval]

/-- Hahn-Banach proof of Lemma 1(iii): strongly connected graph has positive left null vector ω^T L(A) = 0. -/
lemma strongly_connected_left_null {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : isNonnegMat A) (hSC : isStronglyConnected A) :
    ∃ ω : V → ℝ, (∀ i, 0 < ω i) ∧ ∀ j : V, ∑ i : V, ω i * graphLaplacian A i j = 0 := by
  set L := graphLaplacian A
  let P : Set (V → ℝ) := {y | ∀ i : V, 0 < y i}
  let W : Submodule ℝ (V → ℝ) := LinearMap.range L.mulVecLin
  have hP_conv : Convex ℝ P := fun x hx y hy a b ha hb hab i => by
    have : 0 < a * x i + b * y i := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1, zero_mul, zero_add, one_mul]; exact hy i
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx i)) (mul_nonneg hb (le_of_lt (hy i)))
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
  have hP_open : IsOpen P := by
    have : P = Set.pi Set.univ (fun _ : V => Set.Ioi (0 : ℝ)) := by ext y; simp [P]
    rw [this]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi)
  have hdisj : Disjoint P (W : Set (V → ℝ)) := by
    rw [Set.disjoint_left]
    intro y hyP hyW
    obtain ⟨v, rfl⟩ := hyW
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
    have hpos : 0 < ∑ j ∈ Finset.univ.erase i, A i j * (v i - v j) := by
      have h1 : 0 < L.mulVec v i := hyP i
      rwa [graphLaplacian_mulVec_apply] at h1
    have hle : ∑ j ∈ Finset.univ.erase i, A i j * (v i - v j) ≤ 0 :=
      Finset.sum_nonpos fun j _ =>
        mul_nonpos_of_nonneg_of_nonpos (hA i j) (by linarith [hi j (Finset.mem_univ j)])
    linarith
  obtain ⟨f, u, hfuP, hfuW⟩ := geometric_hahn_banach_open hP_conv hP_open W.convex hdisj
  have hu_le0 : u ≤ 0 := by simpa using hfuW 0 W.zero_mem
  have hfW0 : ∀ w ∈ W, f w = 0 := by
    intro w hw
    by_contra hne
    have h1 := hfuW (((u - 1) / f w) • w) (W.smul_mem _ hw)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h1
    linarith
  let ω : V → ℝ := fun i => -(f (Pi.single i 1))
  have hf_eq : ∀ y : V → ℝ, f y = -∑ i : V, ω i * y i := by
    intro y
    have hdecomp : y = ∑ i : V, y i • Pi.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hdecomp]
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ω, map_smul, smul_eq_mul, mul_comm]
  have hωL : ∀ j : V, ∑ i : V, ω i * L i j = 0 := by
    intro j
    have hmem : L.mulVec (Pi.single j 1) ∈ W := LinearMap.mem_range_self _ _
    have := hfW0 _ hmem
    rw [hf_eq] at this
    have : ∑ i : V, ω i * L.mulVec (Pi.single j 1) i = 0 := by linarith
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  have hω_nn : ∀ i : V, 0 ≤ ω i := by
    intro i
    by_contra hneg; push Not at hneg
    have hsum_pos : ∀ ε : ℝ, 0 < ε → 0 < ∑ k : V, ω k * (if k = i then (1 : ℝ) else ε) := by
      intro ε hε
      let y : V → ℝ := fun k => if k = i then 1 else ε
      have hyP : y ∈ P := fun k => by by_cases hk : k = i <;> simp [y, hk, hε]
      have hlt := hfuP y hyP
      have hfy : f y < 0 := lt_of_lt_of_le hlt hu_le0
      rw [hf_eq] at hfy; linarith
    set S := ∑ k ∈ Finset.univ.erase i, |ω k|
    have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => abs_nonneg _
    set ε := (-ω i) / (2 * (S + 1))
    have hε : 0 < ε := div_pos (by linarith) (by linarith)
    have hp := hsum_pos ε hε
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hp
    simp only [↓reduceIte, mul_one] at hp
    have hrest : ∑ k ∈ Finset.univ.erase i, ω k * (if k = i then (1 : ℝ) else ε) ≤ S * ε := by
      calc ∑ k ∈ Finset.univ.erase i, ω k * (if k = i then (1 : ℝ) else ε)
          = ∑ k ∈ Finset.univ.erase i, ω k * ε :=
            Finset.sum_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
        _ ≤ ∑ k ∈ Finset.univ.erase i, |ω k| * ε :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (le_abs_self _) (le_of_lt hε)
        _ = S * ε := (Finset.sum_mul _ _ _).symm
    have hbound : S * ε ≤ (-ω i) / 2 := by
      have : S / (S + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have heq : S * ε = (S / (S + 1)) * ((-ω i) / 2) := by
        simp only [ε]; field_simp [show S + 1 ≠ 0 by linarith]
      rw [heq]; nlinarith
    linarith
  have hex_pos : ∃ k : V, 0 < ω k := by
    have h1 : (fun _ : V => (1 : ℝ)) ∈ P := fun _ => one_pos
    have hlt := hfuP _ h1
    have hfy : f (fun _ => 1) < 0 := lt_of_lt_of_le hlt hu_le0
    rw [hf_eq] at hfy
    have hsum : 0 < ∑ i : V, ω i := by simpa using hfy
    by_contra hno; push Not at hno
    linarith [Finset.sum_nonpos (s := Finset.univ) (fun i _ => hno i)]
  obtain ⟨k, hk⟩ := hex_pos
  have hω_pos : ∀ j : V, 0 < ω j := by
    intro j
    by_contra hle; push Not at hle
    have hj0 : ω j = 0 := le_antisymm hle (hω_nn j)
    have hjk : j ≠ k := by intro heq; subst heq; linarith
    have hprop : ∀ y : V, hasPath A j y → ω y = 0 := by
      intro y hpath
      induction hpath with
      | refl => exact hj0
      | @tail b c _ hbc ih =>
        by_cases hbc_eq : b = c
        · rw [← hbc_eq]; exact ih
        · have hrow := hωL b
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at hrow
          rw [ih, zero_mul, zero_add] at hrow
          have hsum0 : ∑ i ∈ Finset.univ.erase b, ω i * A i b = 0 := by
            have : ∑ i ∈ Finset.univ.erase b, ω i * L i b = -∑ i ∈ Finset.univ.erase b, ω i * A i b := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i hi => ?_
              simp [L, graphLaplacian, Finset.ne_of_mem_erase hi]
            linarith
          have hterm0 : ω c * A c b = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hω_nn i) (hA i b))).mp hsum0
              c (Finset.mem_erase.mpr ⟨Ne.symm hbc_eq, Finset.mem_univ c⟩)
          exact (mul_eq_zero.mp hterm0).resolve_right (ne_of_gt hbc)
    linarith [hprop k (hSC j k hjk)]
  exact ⟨ω, hω_pos, hωL⟩

/-- Spectral quadratic form helpers for a symmetric graph Laplacian. -/
lemma spectral_quad_bounds {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : isNonnegMat A) (hc : isUndirectedConnected A) :
    let L := graphLaplacian A
    let hL := isHermitian_graphLaplacian hc.1
    let lam2 := symEigAsc L hL ⟨1, by omega⟩
    let lamn := symEigAsc L hL ⟨n - 1, by omega⟩
    0 < lam2 ∧ lam2 ≤ lamn ∧
    (∀ ξ : Fin n → ℝ, ∑ i : Fin n, ξ i = 0 →
      lam2 * dotProduct ξ ξ ≤ dotProduct ξ (L.mulVec ξ) ∧
      dotProduct ξ (L.mulVec ξ) ≤ lamn * dotProduct ξ ξ) ∧
    (∃ ξ : Fin n → ℝ, ξ ≠ 0 ∧ ∑ i : Fin n, ξ i = 0 ∧
      dotProduct ξ (L.mulVec ξ) / dotProduct ξ ξ = lam2) ∧
    (∀ x : Fin n → ℝ,
      lam2 * dotProduct x (L.mulVec x) ≤ dotProduct (L.mulVec x) (L.mulVec x) ∧
      dotProduct (L.mulVec x) (L.mulVec x) ≤ lamn * dotProduct x (L.mulVec x)) := by
  set L := graphLaplacian A
  set hL := isHermitian_graphLaplacian hc.1
  set lam2 := symEigAsc L hL ⟨1, by omega⟩
  set lamn := symEigAsc L hL ⟨n - 1, by omega⟩
  let e := hL.eigenvectorBasis
  let ev : Fin n → ℝ := hL.eigenvalues
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  let σ : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hev_σ : ∀ j : Fin (Fintype.card (Fin n)), ev (σ j) = hL.eigenvalues₀ j := by
    intro j; simp [ev, σ, Matrix.IsHermitian.eigenvalues]
  have hord : ∀ k : Fin n, hL.eigenvalues₀ ((finCongr hcard.symm) k.rev) = symEigAsc L hL k :=
    fun _ => rfl
  have hev_nonneg : ∀ k : Fin n, 0 ≤ ev k := by
    intro k
    have hmul : L.mulVec (⇑(e k)) = ev k • (⇑(e k)) := hL.mulVec_eigenvectorBasis k
    have hnorm : dotProduct (⇑(e k)) (⇑(e k)) = 1 := by
      have := e.orthonormal.1 k
      rw [EuclideanSpace.norm_eq] at this
      have hsq := congrArg (· ^ 2) this
      simp only [one_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.norm_eq_abs, sq_abs] at hsq
      simpa [dotProduct, sq] using hsq
    have hquad : 0 ≤ dotProduct (⇑(e k)) (L.mulVec (⇑(e k))) := by
      rw [graphLaplacian_quad_symm hc.1]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (sq_nonneg _))
    rw [hmul, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at hquad
    exact hquad
  have hspanT : hasSpanningTree A := ⟨⟨0, by omega⟩, fun v => by
    by_cases hv : v = ⟨0, by omega⟩
    · subst hv; exact Relation.ReflTransGen.refl
    · exact hc.2 _ _ (Ne.symm hv)⟩
  have hdot_e : ∀ (ξ : Fin n → ℝ) (k : Fin n),
      dotProduct (⇑(e k)) ξ = @inner ℝ _ _ (e k) (WithLp.toLp 2 ξ) := by
    intro ξ k
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hcoord_sq : ∀ ξ : Fin n → ℝ,
      dotProduct ξ ξ = ∑ k : Fin n, (dotProduct (⇑(e k)) ξ) ^ 2 := by
    intro ξ
    have hparseval := e.sum_sq_norm_inner_right (WithLp.toLp 2 ξ)
    simp only [Real.norm_eq_abs, sq_abs] at hparseval
    have h1 : ∑ k : Fin n, (dotProduct (⇑(e k)) ξ) ^ 2 = ‖WithLp.toLp 2 ξ‖ ^ 2 := by
      rw [← hparseval]
      refine Finset.sum_congr rfl fun k _ => by rw [hdot_e]
    rw [h1, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [Real.norm_eq_abs, dotProduct, sq]
    exact Finset.sum_congr rfl fun i _ => by rw [abs_mul_abs_self]
  have hcoord_L : ∀ ξ : Fin n → ℝ,
      dotProduct ξ (L.mulVec ξ) = ∑ k : Fin n, ev k * (dotProduct (⇑(e k)) ξ) ^ 2 := by
    intro ξ
    have hdecomp : WithLp.toLp 2 ξ = ∑ k : Fin n, (@inner ℝ _ _ (e k) (WithLp.toLp 2 ξ)) • e k :=
      (e.sum_repr' (WithLp.toLp 2 ξ)).symm
    have hxi : ξ = ∑ k : Fin n, (dotProduct (⇑(e k)) ξ) • (⇑(e k)) := by
      ext i
      have := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) hdecomp
      simpa [hdot_e, Finset.sum_apply, Pi.smul_apply] using this
    have hLxi : L.mulVec ξ = ∑ k : Fin n, (ev k * dotProduct (⇑(e k)) ξ) • (⇑(e k)) := by
      conv_lhs => rw [hxi]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mulVec_smul, hL.mulVec_eigenvectorBasis k, smul_smul, mul_comm]
    rw [hLxi]
    conv_lhs => arg 1; rw [hxi]
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dotProduct_sum, Finset.sum_eq_single k]
    · have hnorm : dotProduct (⇑(e k)) (⇑(e k)) = 1 := by
        have := e.orthonormal.1 k
        rw [EuclideanSpace.norm_eq] at this
        have hsq := congrArg (· ^ 2) this
        simp only [one_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.norm_eq_abs] at hsq
        simpa [dotProduct, sq, abs_mul_abs_self] using hsq
      rw [smul_dotProduct, dotProduct_smul, hnorm]; simp [smul_eq_mul]; ring
    · intro j _ hjk
      have horth : dotProduct (⇑(e k)) (⇑(e j)) = 0 := by
        have h0 : @inner ℝ _ _ (e j) (e k) = 0 := e.orthonormal.2 hjk
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
        simpa using h0
      rw [smul_dotProduct, dotProduct_smul, horth]; simp
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hcoord_L2 : ∀ ξ : Fin n → ℝ,
      dotProduct (L.mulVec ξ) (L.mulVec ξ) = ∑ k : Fin n, (ev k) ^ 2 * (dotProduct (⇑(e k)) ξ) ^ 2 := by
    intro ξ
    rw [hcoord_sq (L.mulVec ξ)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsym : dotProduct (⇑(e k)) (L.mulVec ξ) = ev k * dotProduct (⇑(e k)) ξ := by
      have h1 : dotProduct (⇑(e k)) (L.mulVec ξ) = dotProduct (L.transpose.mulVec (⇑(e k))) ξ := by
        rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      have htr : L.transpose = L := by
        ext i j; simpa [Matrix.conjTranspose_apply] using congrArg (fun M => M i j) hL
      rw [h1, htr, hL.mulVec_eigenvectorBasis k, smul_dotProduct, smul_eq_mul]
    rw [hsym]; ring
  -- Characterize eigenvalues via sorted eigenvalues₀
  let idx₀ := (finCongr hcard.symm) (⟨n - 1, by omega⟩ : Fin n)
  let idx₁ := (finCongr hcard.symm) (⟨n - 2, by omega⟩ : Fin n)
  let idxN := (finCongr hcard.symm) (⟨0, by omega⟩ : Fin n)
  have hlam2_eq : lam2 = hL.eigenvalues₀ idx₁ := by
    simp only [lam2, symEigAsc, idx₁, Fin.rev]
  have hlamn_eq : lamn = hL.eigenvalues₀ idxN := by
    simp only [lamn, symEigAsc, idxN, Fin.rev]
    congr 1; ext; simp; omega
  have huniq_zero : ∀ k₁ k₂ : Fin n, ev k₁ = 0 → ev k₂ = 0 → k₁ = k₂ := by
    intro k₁ k₂ h1 h2
    by_contra hne
    have hm1 : L.mulVec (⇑(e k₁)) = 0 := by
      calc L.mulVec (⇑(e k₁)) = ev k₁ • (⇑(e k₁)) := hL.mulVec_eigenvectorBasis k₁
        _ = 0 := by rw [h1, zero_smul]
    have hm2 : L.mulVec (⇑(e k₂)) = 0 := by
      calc L.mulVec (⇑(e k₂)) = ev k₂ • (⇑(e k₂)) := hL.mulVec_eigenvectorBasis k₂
        _ = 0 := by rw [h2, zero_smul]
    have hc1 := graphLaplacian_ker_const_of_spanningTree hA hspanT hm1
    have hc2 := graphLaplacian_ker_const_of_spanningTree hA hspanT hm2
    set c₁ := (e k₁).ofLp ⟨0, by omega⟩
    set c₂ := (e k₂).ofLp ⟨0, by omega⟩
    have hc1_ne : c₁ ≠ 0 := by
      intro h0
      have he0 : e k₁ = 0 := by ext i; change (e k₁).ofLp i = 0; rw [hc1 i ⟨0, by omega⟩]; exact h0
      have hn1 := e.orthonormal.1 k₁; rw [he0, norm_zero] at hn1; linarith
    have hc2_ne : c₂ ≠ 0 := by
      intro h0
      have he0 : e k₂ = 0 := by ext i; change (e k₂).ofLp i = 0; rw [hc2 i ⟨0, by omega⟩]; exact h0
      have hn2 := e.orthonormal.1 k₂; rw [he0, norm_zero] at hn2; linarith
    have horth : dotProduct (⇑(e k₁)) (⇑(e k₂)) = 0 := by
      have h0 : @inner ℝ _ _ (e k₁) (e k₂) = 0 := e.orthonormal.2 hne
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
      simpa [dotProduct_comm] using h0
    have hprod : dotProduct (⇑(e k₁)) (⇑(e k₂)) = (n : ℝ) * (c₁ * c₂) := by
      simp only [dotProduct]
      calc ∑ i : Fin n, e k₁ i * e k₂ i
          = ∑ _i : Fin n, c₁ * c₂ := Finset.sum_congr rfl fun i _ => by rw [hc1 i _, hc2 i _]
        _ = (n : ℝ) * (c₁ * c₂) := by simp [Finset.sum_const, nsmul_eq_mul]
    rw [hprod] at horth
    have hnpos : (n : ℝ) ≠ 0 := by positivity
    exact (mul_ne_zero hnpos (mul_ne_zero hc1_ne hc2_ne)) horth
  have hzero_exists : ∃ k₀ : Fin n, ev k₀ = 0 := by
    by_contra hno; push Not at hno
    have hL1 := graphLaplacian_mulVec_ones A
    have hq := hcoord_L (fun _ => 1)
    rw [hL1, dotProduct_zero] at hq
    have hsum0 : ∑ k : Fin n, ev k * (dotProduct (⇑(e k)) (fun _ => 1)) ^ 2 = 0 := hq.symm
    have hall : ∀ k : Fin n, dotProduct (⇑(e k)) (fun _ => 1) = 0 := by
      intro k
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        mul_nonneg (hev_nonneg j) (sq_nonneg _))).mp hsum0 k (Finset.mem_univ k)
      have hev_ne : ev k ≠ 0 := hno k
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_left hev_ne)
    have hsq := hcoord_sq (fun _ => 1)
    simp only [hall, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero] at hsq
    simp only [dotProduct, mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsq
    have : (n : ℝ) = 0 := hsq
    exact (by positivity : (n : ℝ) ≠ 0) this
  obtain ⟨k₀, hk₀⟩ := hzero_exists
  have hk₀_const : ∀ i : Fin n, e k₀ i = e k₀ ⟨0, by omega⟩ := fun i =>
    graphLaplacian_ker_const_of_spanningTree hA hspanT (by
      calc L.mulVec (⇑(e k₀)) = ev k₀ • (⇑(e k₀)) := hL.mulVec_eigenvectorBasis k₀
        _ = 0 := by rw [hk₀, zero_smul]) i ⟨0, by omega⟩
  have hc0_ne : e k₀ ⟨0, by omega⟩ ≠ 0 := by
    intro h0
    have he0 : e k₀ = 0 := by ext i; rw [hk₀_const i, h0]; rfl
    have hn1 := e.orthonormal.1 k₀; rw [he0, norm_zero] at hn1; linarith
  have hsum_iff : ∀ ξ : Fin n → ℝ, ∑ i : Fin n, ξ i = 0 ↔ dotProduct (⇑(e k₀)) ξ = 0 := by
    intro ξ
    have : dotProduct (⇑(e k₀)) ξ = e k₀ ⟨0, by omega⟩ * ∑ i : Fin n, ξ i := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hk₀_const i]
    rw [this, mul_eq_zero]
    exact ⟨Or.inr, fun h => h.resolve_left hc0_ne⟩
  have hidx0_val : hL.eigenvalues₀ idx₀ = 0 := by
    have hle : hL.eigenvalues₀ idx₀ ≤ hL.eigenvalues₀ (σ.symm k₀) :=
      hL.eigenvalues₀_antitone (by
        change (σ.symm k₀).1 ≤ n - 1
        have := (σ.symm k₀).2; omega)
    have hk0' : hL.eigenvalues₀ (σ.symm k₀) = 0 := by rw [← hev_σ (σ.symm k₀), σ.apply_symm_apply, hk₀]
    have hnn : 0 ≤ hL.eigenvalues₀ idx₀ := by rw [← hev_σ idx₀]; exact hev_nonneg (σ idx₀)
    linarith
  have hσ_idx0 : σ idx₀ = k₀ := huniq_zero (σ idx₀) k₀ (by rw [hev_σ idx₀, hidx0_val]) hk₀
  have hev_ge_lam2 : ∀ k : Fin n, k ≠ k₀ → lam2 ≤ ev k := by
    intro k hk
    have hj_ne : σ.symm k ≠ idx₀ := fun heq => hk (by rw [← σ.apply_symm_apply k, heq, hσ_idx0])
    have hj_le : σ.symm k ≤ idx₁ := by
      change (σ.symm k).1 ≤ n - 2
      have h1 : (σ.symm k).1 < n := by have := (σ.symm k).2; omega
      have h2 : (σ.symm k).1 ≠ n - 1 := fun h => hj_ne (Fin.ext h)
      omega
    rw [hlam2_eq, ← σ.apply_symm_apply k, hev_σ (σ.symm k)]
    exact hL.eigenvalues₀_antitone hj_le
  have hev_le_lamn : ∀ k : Fin n, ev k ≤ lamn := by
    intro k
    rw [hlamn_eq, ← σ.apply_symm_apply k, hev_σ (σ.symm k)]
    exact hL.eigenvalues₀_antitone (Nat.zero_le _)
  have hlam2_pos : 0 < lam2 := by
    rw [hlam2_eq, ← hev_σ idx₁]
    have hne : σ idx₁ ≠ k₀ := fun heq => by
      have : idx₁ = idx₀ := σ.injective (heq.trans hσ_idx0.symm)
      have := congrArg Fin.val this; simp [idx₁, idx₀] at this; omega
    exact lt_of_le_of_ne (hev_nonneg (σ idx₁)) (Ne.symm fun h0 => hne (huniq_zero _ _ h0 hk₀))
  have hlam2_le_lamn : lam2 ≤ lamn := by
    rw [hlam2_eq, hlamn_eq]
    exact hL.eigenvalues₀_antitone (Nat.zero_le _)
  have hbounds : ∀ ξ : Fin n → ℝ, ∑ i : Fin n, ξ i = 0 →
      lam2 * dotProduct ξ ξ ≤ dotProduct ξ (L.mulVec ξ) ∧
      dotProduct ξ (L.mulVec ξ) ≤ lamn * dotProduct ξ ξ := by
    intro ξ hξ
    have hc0 : dotProduct (⇑(e k₀)) ξ = 0 := (hsum_iff ξ).mp hξ
    rw [hcoord_sq ξ, hcoord_L ξ, Finset.mul_sum, Finset.mul_sum]
    constructor
    · refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : k = k₀
      · subst hk; simp [hc0]
      · exact mul_le_mul_of_nonneg_right (hev_ge_lam2 k hk) (sq_nonneg _)
    · refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hev_le_lamn k) (sq_nonneg _)
  have hatt : ∃ ξ : Fin n → ℝ, ξ ≠ 0 ∧ ∑ i : Fin n, ξ i = 0 ∧
      dotProduct ξ (L.mulVec ξ) / dotProduct ξ ξ = lam2 := by
    let k₁ := σ idx₁
    have hev1 : ev k₁ = lam2 := by rw [hlam2_eq, hev_σ idx₁]
    have hk₁_ne : k₁ ≠ k₀ := fun h => by rw [h, hk₀] at hev1; linarith
    refine ⟨⇑(e k₁), ?_, ?_, ?_⟩
    · intro h0
      have hn1 := e.orthonormal.1 k₁
      have : e k₁ = 0 := WithLp.toLp_injective 2 (by simpa using h0)
      rw [this, norm_zero] at hn1; linarith
    · rw [hsum_iff]
      have h0 : @inner ℝ _ _ (e k₀) (e k₁) = 0 := e.orthonormal.2 hk₁_ne.symm
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
      simpa [dotProduct_comm] using h0
    · have hnorm : dotProduct (⇑(e k₁)) (⇑(e k₁)) = 1 := by
        have := e.orthonormal.1 k₁
        rw [EuclideanSpace.norm_eq] at this
        have hsq := congrArg (· ^ 2) this
        simp only [one_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.norm_eq_abs, sq_abs] at hsq
        simpa [dotProduct, sq] using hsq
      rw [hL.mulVec_eigenvectorBasis k₁, dotProduct_smul, smul_eq_mul, hnorm, mul_one, div_one]
      exact hev1
  have hL2_bounds : ∀ x : Fin n → ℝ,
      lam2 * dotProduct x (L.mulVec x) ≤ dotProduct (L.mulVec x) (L.mulVec x) ∧
      dotProduct (L.mulVec x) (L.mulVec x) ≤ lamn * dotProduct x (L.mulVec x) := by
    intro x
    rw [hcoord_L x, hcoord_L2 x, Finset.mul_sum, Finset.mul_sum]
    constructor
    · refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : k = k₀
      · subst hk; simp [hk₀]
      · have hle := mul_le_mul_of_nonneg_right (hev_ge_lam2 k hk) (mul_nonneg (hev_nonneg k) (sq_nonneg (dotProduct (⇑(e k)) x)))
        linarith
    · refine Finset.sum_le_sum fun k _ => ?_
      have hle := mul_le_mul_of_nonneg_right (hev_le_lamn k) (mul_nonneg (hev_nonneg k) (sq_nonneg (dotProduct (⇑(e k)) x)))
      linarith
  exact ⟨hlam2_pos, hlam2_le_lamn, hbounds, hatt, hL2_bounds⟩

theorem prove_claim_1 : claim_1 := by
  intro n hn A hA
  set L := graphLaplacian A
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨⟨graphLaplacian_mulVec_ones A, ⟨fun _ => 1, fun h => one_ne_zero (congrFun h ⟨0, hn⟩),
      graphLaplacian_mulVec_ones A⟩⟩, ?_, ?_, ?_⟩
  · intro hT
    refine ⟨rootMult_zero_laplacian_eq_one hA hT, fun μ hμ hroot => ?_⟩
    obtain ⟨hre, hzero⟩ := gersgorin_laplacian hA hroot
    exact lt_of_le_of_ne hre (Ne.symm fun h0 => hμ (hzero h0))
  · exact strongly_connected_left_null hA
  · intro hc
    have hq := graphLaplacian_quad_symm hc.1
    have hpsd : L.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨isHermitian_graphLaplacian hc.1, fun x => ?_⟩
      simp only [star_trivial, L]
      rw [hq]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (sq_nonneg _))
    have heigs : ∀ μ : ℂ, (L.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.im = 0 ∧ 0 ≤ μ.re := by
      intro μ hroot
      have hre := (gersgorin_laplacian hA hroot).1
      set LC := L.map (algebraMap ℝ ℂ)
      have hdet : (Matrix.scalar (Fin n) μ - LC).det = 0 := by
        have h := Matrix.eval_charpoly LC μ
        rw [Polynomial.IsRoot.def] at hroot
        rw [h] at hroot; exact hroot
      obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      have heig : LC.mulVec v = μ • v := by
        have h1 : (Matrix.scalar (Fin n) μ).mulVec v - LC.mulVec v = 0 := by
          simpa [Matrix.sub_mulVec] using hv_eq
        simpa [Matrix.scalar_apply, Matrix.mulVec_diagonal] using (sub_eq_zero.mp h1).symm
      have hHermC : LC.IsHermitian := by
        ext i j
        simp only [Matrix.conjTranspose_apply, LC, Matrix.map_apply, alg_real_complex,
          Complex.star_def, Complex.conj_ofReal]
        exact congrArg Complex.ofReal (by simpa [Matrix.conjTranspose_apply] using congrArg (fun M => M i j) (isHermitian_graphLaplacian hc.1))
      have hval : star v ⬝ᵥ (LC.mulVec v) = μ * (star v ⬝ᵥ v) := by
        rw [heig, dotProduct_smul, smul_eq_mul]
      have hconj : star (star v ⬝ᵥ (LC.mulVec v)) = star v ⬝ᵥ (LC.mulVec v) := by
        calc star (star v ⬝ᵥ (LC.mulVec v))
            = star (LC.mulVec v) ⬝ᵥ v := by
                simp [dotProduct, Finset.sum_comm, mul_comm]
          _ = star v ⬝ᵥ (LC.conjTranspose.mulVec v) := by
                rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, dotProduct_comm]
          _ = star v ⬝ᵥ (LC.mulVec v) := by rw [hHermC.eq]
      have hvv_pos : 0 < (star v ⬝ᵥ v).re := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
        have hnn : ∀ i : Fin n, 0 ≤ ((starRingEnd ℂ) (v i) * v i).re := fun i => by
          rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
          have h1 := mul_self_nonneg (v i).re
          have h2 := mul_self_nonneg (v i).im
          linarith
        obtain ⟨k, hk⟩ : ∃ k : Fin n, v k ≠ 0 := by
          by_contra h; push Not at h; exact hv_ne (funext h)
        refine Finset.sum_pos' (fun i _ => hnn i) ⟨k, Finset.mem_univ k, ?_⟩
        rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        have := Complex.normSq_pos.mpr hk
        simp [Complex.normSq_apply] at this; linarith
      have hvv_im : (star v ⬝ᵥ v).im = 0 := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.im_sum]
        refine Finset.sum_eq_zero fun i _ => by
          rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
      have him_eq : (star v ⬝ᵥ (LC.mulVec v)).im = 0 := by
        have := congrArg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im] at this
        linarith
      rw [hval, Complex.mul_im, hvv_im, mul_zero, zero_add] at him_eq
      exact ⟨(mul_eq_zero.mp him_eq).resolve_right (ne_of_gt hvv_pos), hre⟩
    refine ⟨hq, hpsd, heigs, fun hn2 => ?_⟩
    obtain ⟨hlam2, _, hbounds, hatt, _⟩ := spectral_quad_bounds hn2 hA hc
    refine ⟨hlam2, ?_, hatt, fun ξ hξ => (hbounds ξ hξ).1⟩
    intro ξ hξ hsum
    have hdot_pos : 0 < dotProduct ξ ξ := by
      obtain ⟨k, hk⟩ : ∃ k : Fin n, ξ k ≠ 0 := by
        by_contra h; push Not at h; exact hξ (funext h)
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg (ξ i)) ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
    exact (le_div_iff₀ hdot_pos).mpr (hbounds ξ hsum).1

theorem prove_claim_2 : claim_2 := by
  intro n hn A ω hA hSC hω hωL
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set W := Matrix.diagonal ω * A + A.transpose * Matrix.diagonal ω
  set M := Matrix.diagonal ω * graphLaplacian A + (graphLaplacian A).transpose * Matrix.diagonal ω
  have hW_nn : isNonnegMat W := fun i j => by
    simp only [W, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]
    exact add_nonneg (mul_nonneg (le_of_lt (hω i)) (hA i j)) (mul_nonneg (hA j i) (le_of_lt (hω j)))
  have hW_symm : W.IsSymm := by
    ext i j
    simp only [W, Matrix.transpose_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have hcol_eq : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, ω i * A i j =
      ∑ j ∈ Finset.univ.erase i, A j i * ω j := by
    intro i
    have h := hωL i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
    have hd : graphLaplacian A i i = ∑ k ∈ Finset.univ.erase i, A i k := by simp [graphLaplacian]
    rw [hd, Finset.mul_sum] at h
    have hrest : ∑ j ∈ Finset.univ.erase i, ω j * graphLaplacian A j i =
        -∑ j ∈ Finset.univ.erase i, A j i * ω j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [graphLaplacian, Finset.ne_of_mem_erase hj]; ring
    linarith
  have hM_eq : M = graphLaplacian W := by
    ext i j
    simp only [M, W, graphLaplacian, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      have h1 : ∑ x ∈ Finset.univ.erase i, A i x * ω i = ∑ x ∈ Finset.univ.erase i, ω i * A i x :=
        Finset.sum_congr rfl fun x _ => mul_comm _ _
      linarith [hcol_eq i, h1]
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      ring
  have hW_sc : isStronglyConnected W := by
    intro u v huv
    have hpath := hSC u v huv
    clear huv
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      refine Relation.ReflTransGen.tail ih ?_
      simp only [hasEdge, W, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]
      exact add_pos_of_pos_of_nonneg (mul_pos (hω c) hbc) (mul_nonneg (hA b c) (le_of_lt (hω b)))
  have hW_tree : hasSpanningTree W := ⟨⟨0, hn⟩, fun v => by
    by_cases hv : v = ⟨0, hn⟩
    · subst hv; exact Relation.ReflTransGen.refl
    · exact hW_sc _ _ (Ne.symm hv)⟩
  have hpsd : M.PosSemidef := by
    rw [hM_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_graphLaplacian hW_symm, fun x => ?_⟩
    simp only [star_trivial]
    rw [graphLaplacian_quad_symm hW_symm]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (hW_nn i j) (sq_nonneg _))
  refine ⟨hW_nn, hW_symm, hM_eq, hpsd, ?_, ?_⟩
  · rw [hM_eq]; exact rootMult_zero_laplacian_eq_one hW_nn hW_tree
  · rw [hM_eq]; exact graphLaplacian_mulVec_ones W

lemma posDef_laplacian_add_diag {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {b : V → ℝ}
    (hA : isNonnegMat A) (hc : isUndirectedConnected A)
    (hb : ∀ i : V, 0 ≤ b i) (hb_ne : b ≠ 0) :
    (graphLaplacian A + Matrix.diagonal b).PosDef := by
  obtain ⟨k, hk⟩ : ∃ k : V, 0 < b k := by
    by_contra h; push Not at h
    exact hb_ne (funext fun i => le_antisymm (h i) (hb i))
  have hHerm : (graphLaplacian A + Matrix.diagonal b).IsHermitian :=
    (isHermitian_graphLaplacian hc.1).add (Matrix.isHermitian_diagonal b)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x hx => ?_⟩
  simp only [star_trivial, Matrix.add_mulVec, dotProduct_add, graphLaplacian_quad_symm hc.1]
  have hdiag : x ⬝ᵥ (Matrix.diagonal b).mulVec x = ∑ i : V, x i * (b i * x i) := by
    simp [dotProduct, Matrix.mulVec_diagonal]
  rw [hdiag]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, A i j * (x j - x i) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (sq_nonneg _))
  have h2 : 0 ≤ ∑ i : V, x i * (b i * x i) :=
    Finset.sum_nonneg fun i _ => by
      have : x i * (b i * x i) = b i * (x i) ^ 2 := by ring
      rw [this]; exact mul_nonneg (hb i) (sq_nonneg _)
  have hsum_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, A i j * (x j - x i) ^ 2 +
      ∑ i : V, x i * (b i * x i) := add_nonneg h1 h2
  refine lt_of_le_of_ne hsum_nn (Ne.symm fun h0 => ?_)
  have h1_0 : ∑ i : V, ∑ j : V, A i j * (x j - x i) ^ 2 = 0 := by linarith
  have h2_0 : ∑ i : V, x i * (b i * x i) = 0 := by linarith
  have hxk : x k = 0 := by
    have ht := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
      have : x i * (b i * x i) = b i * (x i) ^ 2 := by ring
      rw [this]; exact mul_nonneg (hb i) (sq_nonneg _)).mp h2_0 k (Finset.mem_univ k)
    have : b k * (x k) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left (ne_of_gt hk))
  have hconst : ∀ i j : V, x i = x j := by
    have htree : hasSpanningTree A := ⟨k, fun v => by
      by_cases hv : v = k
      · subst hv; exact Relation.ReflTransGen.refl
      · exact hc.2 k v (Ne.symm hv)⟩
    have hLx : (graphLaplacian A).mulVec x = 0 := by
      ext i; rw [graphLaplacian_mulVec_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun c _ => mul_nonneg (hA a c) (sq_nonneg _)).mp h1_0 i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
        mul_nonneg (hA i c) (sq_nonneg _)).mp hi j (Finset.mem_univ j)
      rcases mul_eq_zero.mp hj with ha | hsq
      · simp [ha]
      · have : x j - x i = 0 := sq_eq_zero_iff.mp hsq
        simp [show x i - x j = 0 by linarith]
    exact graphLaplacian_ker_const_of_spanningTree hA htree hLx
  exact hx (funext fun i => by rw [hconst i k, hxk]; rfl)

theorem prove_claim_3 : claim_3 := by
  intro n A b hA hc hb hb_ne
  exact posDef_laplacian_add_diag hA hc hb hb_ne

theorem prove_claim_18 : claim_18 := by
  intro n hn A hA
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hpow_nn : ∀ k : ℕ, isNonnegMat ((1 + A) ^ k) := by
    intro k
    induction k with
    | zero =>
      intro i j; simp [Matrix.one_apply]
      split_ifs <;> norm_num
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_nonneg fun m _ => mul_nonneg (ih i m) ?_
      simp [Matrix.one_apply]
      by_cases h : m = j <;> simp [h, hA m j]
      linarith [hA j j]
  have hpow_entry_ge_one : ∀ (k : ℕ) (i : Fin n), 1 ≤ ((1 + A) ^ k) i i := by
    intro k i
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      calc (1 : ℝ) ≤ ((1 + A) ^ k) i i * (1 + A) i i := by
            have h1 : 1 ≤ (1 + A) i i := by simp [Matrix.one_apply]; linarith [hA i i]
            nlinarith
        _ ≤ ∑ m : Fin n, ((1 + A) ^ k) i m * (1 + A) m i := by
            refine Finset.single_le_sum (fun m _ => mul_nonneg (hpow_nn k i m) ?_) (Finset.mem_univ i)
            simp [Matrix.one_apply]; split_ifs <;> linarith [hA m i]
  have hpow_mono : ∀ (k : ℕ) (i j : Fin n), ((1 + A) ^ k) i j ≤ ((1 + A) ^ (k + 1)) i j := by
    intro k i j
    rw [pow_succ, Matrix.mul_apply]
    calc ((1 + A) ^ k) i j ≤ ((1 + A) ^ k) i j * (1 + A) j j := by
          have : 1 ≤ (1 + A) j j := by simp [Matrix.one_apply]; linarith [hA j j]
          nlinarith [hpow_nn k i j]
      _ ≤ ∑ m : Fin n, ((1 + A) ^ k) i m * (1 + A) m j := by
          refine Finset.single_le_sum (fun m _ => mul_nonneg (hpow_nn k i m) ?_) (Finset.mem_univ j)
          simp [Matrix.one_apply]; split_ifs <;> linarith [hA m j]
  have hpow_le : ∀ {k l : ℕ}, k ≤ l → ∀ i j : Fin n, ((1 + A) ^ k) i j ≤ ((1 + A) ^ l) i j := by
    intro k l hkl i j
    induction hkl with
    | refl => exact le_rfl
    | @step m _ ih => exact ih.trans (hpow_mono m i j)
  have h23 : isPosMat ((1 + A) ^ (n - 1)) → isStronglyConnected A := by
    intro hpos u v huv
    have hreach : ∀ (k : ℕ) (i j : Fin n), 0 < ((1 + A) ^ k) j i → hasPath A i j := by
      intro k
      induction k with
      | zero =>
        intro i j h
        simp only [pow_zero, Matrix.one_apply] at h
        split_ifs at h with hji
        · subst hji; exact Relation.ReflTransGen.refl
        · linarith
      | succ k ih =>
        intro i j h
        rw [pow_succ, Matrix.mul_apply] at h
        obtain ⟨m, _, hm⟩ : ∃ m : Fin n, m ∈ Finset.univ ∧ 0 < ((1 + A) ^ k) j m * (1 + A) m i := by
          by_contra hc; push Not at hc
          linarith [Finset.sum_nonpos hc]
        have h1 : 0 < ((1 + A) ^ k) j m := by
          by_contra hc; push Not at hc
          have : ((1 + A) ^ k) j m = 0 := le_antisymm hc (hpow_nn k j m)
          rw [this, zero_mul] at hm; linarith
        have h2 : 0 < (1 + A) m i := by
          by_contra hc; push Not at hc
          have : 0 ≤ (1 + A) m i := by simp [Matrix.one_apply]; split_ifs <;> linarith [hA m i]
          rw [le_antisymm hc this, mul_zero] at hm; linarith
        have hmi : hasPath A i m := by
          by_cases hmeq : m = i
          · subst hmeq; exact Relation.ReflTransGen.refl
          · simp only [Matrix.add_apply, Matrix.one_apply_ne hmeq, zero_add] at h2
            exact Relation.ReflTransGen.single h2
        exact hmi.trans (ih m j h1)
    exact hreach (n - 1) u v (hpos v u)
  have h32 : isStronglyConnected A → isPosMat ((1 + A) ^ (n - 1)) := by
    intro hSC i j
    by_cases hij : i = j
    · subst hij; linarith [hpow_entry_ge_one (n - 1) i]
    · have hpath : hasPath A j i := hSC j i (Ne.symm hij)
      have hmin : ∃ (k : ℕ), k ≤ n - 1 ∧ 0 < ((1 + A) ^ k) i j := by
        -- Induct on shortest path length via Finset reachability
        let R : ℕ → Finset (Fin n) := fun k => Finset.univ.filter fun w => 0 < ((1 + A) ^ k) w j
        have hR0 : j ∈ R 0 := by simp [R]
        have hRmono : ∀ k : ℕ, R k ⊆ R (k + 1) := fun k w hw => by
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact lt_of_lt_of_le hw (hpow_mono k w j)
        have hRstep : ∀ k : ℕ, R k = R (k + 1) → ∀ w ∈ R k, ∀ z : Fin n, hasEdge A w z → z ∈ R k := by
          intro k heq w hw z hwz
          rw [heq]
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          rw [pow_succ', Matrix.mul_apply]
          have hpos_term : 0 < (1 + A) z w * ((1 + A) ^ k) w j := by
            refine mul_pos ?_ hw
            simp only [Matrix.add_apply, Matrix.one_apply]
            have hwz' : 0 < A z w := hwz
            split_ifs <;> linarith
          exact Finset.sum_pos' (fun m _ => mul_nonneg (by
            simp [Matrix.one_apply]; split_ifs <;> linarith [hA z m]) (hpow_nn k m j))
            ⟨w, Finset.mem_univ w, hpos_term⟩
        have hclosed_eq : ∀ k : ℕ, R k = R (k + 1) → R k = Finset.univ := by
          intro k heq
          ext w; simp only [Finset.mem_univ, iff_true]
          by_cases hwj : w = j
          · rw [hwj]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_of_lt_of_le (Finset.mem_filter.mp hR0).2 (hpow_le (Nat.zero_le k) j j)⟩
          · have hwalk : ∀ x : Fin n, hasPath A j x → x ∈ R k := by
              intro x hp
              induction hp with
              | refl =>
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le
                  (by
                    have h1 : ((1 + A : Matrix (Fin n) (Fin n) ℝ) ^ 0) j j = 1 := by rw [pow_zero]; simp
                    linarith) (hpow_le (Nat.zero_le k) j j)⟩
              | @tail b c _ hbc ih => exact hRstep k heq b ih c hbc
            exact hwalk w (hSC j w (Ne.symm hwj))
        have hfull : R (n - 1) = Finset.univ := by
          by_contra hne
          have hstrict : ∀ k : ℕ, k < n - 1 → (R k).card < (R (k + 1)).card := by
            intro k hk
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hRmono k, fun heq => ?_⟩)
            have hk_full := hclosed_eq k heq
            have : Finset.univ ⊆ R (n - 1) := by
              rw [← hk_full]
              intro w hw
              simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
              exact lt_of_lt_of_le hw (hpow_le (by omega) w j)
            exact hne (Finset.eq_univ_of_forall fun w => this (Finset.mem_univ w))
          have hcard_ge : ∀ k : ℕ, k ≤ n - 1 → k + 1 ≤ (R k).card := by
            intro k
            induction k with
            | zero => intro _; exact Finset.card_pos.mpr ⟨j, hR0⟩
            | succ k ih =>
              intro hk
              have h1 := ih (by omega)
              have h2 := hstrict k (by omega)
              omega
          have hge := hcard_ge (n - 1) le_rfl
          have hlt : (R (n - 1)).card < n := by
            have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩)
            simpa [Finset.card_fin] using this
          omega
        exact ⟨n - 1, le_rfl, (Finset.mem_filter.mp (show i ∈ R (n - 1) by rw [hfull]; exact Finset.mem_univ i)).2⟩
      obtain ⟨k, hk, hpos⟩ := hmin
      exact lt_of_lt_of_le hpos (hpow_le hk i j)
  have h13 : isIrreducibleMat A → isStronglyConnected A := by
    intro hirr u v huv
    by_contra hno
    classical
    let S : Finset (Fin n) := Finset.univ.filter fun w => ¬ hasPath A u w
    have hS_ne : S.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hno⟩⟩
    have hSc_ne : Sᶜ.Nonempty := ⟨u, Finset.mem_compl.mpr (fun hm => (Finset.mem_filter.mp hm).2 Relation.ReflTransGen.refl)⟩
    apply hirr
    refine ⟨S, hS_ne, hSc_ne, fun i hi j hj => ?_⟩
    by_contra hne0
    have hpos : 0 < A i j := lt_of_le_of_ne (hA i j) (Ne.symm hne0)
    have hju : hasPath A u j := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      exact hj
    have hiu : hasPath A u i := hju.tail hpos
    exact (Finset.mem_filter.mp hi).2 hiu
  have h21 : isPosMat ((1 + A) ^ (n - 1)) → isIrreducibleMat A := by
    intro hpos ⟨S, ⟨i, hiS⟩, ⟨j, hjSc⟩, hblock⟩
    have hzero : ∀ k : ℕ, ∀ a ∈ S, ∀ b ∉ S, ((1 + A) ^ k) a b = 0 := by
      intro k
      induction k with
      | zero =>
        intro a ha b hb
        have hab : a ≠ b := fun h => hb (h ▸ ha)
        simp [Matrix.one_apply_ne hab]
      | succ k ih =>
        intro a ha b hb
        rw [pow_succ', Matrix.mul_apply]
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases hm : m ∈ S
        · rw [ih m hm b hb, mul_zero]
        · have ham : a ≠ m := fun h => hm (h ▸ ha)
          simp [Matrix.one_apply_ne ham, hblock a ha m hm]
    have hj_not : j ∉ S := Finset.mem_compl.mp hjSc
    linarith [hpos i j, hzero (n - 1) i hiS j hj_not]
  exact ⟨⟨fun h => h32 (h13 h), h21⟩, ⟨h23, h32⟩⟩

/- ======================================================================
   Block 3: Peano existence, Property 1 (claim_4), Property 2 (claim_5)
   ====================================================================== -/

lemma peano_local {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (hf : Continuous f)
    (y₀ : Fin n → ℝ) (M τ : ℝ) (hM : 0 ≤ M) (hτ : 0 < τ) (hMτ : M * τ ≤ 1)
    (hbound : ∀ x : Fin n → ℝ, ‖x - y₀‖ ≤ 1 → ‖f x‖ ≤ M) :
    ∃ y : ℝ → Fin n → ℝ,
      ContinuousOn y (Set.Icc 0 τ) ∧
      y 0 = y₀ ∧
      (∀ t ∈ Set.Icc 0 τ, ‖y t - y₀‖ ≤ 1) ∧
      ∀ t ∈ Set.Icc 0 τ, y t = y₀ + ∫ s in (0 : ℝ)..t, f (y s) := by
  let hOf : ℕ → ℝ := fun k => τ / (k + 1 : ℕ)
  have hh_pos : ∀ k : ℕ, 0 < hOf k := fun k => div_pos hτ (by positivity)
  let z : ℕ → ℕ → Fin n → ℝ := fun k =>
    Nat.rec y₀ (fun _ prev => prev + hOf k • f prev)
  have hz_bound : ∀ k m : ℕ, m ≤ k + 1 → ‖z k m - y₀‖ ≤ M * (m * hOf k) ∧ ‖f (z k m)‖ ≤ M := by
    intro k m
    induction m with
    | zero =>
      intro _
      have h0 : ‖z k 0 - y₀‖ = 0 := by simp [z]
      refine ⟨by rw [h0]; positivity, hbound y₀ (by simp)⟩
    | succ m ih =>
      intro hm
      have ⟨hprev, hfprev⟩ := ih (by omega)
      have hstep : ‖z k (m + 1) - y₀‖ ≤ M * ((m + 1 : ℕ) * hOf k) := by
        have heq : z k (m + 1) - y₀ = (z k m - y₀) + hOf k • f (z k m) := by
          simp only [z]; abel
        rw [heq]
        calc ‖(z k m - y₀) + hOf k • f (z k m)‖
            ≤ ‖z k m - y₀‖ + ‖hOf k • f (z k m)‖ := norm_add_le _ _
          _ = ‖z k m - y₀‖ + hOf k * ‖f (z k m)‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hh_pos k)]
          _ ≤ M * (m * hOf k) + hOf k * M :=
                add_le_add hprev (mul_le_mul_of_nonneg_left hfprev (le_of_lt (hh_pos k)))
          _ = M * ((m + 1 : ℕ) * hOf k) := by push_cast; ring
      have hle1 : ‖z k (m + 1) - y₀‖ ≤ 1 := by
        refine hstep.trans ?_
        have hmt : ((m + 1 : ℕ) : ℝ) * hOf k ≤ τ := by
          have h1 : ((m + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hm
          calc ((m + 1 : ℕ) : ℝ) * (τ / (k + 1 : ℕ))
              ≤ ((k + 1 : ℕ) : ℝ) * (τ / (k + 1 : ℕ)) :=
                mul_le_mul_of_nonneg_right h1 (le_of_lt (hh_pos k))
            _ = τ := mul_div_cancel₀ τ (by positivity)
        exact (mul_le_mul_of_nonneg_left hmt hM).trans hMτ
      exact ⟨hstep, hbound (z k (m + 1)) hle1⟩
  let idxOf : ℕ → ℝ → ℕ := fun k t => min (Nat.floor (t / hOf k)) k
  let poly : ℕ → ℝ → Fin n → ℝ := fun k t =>
    z k (idxOf k t) + (t - (idxOf k t : ℝ) * hOf k) • f (z k (idxOf k t))
  have hdt_bounds : ∀ k : ℕ, ∀ t ∈ Set.Icc 0 τ,
      0 ≤ t - (idxOf k t : ℝ) * hOf k ∧ t - (idxOf k t : ℝ) * hOf k ≤ hOf k := by
    intro k t ht
    have hh := hh_pos k
    have hfl_nn : 0 ≤ t / hOf k := div_nonneg ht.1 (le_of_lt hh)
    by_cases hle : Nat.floor (t / hOf k) ≤ k
    · have hid : idxOf k t = Nat.floor (t / hOf k) := min_eq_left hle
      rw [hid]
      have h1 : (Nat.floor (t / hOf k) : ℝ) ≤ t / hOf k := Nat.floor_le hfl_nn
      have h2 : t / hOf k < (Nat.floor (t / hOf k) : ℝ) + 1 := Nat.lt_floor_add_one _
      constructor
      · have := (le_div_iff₀ hh).mp h1; linarith
      · have := (div_lt_iff₀ hh).mp h2; linarith
    · have hid : idxOf k t = k := min_eq_right (by omega)
      rw [hid]
      have hk1 : (k : ℝ) + 1 ≤ t / hOf k := by
        have hlt : k + 1 ≤ Nat.floor (t / hOf k) := by omega
        have : ((k + 1 : ℕ) : ℝ) ≤ (Nat.floor (t / hOf k) : ℝ) := by exact_mod_cast hlt
        have this' : (k : ℝ) + 1 ≤ (Nat.floor (t / hOf k) : ℝ) := by push_cast at this; exact this
        exact this'.trans (Nat.floor_le hfl_nn)
      have hteq : t = τ := by
        have h1 : τ ≤ t := by
          have := (le_div_iff₀ hh).mp hk1
          have hkh : ((k : ℝ) + 1) * hOf k = τ := by
            simp only [hOf]; push_cast; field_simp
          linarith
        exact le_antisymm ht.2 h1
      rw [hteq]
      have hkh : ((k : ℝ) + 1) * hOf k = τ := by simp only [hOf]; push_cast; field_simp
      constructor <;> linarith
  have hpoly_node : ∀ k m : ℕ, m ≤ k + 1 → poly k (m * hOf k) = z k m := by
    intro k m hm
    have hh := hh_pos k
    have hdiv : (m * hOf k) / hOf k = (m : ℝ) := mul_div_cancel_right₀ _ (ne_of_gt hh)
    by_cases hmk : m ≤ k
    · simp only [poly, idxOf, hdiv, Nat.floor_natCast, min_eq_left hmk, sub_self, zero_smul, add_zero]
    · have hm_eq : m = k + 1 := by omega
      subst hm_eq
      simp only [poly, idxOf, hdiv, Nat.floor_natCast, min_eq_right (Nat.le_succ k)]
      have : ((k + 1 : ℕ) : ℝ) * hOf k - (k : ℝ) * hOf k = hOf k := by push_cast; ring
      rw [this]
  have hpoly_lip : ∀ k : ℕ, ∀ s ∈ Set.Icc 0 τ, ∀ t ∈ Set.Icc 0 τ, s ≤ t →
      ‖poly k t - poly k s‖ ≤ M * (t - s) := by
    intro k s hs t ht hst
    have haux : ∀ d : ℕ, ∀ s ∈ Set.Icc 0 τ, ∀ t ∈ Set.Icc 0 τ, s ≤ t →
        idxOf k t - idxOf k s = d → ‖poly k t - poly k s‖ ≤ M * (t - s) := by
      intro d
      induction d with
      | zero =>
        intro s hs t ht hst hd
        have hle : idxOf k s ≤ idxOf k t :=
          min_le_min_right k (Nat.floor_mono (div_le_div_of_nonneg_right hst (le_of_lt (hh_pos k))))
        have heq : idxOf k s = idxOf k t := by omega
        have hdiff : poly k t - poly k s = (t - s) • f (z k (idxOf k s)) := by
          simp only [poly, heq, add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst), mul_comm]
        exact mul_le_mul_of_nonneg_right (hz_bound k (idxOf k s) ((min_le_right _ _).trans (Nat.le_succ k))).2 (sub_nonneg.mpr hst)
      | succ d ih =>
        intro s hs t ht hst hd
        have hh := hh_pos k
        set ms := idxOf k s
        have hms_lt : ms < k := by
          have : idxOf k t ≤ k := min_le_right _ _
          omega
        set mid := ((ms + 1 : ℕ) : ℝ) * hOf k
        have hsmid : s ≤ mid := by
          have := (hdt_bounds k s hs).2
          push_cast [mid]; linarith
        have hmidt : mid ≤ t := by
          have hfl : ms + 1 ≤ Nat.floor (t / hOf k) := by
            have : ms + 1 ≤ idxOf k t := by omega
            exact this.trans (min_le_left _ _)
          have h1 : ((ms + 1 : ℕ) : ℝ) ≤ t / hOf k :=
            (Nat.cast_le.mpr hfl).trans (Nat.floor_le (div_nonneg ht.1 (le_of_lt hh)))
          exact (le_div_iff₀ hh).mp h1
        have hmid_mem : mid ∈ Set.Icc 0 τ := ⟨le_trans hs.1 hsmid, le_trans hmidt ht.2⟩
        have hidx_mid : idxOf k mid = ms + 1 := by
          have hdiv : mid / hOf k = ((ms + 1 : ℕ) : ℝ) := mul_div_cancel_right₀ _ (ne_of_gt hh)
          simp only [idxOf, hdiv, Nat.floor_natCast, min_eq_left (by omega : ms + 1 ≤ k)]
        have hp1 : ‖poly k mid - poly k s‖ ≤ M * (mid - s) := by
          rw [hpoly_node k (ms + 1) (by omega)]
          have hdiff : z k (ms + 1) - poly k s = (mid - s) • f (z k ms) := by
            change (z k ms + hOf k • f (z k ms)) - (z k ms + (s - ms * hOf k) • f (z k ms)) = _
            have : hOf k • f (z k ms) - (s - ms * hOf k) • f (z k ms) = (mid - s) • f (z k ms) := by
              rw [← sub_smul]; congr 1; simp only [mid]; push_cast; ring
            rw [← this]; abel
          rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hsmid), mul_comm]
          exact mul_le_mul_of_nonneg_right (hz_bound k ms (by omega)).2 (sub_nonneg.mpr hsmid)
        have hp2 : ‖poly k t - poly k mid‖ ≤ M * (t - mid) :=
          ih mid hmid_mem t ht hmidt (by rw [hidx_mid]; omega)
        calc ‖poly k t - poly k s‖
            = ‖(poly k t - poly k mid) + (poly k mid - poly k s)‖ := by congr 1; abel
          _ ≤ ‖poly k t - poly k mid‖ + ‖poly k mid - poly k s‖ := norm_add_le _ _
          _ ≤ M * (t - mid) + M * (mid - s) := add_le_add hp2 hp1
          _ = M * (t - s) := by ring
    exact haux (idxOf k t - idxOf k s) s hs t ht hst rfl
  have hpoly_0 : ∀ k : ℕ, poly k 0 = y₀ := fun k => by
    have := hpoly_node k 0 (Nat.zero_le _); simpa [z] using this
  have hpoly_ball : ∀ k : ℕ, ∀ t ∈ Set.Icc 0 τ, poly k t ∈ Metric.closedBall y₀ 1 := by
    intro k t ht
    rw [Metric.mem_closedBall, dist_eq_norm, ← hpoly_0 k]
    calc ‖poly k t - poly k 0‖ ≤ M * (t - 0) := hpoly_lip k 0 ⟨le_rfl, le_of_lt hτ⟩ t ht ht.1
      _ = M * t := by ring
      _ ≤ M * τ := mul_le_mul_of_nonneg_left ht.2 hM
      _ ≤ 1 := hMτ
  have hpoly_int : ∀ k : ℕ, ∀ t ∈ Set.Icc 0 τ,
      poly k t = y₀ + ∫ s in (0 : ℝ)..t, f (z k (idxOf k s)) := by
    intro k t ht
    have hh := hh_pos k
    have hcongr_piece : ∀ m : ℕ, m ≤ k → ∀ a b : ℝ,
        (m : ℝ) * hOf k ≤ a → a ≤ b → b ≤ ((m + 1 : ℕ) : ℝ) * hOf k →
        ∫ s in a..b, f (z k (idxOf k s)) = (b - a) • f (z k m) := by
      intro m hm a b ha hab hb
      have hcongr : ∫ s in a..b, f (z k (idxOf k s)) = ∫ _s in a..b, f (z k m) := by
        have hne : ∀ᵐ s ∂MeasureTheory.volume, s ≠ b := MeasureTheory.ae_iff.mpr (by simp)
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hne] with s hsb hs
        rw [Set.uIoc_of_le hab] at hs
        have hslt : s < b := lt_of_le_of_ne hs.2 hsb
        have h1 : (m : ℝ) ≤ s / hOf k := (le_div_iff₀ hh).mpr (ha.trans (le_of_lt hs.1))
        have h2 : s / hOf k < (m : ℝ) + 1 := (div_lt_iff₀ hh).mpr (by
          have := lt_of_lt_of_le hslt hb; push_cast at this; exact this)
        have hfl : Nat.floor (s / hOf k) = m := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg m) h1)).mpr ⟨h1, h2⟩
        simp [idxOf, hfl, min_eq_left hm]
      rw [hcongr, intervalIntegral.integral_const]
    have hstep_int : ∀ m : ℕ, m ≤ k → IntervalIntegrable (fun s => f (z k (idxOf k s))) MeasureTheory.volume
        ((m : ℝ) * hOf k) (((m + 1 : ℕ) : ℝ) * hOf k) := by
      intro m hm
      have hab : (m : ℝ) * hOf k ≤ ((m + 1 : ℕ) : ℝ) * hOf k := by push_cast; linarith
      have hconst : IntervalIntegrable (fun _ : ℝ => f (z k m)) MeasureTheory.volume
          ((m : ℝ) * hOf k) (((m + 1 : ℕ) : ℝ) * hOf k) := intervalIntegrable_const
      refine hconst.congr_ae ?_
      have hne : ∀ᵐ s ∂MeasureTheory.volume, s ≠ ((m + 1 : ℕ) : ℝ) * hOf k :=
        MeasureTheory.ae_iff.mpr (by simp)
      filter_upwards [MeasureTheory.ae_restrict_of_ae hne, MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hsb hs
      have hs' : s ∈ Set.Ioc ((m : ℝ) * hOf k) (((m + 1 : ℕ) : ℝ) * hOf k) := by rwa [← Set.uIoc_of_le hab]
      have hslt : s < ((m + 1 : ℕ) : ℝ) * hOf k := lt_of_le_of_ne hs'.2 hsb
      have h1 : (m : ℝ) ≤ s / hOf k := (le_div_iff₀ hh).mpr (le_of_lt hs'.1)
      have h2 : s / hOf k < (m : ℝ) + 1 := (div_lt_iff₀ hh).mpr (by push_cast at hslt; exact hslt)
      have hfl : Nat.floor (s / hOf k) = m := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg m) h1)).mpr ⟨h1, h2⟩
      simp [idxOf, hfl, min_eq_left hm]
    have hind : ∀ q : ℕ, q ≤ k + 1 →
        (IntervalIntegrable (fun s => f (z k (idxOf k s))) MeasureTheory.volume 0 ((q : ℝ) * hOf k)) ∧
        y₀ + ∫ s in (0 : ℝ)..((q : ℝ) * hOf k), f (z k (idxOf k s)) = z k q := by
      intro q
      induction q with
      | zero =>
        intro _; simp [z]
      | succ q ih =>
        intro hq
        have ⟨hiq, heqq⟩ := ih (by omega)
        have hsq := hstep_int q (by omega)
        have hint : IntervalIntegrable (fun s => f (z k (idxOf k s))) MeasureTheory.volume
            0 (((q + 1 : ℕ) : ℝ) * hOf k) := hiq.trans hsq
        refine ⟨hint, ?_⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals hiq hsq, ← add_assoc, heqq,
          hcongr_piece q (by omega) _ _ le_rfl (by push_cast; linarith) le_rfl]
        have : ((q + 1 : ℕ) : ℝ) * hOf k - (q : ℝ) * hOf k = hOf k := by push_cast; ring
        rw [this]
    set m := idxOf k t
    have hm_le : m ≤ k := min_le_right _ _
    have ⟨him, heqm⟩ := hind m (by omega)
    have ht_ge : (m : ℝ) * hOf k ≤ t := by linarith [(hdt_bounds k t ht).1]
    have ht_le : t ≤ ((m + 1 : ℕ) : ℝ) * hOf k := by
      have := (hdt_bounds k t ht).2; push_cast; linarith
    have hlast_int : IntervalIntegrable (fun s => f (z k (idxOf k s))) MeasureTheory.volume
        ((m : ℝ) * hOf k) t :=
      (hstep_int m hm_le).mono_set (by
        rw [Set.uIcc_of_le ht_ge, Set.uIcc_of_le (by push_cast; linarith : (m : ℝ) * hOf k ≤ ((m + 1 : ℕ) : ℝ) * hOf k)]
        exact Set.Icc_subset_Icc_right ht_le)
    rw [← intervalIntegral.integral_add_adjacent_intervals him hlast_int, ← add_assoc, heqm,
      hcongr_piece m hm_le _ _ le_rfl ht_ge ht_le]
  -- Apply Arzela-Ascoli on [0, τ] -> closedBall y₀ 1
  let B := Metric.closedBall y₀ 1
  haveI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall y₀ 1)
  haveI : CompactSpace (Set.Icc (0 : ℝ) τ) := isCompact_iff_compactSpace.mp isCompact_Icc
  let gSeq : ℕ → (BoundedContinuousFunction (Set.Icc (0 : ℝ) τ) B) := fun k =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t => ⟨poly k t.1, hpoly_ball k t.1 t.2⟩,
       Continuous.subtype_mk (by
         have hc : ContinuousOn (poly k) (Set.Icc 0 τ) :=
           (LipschitzOnWith.of_dist_le_mul (K := ⟨M, hM⟩) fun s hs t ht => by
             rw [dist_eq_norm, dist_eq_norm]
             rw [Real.norm_eq_abs]
             rcases le_total s t with hst | hts
             · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
               exact hpoly_lip k s hs t ht hst
             · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
               exact hpoly_lip k t ht s hs hts).continuousOn
         exact continuousOn_iff_continuous_restrict.mp hc) _⟩
  let Aset : Set (BoundedContinuousFunction (Set.Icc (0 : ℝ) τ) B) := closure (Set.range gSeq)
  have hequi : Equicontinuous (fun (g : Aset) (t : Set.Icc (0 : ℝ) τ) => (g.1 t : B)) := by
    intro t
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / (M + 1), by positivity, fun s hs g => ?_⟩
    have hlip_range : ∀ h ∈ Set.range gSeq, dist (h s) (h t) ≤ M * dist s t := by
      rintro _ ⟨k, rfl⟩
      change dist (poly k s.1) (poly k t.1) ≤ M * dist s.1 t.1
      rw [dist_eq_norm, Real.dist_eq]
      rcases le_total s.1 t.1 with hst | hts
      · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
        exact hpoly_lip k s.1 s.2 t.1 t.2 hst
      · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
        exact hpoly_lip k t.1 t.2 s.1 s.2 hts
    have hlip_cl : dist (g.1 s) (g.1 t) ≤ M * dist s t := by
      have hcl : IsClosed {h : BoundedContinuousFunction (Set.Icc (0 : ℝ) τ) B | dist (h s) (h t) ≤ M * dist s t} :=
        isClosed_le ((bcf_continuous_eval s).dist
          (bcf_continuous_eval t)) continuous_const
      exact closure_minimal (s := Set.range gSeq) (t := {h : BoundedContinuousFunction (Set.Icc (0 : ℝ) τ) B | dist (h s) (h t) ≤ M * dist s t}) (fun h hh => hlip_range h hh) hcl g.2
    have hlt : M * dist s t < ε := by
      have hd : dist s t < ε / (M + 1) := hs
      calc M * dist s t ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left (le_of_lt hd) hM
        _ = (M / (M + 1)) * ε := by ring
        _ < 1 * ε := by
              have : M / (M + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
              exact mul_lt_mul_of_pos_right this hε
        _ = ε := one_mul ε
    have hlip_rev : dist (g.1 t) (g.1 s) ≤ M * dist t s := by
      have : dist (g.1 t) (g.1 s) = dist (g.1 s) (g.1 t) := dist_comm _ _
      rw [this, dist_comm t s]; exact hlip_cl
    rw [dist_comm t s] at hlip_rev
    exact lt_of_le_of_lt hlip_rev hlt
  have hcomp : IsCompact Aset := BoundedContinuousFunction.arzela_ascoli₁ (α := Set.Icc (0 : ℝ) τ) (β := B) Aset isClosed_closure hequi
  obtain ⟨gLim, _, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq fun k => subset_closure ⟨k, rfl⟩
  let y : ℝ → Fin n → ℝ := fun t =>
    if ht : t ∈ Set.Icc 0 τ then (gLim ⟨t, ht⟩).1 else y₀
  have hy_cont : ContinuousOn y (Set.Icc 0 τ) := by
    refine continuousOn_iff_continuous_restrict.mpr ?_
    have hres : (Set.Icc 0 τ).domRestrict y = fun t => (gLim t).1 := by
      funext t; change y t.1 = (gLim t).1; exact dif_pos t.2
    change Continuous ((Set.Icc 0 τ).domRestrict y)
    rw [hres]
    exact continuous_subtype_val.comp gLim.continuous
  have hy_0 : y 0 = y₀ := by
    have hmem : (0 : ℝ) ∈ Set.Icc 0 τ := ⟨le_rfl, le_of_lt hτ⟩
    have htend0 : Filter.Tendsto (fun j => poly (φ j) 0) Filter.atTop (nhds (y 0)) := by
      have h1 := (bcf_continuous_eval ⟨0, hmem⟩).continuousAt.tendsto.comp hφ_tend
      have hv := continuous_subtype_val.continuousAt.tendsto.comp h1
      have hgoal : y 0 = (gLim ⟨0, hmem⟩).1 := by show (if h : (0 : ℝ) ∈ Set.Icc 0 τ then (gLim ⟨0, h⟩).1 else y₀) = _; rw [dite_eq_left hmem]
      rw [hgoal]
      exact hv
    have hconst : (fun j => poly (φ j) 0) = fun _ => y₀ := funext fun j => hpoly_0 (φ j)
    rw [hconst] at htend0
    exact tendsto_nhds_unique htend0 tendsto_const_nhds
  have hy_ball : ∀ t ∈ Set.Icc 0 τ, y t ∈ B := fun t ht => by
    simp only [y, ht, ↓reduceDIte]; exact (gLim ⟨t, ht⟩).2
  have hy_norm : ∀ t ∈ Set.Icc 0 τ, ‖y t - y₀‖ ≤ 1 := fun t ht => by
    simpa [B, Metric.mem_closedBall, dist_eq_norm] using hy_ball t ht
  have huc : UniformContinuousOn f B :=
    (isCompact_closedBall y₀ 1).uniformContinuousOn_of_continuous hf.continuousOn
  have hy_int : ∀ t ∈ Set.Icc 0 τ, y t = y₀ + ∫ s in (0 : ℝ)..t, f (y s) := by
    intro t ht
    refine eq_of_sub_eq_zero (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_))
    rw [zero_add]
    have hε' : 0 < ε / (4 * τ) := by positivity
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hucδ⟩ := huc (ε / (4 * τ)) hε'
    have hdist_tend : Filter.Tendsto (fun j => dist (gSeq (φ j)) gLim) Filter.atTop (nhds 0) :=
      tendsto_iff_dist_tendsto_zero.mp hφ_tend
    obtain ⟨J1, hJ1⟩ := (Metric.tendsto_atTop.mp hdist_tend δ hδ)
    have hstep_tend : Filter.Tendsto (fun j => M * hOf (φ j)) Filter.atTop (nhds 0) := by
      have : Filter.Tendsto (fun k : ℕ => M * (τ / (k + 1 : ℕ))) Filter.atTop (nhds (M * (τ * 0))) := by
        refine tendsto_const_nhds.mul ?_
        have h1 : Filter.Tendsto (fun k : ℕ => τ * ((1 : ℝ) / ((k : ℝ) + 1))) Filter.atTop (nhds (τ * 0)) :=
          tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact h1.congr fun k => by push_cast; ring
      rw [mul_zero, mul_zero] at this
      exact this.comp hφ_mono.tendsto_atTop
    obtain ⟨J2, hJ2⟩ := Metric.tendsto_atTop.mp hstep_tend δ hδ
    have htend_yt := (bcf_continuous_eval ⟨t, ht⟩).continuousAt.tendsto.comp hφ_tend
    have hyt_dist : Filter.Tendsto (fun j => ‖poly (φ j) t - y t‖) Filter.atTop (nhds 0) := by
      have h1 := continuous_subtype_val.continuousAt.tendsto.comp htend_yt
      have hgoal : (gLim ⟨t, ht⟩).1 = y t := by
        show (gLim ⟨t, ht⟩).1 = if h : t ∈ Set.Icc 0 τ then (gLim ⟨t, h⟩).1 else y₀
        rw [dite_eq_left ht]
      rw [hgoal] at h1
      simpa [gSeq, dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp h1
    obtain ⟨J3, hJ3⟩ := Metric.tendsto_atTop.mp hyt_dist (ε / 2) (by linarith)
    set j := max J1 (max J2 J3)
    have hj1 : dist (gSeq (φ j)) gLim < δ := by
      have := hJ1 j (le_max_left _ _)
      simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using this
    have hj2 : M * hOf (φ j) < δ := by
      have := hJ2 j ((le_max_left _ _).trans (le_max_right _ _))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hM (le_of_lt (hh_pos (φ j))))] at this
      exact this
    have hj3 : ‖poly (φ j) t - y t‖ < ε / 2 := by
      have := hJ3 j ((le_max_right _ _).trans (le_max_right _ _))
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using this
    have hdiff_s : ∀ s ∈ Set.Icc 0 τ, ‖f (z (φ j) (idxOf (φ j) s)) - f (y s)‖ ≤ ε / (2 * τ) := by
      intro s hs
      have hzs_ball : z (φ j) (idxOf (φ j) s) ∈ B := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have := (hz_bound (φ j) (idxOf (φ j) s) ((min_le_right _ _).trans (Nat.le_succ _))).1
        refine this.trans ?_
        have hle_t : (idxOf (φ j) s : ℝ) * hOf (φ j) ≤ τ := by linarith [(hdt_bounds (φ j) s hs).1, hs.2]
        exact (mul_le_mul_of_nonneg_left hle_t hM).trans hMτ
      have h1 : ‖z (φ j) (idxOf (φ j) s) - poly (φ j) s‖ < δ := by
        have heq : z (φ j) (idxOf (φ j) s) - poly (φ j) s =
            -(s - (idxOf (φ j) s : ℝ) * hOf (φ j)) • f (z (φ j) (idxOf (φ j) s)) := by
          simp only [poly, neg_smul]; abel
        rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (hdt_bounds (φ j) s hs).1]
        have hhf := (hz_bound (φ j) (idxOf (φ j) s) ((min_le_right _ _).trans (Nat.le_succ _))).2
        have hd_le := (hdt_bounds (φ j) s hs).2
        calc (s - (idxOf (φ j) s : ℝ) * hOf (φ j)) * ‖f (z (φ j) (idxOf (φ j) s))‖
            ≤ hOf (φ j) * M := mul_le_mul hd_le hhf (norm_nonneg _) (le_of_lt (hh_pos (φ j)))
          _ = M * hOf (φ j) := mul_comm _ _
          _ < δ := hj2
      have h2 : ‖poly (φ j) s - y s‖ < δ := by
        have hle1 := BoundedContinuousFunction.dist_coe_le_dist (f := gSeq (φ j)) (g := gLim) ⟨s, hs⟩
        have hlt1 : dist (gSeq (φ j) ⟨s, hs⟩) (gLim ⟨s, hs⟩) < δ := lt_of_le_of_lt hle1 hj1
        have hyt : y s = (gLim ⟨s, hs⟩).1 := by show (if h : s ∈ Set.Icc 0 τ then (gLim ⟨s, h⟩).1 else y₀) = _; rw [dite_eq_left hs]
        rw [hyt]
        simpa [gSeq, Subtype.dist_eq, dist_eq_norm] using hlt1
      have hf1 : ‖f (z (φ j) (idxOf (φ j) s)) - f (poly (φ j) s)‖ < ε / (4 * τ) := by
        simpa [dist_eq_norm] using hucδ _ hzs_ball _ (hpoly_ball (φ j) s hs) (by simpa [dist_eq_norm] using h1)
      have hf2 : ‖f (poly (φ j) s) - f (y s)‖ < ε / (4 * τ) := by
        simpa [dist_eq_norm] using hucδ _ (hpoly_ball (φ j) s hs) _ (hy_ball s hs) (by simpa [dist_eq_norm] using h2)
      calc ‖f (z (φ j) (idxOf (φ j) s)) - f (y s)‖
          = ‖(f (z (φ j) (idxOf (φ j) s)) - f (poly (φ j) s)) + (f (poly (φ j) s) - f (y s))‖ := by congr 1; abel
        _ ≤ ‖f (z (φ j) (idxOf (φ j) s)) - f (poly (φ j) s)‖ + ‖f (poly (φ j) s) - f (y s)‖ := norm_add_le _ _
        _ ≤ ε / (4 * τ) + ε / (4 * τ) := add_le_add (le_of_lt hf1) (le_of_lt hf2)
        _ = ε / (2 * τ) := by ring
    have hstep_ii : IntervalIntegrable (fun s => f (z (φ j) (idxOf (φ j) s))) MeasureTheory.volume 0 t := by
      have hh := hh_pos (φ j)
      have htot : ∀ q : ℕ, q ≤ φ j + 1 →
          IntervalIntegrable (fun s => f (z (φ j) (idxOf (φ j) s))) MeasureTheory.volume 0 ((q : ℝ) * hOf (φ j)) := by
        intro q
        induction q with
        | zero => intro _; simp
        | succ q ih =>
          intro hq
          have hpiece : IntervalIntegrable (fun s => f (z (φ j) (idxOf (φ j) s))) MeasureTheory.volume
              ((q : ℝ) * hOf (φ j)) (((q + 1 : ℕ) : ℝ) * hOf (φ j)) := by
            refine intervalIntegrable_const (c := f (z (φ j) q)) |>.congr_ae ?_
            have hne : ∀ᵐ s ∂MeasureTheory.volume, s ≠ ((q + 1 : ℕ) : ℝ) * hOf (φ j) :=
              MeasureTheory.ae_iff.mpr (by simp)
            filter_upwards [MeasureTheory.ae_restrict_of_ae hne, MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hsb hs
            have hs' : s ∈ Set.Ioc ((q : ℝ) * hOf (φ j)) (((q + 1 : ℕ) : ℝ) * hOf (φ j)) := by
              rwa [← Set.uIoc_of_le (by push_cast; linarith : (q : ℝ) * hOf (φ j) ≤ ((q + 1 : ℕ) : ℝ) * hOf (φ j))]
            have hslt : s < ((q + 1 : ℕ) : ℝ) * hOf (φ j) := lt_of_le_of_ne hs'.2 hsb
            have h1 : (q : ℝ) ≤ s / hOf (φ j) := (le_div_iff₀ hh).mpr (le_of_lt hs'.1)
            have h2 : s / hOf (φ j) < (q : ℝ) + 1 := (div_lt_iff₀ hh).mpr (by push_cast at hslt; exact hslt)
            have hfl : Nat.floor (s / hOf (φ j)) = q := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg q) h1)).mpr ⟨h1, h2⟩
            simp [idxOf, hfl, min_eq_left (by omega : q ≤ φ j)]
          exact (ih (by omega)).trans hpiece
      have hfull := htot (φ j + 1) le_rfl
      have hfull_eq : ((φ j + 1 : ℕ) : ℝ) * hOf (φ j) = τ := by simp [hOf]; field_simp
      rw [hfull_eq] at hfull
      exact hfull.mono_set (by
        rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le (le_of_lt hτ)]
        exact Set.Icc_subset_Icc_right ht.2)
    have hy_ii : IntervalIntegrable (fun s => f (y s)) MeasureTheory.volume 0 t :=
      (hf.comp_continuousOn hy_cont).mono (by
        rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2) |>.intervalIntegrable
    have hint_diff : ‖(∫ s in (0 : ℝ)..t, f (z (φ j) (idxOf (φ j) s))) - ∫ s in (0 : ℝ)..t, f (y s)‖ ≤ ε / 2 := by
      rw [← intervalIntegral.integral_sub hstep_ii hy_ii]
      calc ‖∫ s in (0 : ℝ)..t, (f (z (φ j) (idxOf (φ j) s)) - f (y s))‖
          ≤ (ε / (2 * τ)) * |t - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
              rw [Set.uIoc_of_le ht.1] at hs
              exact hdiff_s s ⟨le_of_lt hs.1, hs.2.trans ht.2⟩
        _ = (ε / (2 * τ)) * t := by rw [sub_zero, abs_of_nonneg ht.1]
        _ ≤ (ε / (2 * τ)) * τ := mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ = ε / 2 := by field_simp [ne_of_gt hτ]
    have hpoly_eq := hpoly_int (φ j) t ht
    set I1 := ∫ s in (0 : ℝ)..t, f (z (φ j) (idxOf (φ j) s))
    set I2 := ∫ s in (0 : ℝ)..t, f (y s)
    have hsplit : y t - (y₀ + I2) = (y t - poly (φ j) t) + (I1 - I2) := by
      rw [hpoly_eq]; abel
    rw [hsplit]
    have htri := norm_add_le (y t - poly (φ j) t) (I1 - I2)
    rw [norm_sub_rev (y t) (poly (φ j) t)] at htri
    linarith [htri, hj3, hint_diff]
  exact ⟨y, hy_cont, hy_0, hy_norm, hy_int⟩

/-- Global Peano existence given a uniform a priori norm bound R on all local solutions. -/
lemma peano_global_of_apriori_bound {n : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (hf : Continuous f) (x₀ : Fin n → ℝ) (R : ℝ)
    (hR : ‖x₀‖ ≤ R)
    (hstep : ∀ (x : ℝ → Fin n → ℝ) (T : ℝ), 0 < T →
      ContinuousOn x (Set.Icc 0 T) →
      (∀ t ∈ Set.Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, f (x s)) →
      ∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ R) :
    ∃ x : ℝ → Fin n → ℝ, isODESol f x ∧ x 0 = x₀ := by
  have hcomp : IsCompact (Metric.closedBall (0 : Fin n → ℝ) (R + 1)) := isCompact_closedBall 0 (R + 1)
  have hne : (Metric.closedBall (0 : Fin n → ℝ) (R + 1)).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (by linarith [norm_nonneg x₀])⟩
  obtain ⟨xm, _, hxm⟩ := hcomp.exists_isMaxOn hne hf.norm.continuousOn
  set M := ‖f xm‖
  have hM : 0 ≤ M := norm_nonneg _
  set τ := (1 : ℝ) / (M + 1)
  have hτ : 0 < τ := by positivity
  have hMτ : M * τ ≤ 1 := by
    have : M / (M + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    simpa [τ, div_eq_mul_inv] using this
  have hbound_global : ∀ y₀ : Fin n → ℝ, ‖y₀‖ ≤ R →
      ∀ y : Fin n → ℝ, ‖y - y₀‖ ≤ 1 → ‖f y‖ ≤ M := by
    intro y₀ hy₀ y hy
    have hmem : y ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖y‖ = ‖(y - y₀) + y₀‖ := by congr 1; abel
        _ ≤ ‖y - y₀‖ + ‖y₀‖ := norm_add_le _ _
        _ ≤ 1 + R := add_le_add hy hy₀
        _ = R + 1 := add_comm _ _
    exact hxm hmem
  -- Build a single consistent global chain via Classical.choose
  let nextStep : (k : ℕ) → (prev : {x : ℝ → Fin n → ℝ //
      ContinuousOn x (Set.Icc 0 (k * τ)) ∧ x 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 (k * τ), x t = x₀ + ∫ s in (0 : ℝ)..t, f (x s)) ∧
      ‖x (k * τ)‖ ≤ R}) →
      {x : ℝ → Fin n → ℝ //
      ContinuousOn x (Set.Icc 0 ((k + 1 : ℕ) * τ)) ∧ x 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 ((k + 1 : ℕ) * τ), x t = x₀ + ∫ s in (0 : ℝ)..t, f (x s)) ∧
      ‖x ((k + 1 : ℕ) * τ)‖ ≤ R ∧
      ∀ t ∈ Set.Icc 0 (k * τ), x t = prev.1 t} := by
    intro k ⟨xk, hcont_k, h0_k, hint_k, hnorm_k⟩
    have hex := peano_local f hf (xk (k * τ)) M τ hM hτ hMτ (hbound_global _ hnorm_k)
    let y := Classical.choose hex
    have ⟨hy_cont, hy_0, _, hy_int⟩ := Classical.choose_spec hex
    let x : ℝ → Fin n → ℝ := fun t => if t ≤ k * τ then xk t else y (t - k * τ)
    have hkt_nn : 0 ≤ (k : ℝ) * τ := by positivity
    have hk1_eq : ((k + 1 : ℕ) : ℝ) * τ = (k : ℝ) * τ + τ := by push_cast; ring
    have hcont : ContinuousOn x (Set.Icc 0 (((k + 1 : ℕ) : ℝ) * τ)) := by
      have h1 : ContinuousOn x (Set.Icc 0 (k * τ)) := hcont_k.congr fun t ht => by simp [x, ht.2]
      have h2 : ContinuousOn x (Set.Icc (k * τ) (((k + 1 : ℕ) : ℝ) * τ)) := by
        have hy_sh : ContinuousOn (fun t => y (t - k * τ)) (Set.Icc (k * τ) (((k + 1 : ℕ) : ℝ) * τ)) :=
          hy_cont.comp (continuous_id.sub continuous_const).continuousOn
            fun t ht => ⟨by linarith [ht.1], by linarith [ht.2, hk1_eq]⟩
        exact hy_sh.congr fun t ht => by
          by_cases hle : t ≤ k * τ
          · have heq : t = k * τ := le_antisymm hle ht.1
            rw [heq]
            have hx_eq_xk : x (k * τ) = xk (k * τ) := by dsimp only [x]; rw [if_pos le_rfl]
            rw [hx_eq_xk]
            exact (by simpa [sub_self] using hy_0.symm)
          · simp [x, hle]
      rw [show Set.Icc 0 (((k + 1 : ℕ) : ℝ) * τ) =
        Set.Icc 0 (k * τ) ∪ Set.Icc (k * τ) (((k + 1 : ℕ) : ℝ) * τ) by
          ext t; constructor
          · intro ht; by_cases hle : t ≤ k * τ
            · exact Or.inl ⟨ht.1, hle⟩
            · exact Or.inr ⟨le_of_not_ge hle, ht.2⟩
          · rintro (ht | ht)
            · exact ⟨ht.1, ht.2.trans (by linarith [hk1_eq])⟩
            · exact ⟨hkt_nn.trans ht.1, ht.2⟩]
      exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    have h0 : x 0 = x₀ := by simp [x, hkt_nn, h0_k]
    have hint : ∀ t ∈ Set.Icc 0 (((k + 1 : ℕ) : ℝ) * τ),
        x t = x₀ + ∫ s in (0 : ℝ)..t, f (x s) := by
      intro t ht
      by_cases hle : t ≤ k * τ
      · rw [show x t = xk t by simp [x, hle], hint_k t ⟨ht.1, hle⟩]
        congr 1; refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le ht.1] at hs; simp [x, hs.2.trans hle]
      · have hge : k * τ ≤ t := le_of_not_ge hle
        have hsub_mem : t - k * τ ∈ Set.Icc 0 τ := ⟨by linarith, by linarith [ht.2, hk1_eq]⟩
        have hi1 : IntervalIntegrable (fun s => f (x s)) MeasureTheory.volume 0 (k * τ) :=
          (hf.comp_continuousOn (hcont.mono (Set.Icc_subset_Icc_right (by linarith [hk1_eq])))).intervalIntegrable_of_Icc hkt_nn
        have hi2 : IntervalIntegrable (fun s => f (x s)) MeasureTheory.volume (k * τ) t :=
          (hf.comp_continuousOn (hcont.mono (Set.Icc_subset_Icc hkt_nn ht.2))).intervalIntegrable_of_Icc hge
        have hxty : x t = y (t - k * τ) := by simp [x, hle]
        have hy_int_t : y (t - k * τ) = xk (k * τ) + ∫ s in (0 : ℝ)..(t - k * τ), f (y s) := hy_int (t - k * τ) hsub_mem
        rw [hxty, hy_int_t, hint_k (k * τ) ⟨hkt_nn, le_rfl⟩, add_assoc]
        congr 1
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        congr 1
        · refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le hkt_nn] at hs; simp [x, hs.2]
        · have hsh : ∫ s in (0 : ℝ)..(t - k * τ), f (y s) = ∫ s in (k * τ)..t, f (y (s - k * τ)) := by
            simpa [sub_self] using (intervalIntegral.integral_comp_sub_right (fun s => f (y s)) (k * τ)
              (a := k * τ) (b := t)).symm
          rw [hsh]; refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with s hs
          rw [Set.uIoc_of_le hge] at hs; simp [x, not_le.mpr hs.1]
    have hnorm : ‖x (((k + 1 : ℕ) : ℝ) * τ)‖ ≤ R :=
      hstep x (((k + 1 : ℕ) : ℝ) * τ) (by positivity) hcont hint _ ⟨by positivity, le_rfl⟩
    exact ⟨x, hcont, h0, hint, hnorm, fun t ht => by simp [x, ht.2]⟩
  let chain : (k : ℕ) → {x : ℝ → Fin n → ℝ //
      ContinuousOn x (Set.Icc 0 (k * τ)) ∧ x 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 (k * τ), x t = x₀ + ∫ s in (0 : ℝ)..t, f (x s)) ∧
      ‖x (k * τ)‖ ≤ R} :=
    Nat.rec
      ⟨fun _ => x₀, continuousOn_const, rfl, fun t ht => by
        have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1; subst ht0; simp, hR⟩
      (fun k prev => let s := nextStep k prev; ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1⟩)
  have hagree : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → ∀ t ∈ Set.Icc 0 (k₁ * τ), (chain k₂).1 t = (chain k₁).1 t := by
    intro k₁ k₂ h12
    induction h12 with
    | refl => intro _ _; rfl
    | @step m hm ih =>
      intro t ht
      have hmt : t ∈ Set.Icc 0 (m * τ) := ⟨ht.1, ht.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (le_of_lt hτ))⟩
      exact ((nextStep m (chain m)).2.2.2.2.2 t hmt).trans (ih t ht)
  let x : ℝ → Fin n → ℝ := fun t => (chain (Nat.ceil (t / τ) + 1)).1 t
  have hx_eq : ∀ k : ℕ, ∀ t ∈ Set.Icc 0 (k * τ), x t = (chain k).1 t := by
    intro k t ht
    set m := Nat.ceil (t / τ) + 1
    rcases le_total k m with hkm | hmk
    · exact hagree k m hkm t ht
    · have htm : t ∈ Set.Icc 0 (m * τ) := ⟨ht.1, by
        have h1 : t / τ ≤ (Nat.ceil (t / τ) : ℝ) := Nat.le_ceil _
        have h2 : t ≤ (Nat.ceil (t / τ) : ℝ) * τ := (div_le_iff₀ hτ).mp h1
        have h3 : (Nat.ceil (t / τ) : ℝ) * τ ≤ (m : ℝ) * τ := mul_le_mul_of_nonneg_right (by push_cast [m]; linarith) (le_of_lt hτ)
        linarith⟩
      exact (hagree m k hmk t htm).symm
  have hx_cont : ContinuousOn x (Set.Ici 0) := by
    intro t ht
    set k := Nat.ceil (t / τ) + 1
    have hlt : t < (k : ℝ) * τ := by
      have h1 : t / τ ≤ (Nat.ceil (t / τ) : ℝ) := Nat.le_ceil _
      have h2 : t ≤ (Nat.ceil (t / τ) : ℝ) * τ := (div_le_iff₀ hτ).mp h1
      push_cast [k]; linarith
    have hc := (chain k).2.1.congr (fun s hs => hx_eq k s hs)
    have hmem : Set.Icc 0 ((k : ℝ) * τ) ∈ nhdsWithin t (Set.Ici 0) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs1 hs2
      exact ⟨hs1, le_of_lt hs2⟩
    exact (hc t ⟨ht, le_of_lt hlt⟩).mono_of_mem_nhdsWithin hmem
  have hx_0 : x 0 = x₀ := by
    rw [hx_eq 0 0 ⟨le_rfl, by simp⟩]
    exact (chain 0).2.2.1
  have hx_int : ∀ t : ℝ, 0 ≤ t → x t = x₀ + ∫ s in (0 : ℝ)..t, f (x s) := by
    intro t ht
    set k := Nat.ceil (t / τ) + 1
    have htm : t ∈ Set.Icc 0 (k * τ) := ⟨ht, by
      have h1 : t / τ ≤ (Nat.ceil (t / τ) : ℝ) := Nat.le_ceil _
      have h2 : t ≤ (Nat.ceil (t / τ) : ℝ) * τ := (div_le_iff₀ hτ).mp h1
      push_cast [k]; linarith⟩
    rw [hx_eq k t htm, (chain k).2.2.2.1 t htm]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht] at hs
    rw [hx_eq k s ⟨hs.1, hs.2.trans htm.2⟩]
  have hx_deriv_pos : ∀ t : ℝ, 0 < t → HasDerivAt x (f (x t)) t := by
    intro t ht
    have hcont_t : ContinuousAt (fun s => f (x s)) t :=
      (hf.comp_continuousOn hx_cont).continuousAt (Ici_mem_nhds ht)
    have hsm : StronglyMeasurableAtFilter (fun s => f (x s)) (nhds t) MeasureTheory.volume :=
      (hf.comp_continuousOn hx_cont).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ici t |> fun ⟨u, hu, hm⟩ =>
        ⟨u, (nhdsWithin_eq_nhds.mpr (Ici_mem_nhds ht)) ▸ hu, hm⟩
    have hii : IntervalIntegrable (fun s => f (x s)) MeasureTheory.volume 0 t :=
      (hf.comp_continuousOn (hx_cont.mono Set.Icc_subset_Ici_self)).intervalIntegrable_of_Icc (le_of_lt ht)
    have hd := intervalIntegral.integral_hasDerivAt_right hii hsm hcont_t
    have hd' := hd.const_add x₀
    refine hd'.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hx_int s (le_of_lt hs)
  have hx_deriv_zero : HasDerivWithinAt x (f (x 0)) (Set.Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hc0 := (hf.comp_continuousOn hx_cont) 0 (Set.mem_Ici.mpr le_rfl)
    rw [Metric.continuousWithinAt_iff] at hc0
    obtain ⟨δ, hδ, hδ_lt⟩ := hc0 (ε / 2) (by linarith)
    refine ⟨δ, hδ, fun t ht htd => ?_⟩
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht.2)
    have hlt_δ : t < δ := by simpa [Real.dist_eq, abs_of_pos ht0] using htd
    have hii1 : IntervalIntegrable (fun s => f (x s)) MeasureTheory.volume 0 t :=
      (hf.comp_continuousOn (hx_cont.mono Set.Icc_subset_Ici_self)).intervalIntegrable_of_Icc (le_of_lt ht0)
    have hii2 : IntervalIntegrable (fun _ : ℝ => f (x 0)) MeasureTheory.volume 0 t := intervalIntegrable_const
    have hslope : slope x 0 t - f (x 0) = t⁻¹ • ∫ s in (0 : ℝ)..t, (f (x s) - f (x 0)) := by
      rw [slope_def_module, sub_zero, hx_int t (le_of_lt ht0)]
      conv_lhs => arg 1; arg 2; arg 2; rw [hx_0]
      rw [add_sub_cancel_left,
        intervalIntegral.integral_sub hii1 (intervalIntegrable_const (c := f (x 0))),
        intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul,
        inv_mul_cancel₀ (ne_of_gt ht0), one_smul]
    rw [dist_eq_norm, hslope, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
    have hbd : ‖∫ s in (0 : ℝ)..t, (f (x s) - f (x 0))‖ ≤ (ε / 2) * |t - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
        rw [Set.uIoc_of_le (le_of_lt ht0)] at hs
        have hsd : dist s 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2]
        exact le_of_lt (by simpa [dist_eq_norm] using hδ_lt (le_of_lt hs.1) hsd)
    rw [sub_zero, abs_of_pos ht0] at hbd
    calc t⁻¹ * ‖∫ s in (0 : ℝ)..t, (f (x s) - f (x 0))‖ ≤ t⁻¹ * (ε / 2 * t) :=
          mul_le_mul_of_nonneg_left hbd (le_of_lt (inv_pos.mpr ht0))
      _ = ε / 2 := by field_simp [ne_of_gt ht0]
      _ < ε := by linarith
  exact ⟨x, ⟨hx_cont, hx_deriv_pos, hx_deriv_zero⟩, hx_0⟩

lemma continuous_protocol1 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {α : Fin n → ℝ} (hα : ∀ i, 0 < α i ∧ α i < 1) : Continuous (protocol1 A α) := by
  refine continuous_pi fun i => (continuous_sigPow (hα i).1).comp ?_
  exact continuous_sum_univ _ fun j _ => continuous_const.mul ((continuous_apply j).sub (continuous_apply i))

lemma continuous_protocol2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {α : Fin n → Fin n → ℝ} (hα : ∀ i j, 0 < α i j ∧ α i j < 1) : Continuous (protocol2 A α) := by
  refine continuous_pi fun i => continuous_sum_univ _ fun j _ => ?_
  exact continuous_const.mul ((continuous_sigPow (hα i j).1).comp ((continuous_apply j).sub (continuous_apply i)))

lemma continuous_protocol3 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {α : Fin n → ℝ} (hα : ∀ i, 0 < α i ∧ α i < 1) : Continuous (protocol3 A α) := by
  refine continuous_pi fun i => continuous_sum_univ _ fun j _ => ?_
  exact continuous_const.mul (((continuous_sigPow (hα j).1).comp (continuous_apply j)).sub
    ((continuous_sigPow (hα i).1).comp (continuous_apply i)))

lemma protocol1_max_nonpos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : isNonnegMat A)
    {α : Fin n → ℝ} (x : Fin n → ℝ) (i : Fin n) (hi : ∀ j, x j ≤ x i) :
    protocol1 A α x i ≤ 0 := by
  have hsum : ∑ j ∈ Finset.univ.erase i, A i j * (x j - x i) ≤ 0 :=
    Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hA i j) (by linarith [hi j])
  by_contra hpos; push Not at hpos
  have h0 : ∑ j ∈ Finset.univ.erase i, A i j * (x j - x i) = 0 := le_antisymm hsum (sigPow_nonneg_iff.mp (le_of_lt hpos))
  simp only [protocol1, h0, sigPow_zero] at hpos; linarith

lemma protocol1_min_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : isNonnegMat A)
    {α : Fin n → ℝ} (x : Fin n → ℝ) (i : Fin n) (hi : ∀ j, x i ≤ x j) :
    0 ≤ protocol1 A α x i :=
  sigPow_nonneg_iff.mpr (Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (by linarith [hi j]))

lemma protocol2_max_nonpos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : isNonnegMat A)
    {α : Fin n → Fin n → ℝ} (x : Fin n → ℝ) (i : Fin n) (hi : ∀ j, x j ≤ x i) :
    protocol2 A α x i ≤ 0 :=
  Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hA i j) (by
    by_contra hpos; push Not at hpos
    linarith [sigPow_pos_iff.mp hpos, hi j])

lemma protocol2_min_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : isNonnegMat A)
    {α : Fin n → Fin n → ℝ} (x : Fin n → ℝ) (i : Fin n) (hi : ∀ j, x i ≤ x j) :
    0 ≤ protocol2 A α x i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (sigPow_nonneg_iff.mpr (by linarith [hi j]))

lemma isODESol_right_deriv {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {x : ℝ → Fin n → ℝ}
    (hx : isODESol f x) : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (f (x t)) (Set.Ici t) t := by
  intro t ht
  rcases lt_or_eq_of_le ht with hpos | rfl
  · exact (hx.2.1 t hpos).hasDerivWithinAt
  · exact hx.2.2

private lemma hasDerivWithinAt_right_of_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → E} {x : ℝ → E} {a b t : ℝ} (ht : a ≤ t) (hlt : t < b)
    (hg : ContinuousOn g (Set.Icc a b))
    (hx : ∀ s ∈ Set.Icc a b, x s = x a + ∫ r in a..s, g r) :
    HasDerivWithinAt x (g t) (Set.Ici t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hct : ContinuousWithinAt g (Set.Icc a b) t := hg t ⟨ht, le_of_lt hlt⟩
  rw [Metric.continuousWithinAt_iff] at hct
  obtain ⟨δ, hδ, hδ_lt⟩ := hct (ε / 2) (by linarith)
  refine ⟨min δ (b - t), lt_min hδ (by linarith), fun s hs hsd => ?_⟩
  have hts : t < s := lt_of_le_of_ne hs.1 (Ne.symm hs.2)
  have hdist_s : s - t < min δ (b - t) := by
    simpa [Real.dist_eq, abs_of_pos (sub_pos.mpr hts)] using hsd
  have hsb : s ≤ b := by linarith [(lt_of_lt_of_le hdist_s (min_le_right _ _))]
  have h1 : IntervalIntegrable g MeasureTheory.volume a t :=
    (hg.mono (Set.Icc_subset_Icc_right (le_of_lt hlt))).intervalIntegrable_of_Icc ht
  have h2 : IntervalIntegrable g MeasureTheory.volume t s :=
    (hg.mono (Set.Icc_subset_Icc ht hsb)).intervalIntegrable_of_Icc (le_of_lt hts)
  have h3 : IntervalIntegrable (fun _ : ℝ => g t) MeasureTheory.volume t s := intervalIntegrable_const
  have hslope : slope x t s - g t = (s - t)⁻¹ • ∫ r in t..s, (g r - g t) := by
    rw [slope_def_module, hx s ⟨le_trans ht (le_of_lt hts), hsb⟩, hx t ⟨ht, le_of_lt hlt⟩,
      add_sub_add_left_eq_sub, ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
      add_sub_cancel_left, intervalIntegral.integral_sub h2 h3,
      intervalIntegral.integral_const, smul_sub, smul_smul,
      inv_mul_cancel₀ (ne_of_gt (sub_pos.mpr hts)), one_smul]
  rw [dist_eq_norm, hslope, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sub_pos.mpr hts))]
  have hbd : ‖∫ r in t..s, (g r - g t)‖ ≤ (ε / 2) * |s - t| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => by
      rw [Set.uIoc_of_le (le_of_lt hts)] at hr
      have hrd : dist r t < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr.1)]
        linarith [hr.2, lt_of_lt_of_le hdist_s (min_le_left _ _)]
      exact le_of_lt (by simpa [dist_eq_norm] using hδ_lt ⟨le_trans ht (le_of_lt hr.1), le_trans hr.2 hsb⟩ hrd)
  rw [abs_of_pos (sub_pos.mpr hts)] at hbd
  calc (s - t)⁻¹ * ‖∫ r in t..s, (g r - g t)‖ ≤ (s - t)⁻¹ * (ε / 2 * (s - t)) :=
        mul_le_mul_of_nonneg_left hbd (le_of_lt (inv_pos.mpr (sub_pos.mpr hts)))
    _ = ε / 2 := by field_simp [ne_of_gt (sub_pos.mpr hts)]
    _ < ε := by linarith

/-- Local-interval max monotonicity (used to establish a priori norm bounds for Peano existence). -/
lemma norm_le_init_of_integral_eq {n : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (hf : Continuous f)
    (hmax_le : ∀ x i, (∀ j, x j ≤ x i) → f x i ≤ 0)
    (hmin_ge : ∀ x i, (∀ j, x i ≤ x j) → 0 ≤ f x i)
    (x₀ : Fin n → ℝ) (T : ℝ) (hT : 0 < T)
    (x : ℝ → Fin n → ℝ) (hcont : ContinuousOn x (Set.Icc 0 T))
    (hint : ∀ t ∈ Set.Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, f (x s)) :
    ∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ ‖x₀‖ := by
  -- Extend x constantly past T so we can apply max_antitoneOn_of_right_deriv on [0, ∞)
  let xe : ℝ → Fin n → ℝ := fun t => if t ≤ T then x t else x T
  let de : ℝ → Fin n → ℝ := fun t => if t < T then f (x t) else 0
  have hxe_cont : ContinuousOn xe (Set.Ici 0) := by
    have h1 : ContinuousOn xe (Set.Icc 0 T) := hcont.congr fun t ht => by simp [xe, ht.2]
    have h2 : ContinuousOn xe (Set.Ici T) := (continuousOn_const (c := x T)).congr fun t ht => by
      by_cases hle : t ≤ T
      · have heq : t = T := le_antisymm hle ht; simp only [xe, heq, le_rfl, ↓reduceIte]
      · simp only [xe, hle, ↓reduceIte]
    rw [show Set.Ici (0 : ℝ) = Set.Icc 0 T ∪ Set.Ici T by
      ext t; constructor
      · intro ht; by_cases hle : t ≤ T
        · exact Or.inl ⟨ht, hle⟩
        · exact Or.inr (le_of_not_ge hle)
      · rintro (ht | ht)
        · exact ht.1
        · exact le_trans (le_of_lt hT) ht]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Ici
  have hxe_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt xe (de t) (Set.Ici t) t := by
    intro t ht
    by_cases hlt : t < T
    · simp only [de, hlt, ↓reduceIte]
      have hx0_eq : x 0 = x₀ := by simpa using hint 0 ⟨le_rfl, le_of_lt hT⟩
      have hd := hasDerivWithinAt_right_of_integral_eq (x := x) ht hlt (hf.comp_continuousOn hcont)
        (fun s hs => by rw [hx0_eq]; exact hint s hs)
      refine hd.congr_of_eventuallyEq ?_ (by simp [xe, le_of_lt hlt])
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s _ hs2
      simp [xe, le_of_lt (Set.mem_Iio.mp hs2)]
    · simp only [de, hlt, ↓reduceIte]
      have hge : T ≤ t := le_of_not_gt hlt
      refine (hasDerivWithinAt_const t (Set.Ici t) (x T)).congr (fun s hs => ?_) ?_
      · by_cases hsle : s ≤ T
        · have heq : s = T := le_antisymm hsle (hge.trans hs); subst heq; simp [xe]
        · simp [xe, hsle]
      · by_cases htle : t ≤ T
        · have heq : t = T := le_antisymm htle hge; subst heq; simp [xe]
        · simp [xe, htle]
  have hmax := max_antitoneOn_of_right_deriv hn xe de hxe_cont hxe_deriv fun t ht i hi => by
    by_cases hlt : t < T
    · simp only [de, hlt, ↓reduceIte]
      exact hmax_le (x t) i fun j => by simpa [xe, le_of_lt hlt] using hi j
    · simp [de, hlt]
  have hmin := min_monotoneOn_of_right_deriv hn xe de hxe_cont hxe_deriv fun t ht i hi => by
    by_cases hlt : t < T
    · simp only [de, hlt, ↓reduceIte]
      exact hmin_ge (x t) i fun j => by simpa [xe, le_of_lt hlt] using hi j
    · simp [de, hlt]
  have hnorm := norm_antitoneOn_of_max_min hn xe hmax hmin
  intro t ht
  have h := hnorm (Set.mem_Ici.mpr le_rfl) ht.1 ht.1
  have h0 : xe 0 = x₀ := by simp [xe, le_of_lt hT, hint 0 ⟨le_rfl, le_of_lt hT⟩]
  have hxt : xe t = x t := by simp [xe, ht.2]
  change ‖xe t‖ ≤ ‖xe 0‖ at h
  rw [h0, hxt] at h; exact h

theorem prove_claim_4 : claim_4 := by
  intro n hn A hA _
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  constructor
  · intro α hα
    have hcont := continuous_protocol1 A hα
    refine ⟨hcont, fun x₀ => ⟨?_, ?_⟩⟩
    · exact peano_global_of_apriori_bound (protocol1 A α) hcont x₀ ‖x₀‖ le_rfl
        (fun x T hT hc hi => norm_le_init_of_integral_eq hn _ hcont (protocol1_max_nonpos hA) (protocol1_min_nonneg hA) x₀ T hT x hc hi)
    · intro x hx _
      have hmax := max_antitoneOn_of_right_deriv hn x (fun t => protocol1 A α (x t))
        hx.1 (isODESol_right_deriv hx) (fun t _ i hi => protocol1_max_nonpos hA (x t) i hi)
      have hmin := min_monotoneOn_of_right_deriv hn x (fun t => protocol1 A α (x t))
        hx.1 (isODESol_right_deriv hx) (fun t _ i hi => protocol1_min_nonneg hA (x t) i hi)
      have hnorm := norm_antitoneOn_of_max_min hn x hmax hmin
      exact ⟨hmax, hmin, hnorm, fun t ht => hnorm (Set.mem_Ici.mpr le_rfl) ht ht⟩
  · intro α hα
    have hcont := continuous_protocol2 A hα
    refine ⟨hcont, fun x₀ => ⟨?_, ?_⟩⟩
    · exact peano_global_of_apriori_bound (protocol2 A α) hcont x₀ ‖x₀‖ le_rfl
        (fun x T hT hc hi => norm_le_init_of_integral_eq hn _ hcont (protocol2_max_nonpos hA) (protocol2_min_nonneg hA) x₀ T hT x hc hi)
    · intro x hx _
      have hmax := max_antitoneOn_of_right_deriv hn x (fun t => protocol2 A α (x t))
        hx.1 (isODESol_right_deriv hx) (fun t _ i hi => protocol2_max_nonpos hA (x t) i hi)
      have hmin := min_monotoneOn_of_right_deriv hn x (fun t => protocol2 A α (x t))
        hx.1 (isODESol_right_deriv hx) (fun t _ i hi => protocol2_min_nonneg hA (x t) i hi)
      have hnorm := norm_antitoneOn_of_max_min hn x hmax hmin
      exact ⟨hmax, hmin, hnorm, fun t ht => hnorm (Set.mem_Ici.mpr le_rfl) ht ht⟩

theorem prove_claim_5 : claim_5 := by
  intro n A hA _ hT
  obtain ⟨r, hr⟩ := hT
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨r, Finset.mem_univ r⟩
  have hconst_of_pos_min : ∀ ξ : Fin n → ℝ,
      (∀ i : Fin n, (∀ j, ξ j ≤ ξ i) → ∀ j ∈ Finset.univ.erase i, 0 < A i j → ξ j = ξ i) →
      (∀ i : Fin n, (∀ j, ξ i ≤ ξ j) → ∀ j ∈ Finset.univ.erase i, 0 < A i j → ξ j = ξ i) →
      ∃ c : ℝ, ξ = fun _ => c := by
    intro ξ hmax_eq hmin_eq
    set m := Finset.univ.inf' hne ξ
    set M := Finset.univ.sup' hne ξ
    have hno_min : ∀ v : Fin n, m < ξ v → ∀ w : Fin n, hasPath A v w → m < ξ w := by
      intro v hv w hp
      induction hp with
      | refl => exact hv
      | @tail b c _ hbc ih =>
        by_contra hc; push Not at hc
        have hcb : ξ c = m := le_antisymm hc (Finset.inf'_le ξ (Finset.mem_univ c))
        have hne_bc : b ≠ c := fun h => by subst h; linarith
        have := hmin_eq c (fun j => by rw [hcb]; exact Finset.inf'_le ξ (Finset.mem_univ j))
          b (Finset.mem_erase.mpr ⟨hne_bc, Finset.mem_univ b⟩) hbc
        linarith
    have hno_max : ∀ v : Fin n, ξ v < M → ∀ w : Fin n, hasPath A v w → ξ w < M := by
      intro v hv w hp
      induction hp with
      | refl => exact hv
      | @tail b c _ hbc ih =>
        by_contra hc; push Not at hc
        have hcb : ξ c = M := le_antisymm (Finset.le_sup' ξ (Finset.mem_univ c)) hc
        have hne_bc : b ≠ c := fun h => by subst h; linarith
        have := hmax_eq c (fun j => by rw [hcb]; exact Finset.le_sup' ξ (Finset.mem_univ j))
          b (Finset.mem_erase.mpr ⟨hne_bc, Finset.mem_univ b⟩) hbc
        linarith
    have hmM : m = M := by
      by_contra hneq
      have hlt : m < M := lt_of_le_of_ne
        ((Finset.inf'_le ξ (Finset.mem_univ r)).trans (Finset.le_sup' ξ (Finset.mem_univ r))) hneq
      by_cases hrm : m < ξ r
      · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' hne ξ
        linarith [hno_min r hrm k (hr k)]
      · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' hne ξ
        linarith [hno_max r (by linarith) k (hr k)]
    exact ⟨m, funext fun i => le_antisymm ((Finset.le_sup' ξ (Finset.mem_univ i)).trans_eq hmM.symm)
      (Finset.inf'_le ξ (Finset.mem_univ i))⟩
  constructor
  · intro α _ ξ
    constructor
    · intro h0
      refine hconst_of_pos_min ξ (fun i hi j hj haj => ?_) (fun i hi j hj haj => ?_)
      · have hs : ∑ k ∈ Finset.univ.erase i, A i k * (ξ k - ξ i) = 0 :=
          sigPow_eq_zero_iff.mp (congrFun h0 i)
        have hle : ∀ k ∈ Finset.univ.erase i, A i k * (ξ k - ξ i) ≤ 0 := fun k _ =>
          mul_nonpos_of_nonneg_of_nonpos (hA i k) (by linarith [hi k])
        have ht : A i j * (ξ j - ξ i) = 0 := by
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => neg_nonneg.mpr (hle k ‹_›))).mp
            (by rw [Finset.sum_neg_distrib, hs, neg_zero]) j hj
          linarith
        linarith [(mul_eq_zero.mp ht).resolve_left (ne_of_gt haj)]
      · have hs : ∑ k ∈ Finset.univ.erase i, A i k * (ξ k - ξ i) = 0 :=
          sigPow_eq_zero_iff.mp (congrFun h0 i)
        have hge : ∀ k ∈ Finset.univ.erase i, 0 ≤ A i k * (ξ k - ξ i) := fun k _ =>
          mul_nonneg (hA i k) (by linarith [hi k])
        have ht : A i j * (ξ j - ξ i) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg hge).mp hs j hj
        linarith [(mul_eq_zero.mp ht).resolve_left (ne_of_gt haj)]
    · rintro ⟨c, rfl⟩; ext i; simp [protocol1, sigPow_zero]
  · intro α _ ξ
    constructor
    · intro h0
      refine hconst_of_pos_min ξ (fun i hi j hj haj => ?_) (fun i hi j hj haj => ?_)
      · have hs : ∑ k ∈ Finset.univ.erase i, A i k * sigPow (α i k) (ξ k - ξ i) = 0 := congrFun h0 i
        have hle : ∀ k ∈ Finset.univ.erase i, A i k * sigPow (α i k) (ξ k - ξ i) ≤ 0 := fun k _ =>
          mul_nonpos_of_nonneg_of_nonpos (hA i k) (by
            by_contra hp; push Not at hp; linarith [sigPow_pos_iff.mp hp, hi k])
        have ht : A i j * sigPow (α i j) (ξ j - ξ i) = 0 := by
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => neg_nonneg.mpr (hle k ‹_›))).mp
            (by rw [Finset.sum_neg_distrib, hs, neg_zero]) j hj
          linarith
        linarith [sigPow_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left (ne_of_gt haj))]
      · have hs : ∑ k ∈ Finset.univ.erase i, A i k * sigPow (α i k) (ξ k - ξ i) = 0 := congrFun h0 i
        have hge : ∀ k ∈ Finset.univ.erase i, 0 ≤ A i k * sigPow (α i k) (ξ k - ξ i) := fun k _ =>
          mul_nonneg (hA i k) (sigPow_nonneg_iff.mpr (by linarith [hi k]))
        have ht : A i j * sigPow (α i j) (ξ j - ξ i) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg hge).mp hs j hj
        linarith [sigPow_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left (ne_of_gt haj))]
    · rintro ⟨c, rfl⟩; ext i; simp [protocol2, sigPow_zero]

/- ======================================================================
   Block 4: Protocol (2)/(4) Lyapunov engines, Theorem 1 (claim_8), Cor 3 (claim_9)
   ====================================================================== -/

/-- Key lower bound for ∑ |y_i|^{2α_i} / (∑ (ω_i/(1+α_i)) |y_i|^{1+α_i})^{2α_0/(1+α_0)}. -/
lemma sigPow_ratio_lower_bound {V : Type*} [Fintype V] [Nonempty V]
    (ω α y : V → ℝ) (B : ℝ)
    (hω : ∀ i, 0 < ω i) (hα : ∀ i, 0 < α i ∧ α i < 1)
    (hB_pos : 0 < B) (hy_le : ∀ i, |y i| ≤ B) :
    let α₀ := Finset.univ.sup' Finset.univ_nonempty α
    let p := 2 * α₀ / (1 + α₀)
    let W := ∑ i : V, (ω i / (1 + α i)) ^ p
    let C := (1 / W) * Finset.univ.inf' Finset.univ_nonempty
      (fun i => B ^ (2 * α i - (1 + α i) * p))
    0 < p ∧ p < 1 ∧ 0 < C ∧
    C * (∑ i : V, ω i / (1 + α i) * |y i| ^ (1 + α i)) ^ p ≤ ∑ i : V, (sigPow (α i) (y i)) ^ 2 := by
  set α₀ := Finset.univ.sup' Finset.univ_nonempty α
  obtain ⟨iM, _, hiM⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty α
  have hα0_pos : 0 < α₀ := by rw [show α₀ = α iM from hiM]; exact (hα iM).1
  have hα0_lt1 : α₀ < 1 := by rw [show α₀ = α iM from hiM]; exact (hα iM).2
  set p := 2 * α₀ / (1 + α₀)
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  set W := ∑ i : V, (ω i / (1 + α i)) ^ p
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (div_pos (hω i) (by linarith [(hα i).1])) p) Finset.univ_nonempty
  set mB := Finset.univ.inf' Finset.univ_nonempty (fun i => B ^ (2 * α i - (1 + α i) * p))
  have hmB_pos : 0 < mB := by
    obtain ⟨im, _, him⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => B ^ (2 * α i - (1 + α i) * p))
    rw [show mB = B ^ (2 * α im - (1 + α im) * p) from him]; exact Real.rpow_pos_of_pos hB_pos _
  set C := (1 / W) * mB
  have hC_pos : 0 < C := mul_pos (div_pos one_pos hW_pos) hmB_pos
  refine ⟨hp0, hp1, hC_pos, ?_⟩
  by_cases hy0 : ∀ i : V, y i = 0
  · have hsum0 : ∑ i : V, ω i / (1 + α i) * |y i| ^ (1 + α i) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hy0 i, Real.zero_rpow (by linarith [(hα i).1] : (1 + α i) ≠ 0)]
    rw [hsum0, Real.zero_rpow (ne_of_gt hp0), mul_zero]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · push Not at hy0
    have hV_term_nn : ∀ i : V, 0 ≤ ω i / (1 + α i) * |y i| ^ (1 + α i) := fun i =>
      mul_nonneg (le_of_lt (div_pos (hω i) (by linarith [(hα i).1]))) (Real.rpow_nonneg (abs_nonneg _) _)
    have hstep1 := (pow_sum_ineq Finset.univ (fun i => ω i / (1 + α i) * |y i| ^ (1 + α i)) p
      (fun i _ => hV_term_nn i) hp0 (le_of_lt hp1)).1
    obtain ⟨l, _, hl⟩ := Finset.exists_max_image Finset.univ (fun i => |y i| ^ ((1 + α i) * p)) Finset.univ_nonempty
    have hyl_pos : 0 < |y l| := by
      obtain ⟨j, hj⟩ := hy0
      have hjp : 0 < |y j| ^ ((1 + α j) * p) := Real.rpow_pos_of_pos (abs_pos.mpr hj) _
      have hlp : 0 < |y l| ^ ((1 + α l) * p) := lt_of_lt_of_le hjp (hl j (Finset.mem_univ j))
      by_contra hc; push Not at hc
      have : |y l| = 0 := le_antisymm hc (abs_nonneg _)
      rw [this, Real.zero_rpow (ne_of_gt (mul_pos (by linarith [(hα l).1]) hp0))] at hlp; linarith
    have hstep2 : ∑ i : V, (ω i / (1 + α i) * |y i| ^ (1 + α i)) ^ p ≤ W * |y l| ^ ((1 + α l) * p) := by
      calc ∑ i : V, (ω i / (1 + α i) * |y i| ^ (1 + α i)) ^ p
          = ∑ i : V, (ω i / (1 + α i)) ^ p * |y i| ^ ((1 + α i) * p) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Real.mul_rpow (le_of_lt (div_pos (hω i) (by linarith [(hα i).1]))) (Real.rpow_nonneg (abs_nonneg _) _),
                ← Real.rpow_mul (abs_nonneg _)]
        _ ≤ ∑ i : V, (ω i / (1 + α i)) ^ p * |y l| ^ ((1 + α l) * p) :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hl i (Finset.mem_univ i))
                (Real.rpow_nonneg (le_of_lt (div_pos (hω i) (by linarith [(hα i).1]))) _)
        _ = W * |y l| ^ ((1 + α l) * p) := (Finset.sum_mul _ _ _).symm
    have hexp_le : 2 * α l - (1 + α l) * p ≤ 0 := by
      have hαl : α l ≤ α₀ := Finset.le_sup' α (Finset.mem_univ l)
      have h1 : 0 < 1 + α₀ := by linarith
      have h2 : 0 < 1 + α l := by linarith [(hα l).1]
      have : 2 * α l - (1 + α l) * (2 * α₀ / (1 + α₀)) = 2 * (α l - α₀) / (1 + α₀) := by field_simp [ne_of_gt h1]; ring
      rw [show p = 2 * α₀ / (1 + α₀) from rfl, this]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt h1)
    have hpow_ge : mB ≤ |y l| ^ (2 * α l - (1 + α l) * p) := by
      calc mB ≤ B ^ (2 * α l - (1 + α l) * p) := Finset.inf'_le _ (Finset.mem_univ l)
        _ ≤ |y l| ^ (2 * α l - (1 + α l) * p) :=
            Real.rpow_le_rpow_of_nonpos hyl_pos (hy_le l) hexp_le
    calc C * (∑ i : V, ω i / (1 + α i) * |y i| ^ (1 + α i)) ^ p
        ≤ (1 / W) * mB * (W * |y l| ^ ((1 + α l) * p)) :=
            mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (le_of_lt hC_pos)
      _ = mB * |y l| ^ ((1 + α l) * p) := by field_simp [ne_of_gt hW_pos]
      _ ≤ |y l| ^ (2 * α l - (1 + α l) * p) * |y l| ^ ((1 + α l) * p) :=
            mul_le_mul_of_nonneg_right hpow_ge (Real.rpow_nonneg (le_of_lt hyl_pos) _)
      _ = |y l| ^ (2 * α l) := by
            rw [← Real.rpow_add hyl_pos]; congr 1; ring
      _ = (sigPow (α l) (y l)) ^ 2 := (sigPow_sq (hα l).1).symm
      _ ≤ ∑ i : V, (sigPow (α i) (y i)) ^ 2 :=
            Finset.single_le_sum (f := fun i => (sigPow (α i) (y i)) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ l)

/-- Uniform spectral lower bound K₁ > 0 for ξ^T B ξ / ξ^T ξ over vectors whose nonzero entries do not all have the same sign. -/
lemma mixed_sign_quad_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {ω : V → ℝ}
    (hA : isNonnegMat A) (hSC : isStronglyConnected A)
    (hω : ∀ i, 0 < ω i) (hωL : ∀ j, ∑ i, ω i * graphLaplacian A i j = 0) :
    let B := (1 / 2 : ℝ) • (Matrix.diagonal ω * graphLaplacian A + (graphLaplacian A).transpose * Matrix.diagonal ω)
    ∃ K₁ : ℝ, 0 < K₁ ∧
      ∀ ξ : V → ℝ, (∑ i : V, ω i * ξ i = 0) →
        ∀ s : V → ℝ, (∀ i, (0 < s i ↔ 0 < ξ i) ∧ (s i < 0 ↔ ξ i < 0)) →
          K₁ * ∑ i : V, (s i) ^ 2 ≤ dotProduct s (B.mulVec s) := by
  set B := (1 / 2 : ℝ) • (Matrix.diagonal ω * graphLaplacian A + (graphLaplacian A).transpose * Matrix.diagonal ω)
  set W := Matrix.diagonal ω * A + A.transpose * Matrix.diagonal ω
  have hW_nn : isNonnegMat W := fun i j => by
    simp only [W, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]
    exact add_nonneg (mul_nonneg (le_of_lt (hω i)) (hA i j)) (mul_nonneg (hA j i) (le_of_lt (hω j)))
  have hW_symm : W.IsSymm := by
    ext i j; simp [W, Matrix.transpose_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
  have hW_sc : isStronglyConnected W := by
    intro u v huv
    have hpath := hSC u v huv
    clear huv
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      refine Relation.ReflTransGen.tail ih ?_
      simp only [hasEdge, W, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]
      exact add_pos_of_pos_of_nonneg (mul_pos (hω c) hbc) (mul_nonneg (hA b c) (le_of_lt (hω b)))
  have hB_eq : B = (1 / 2 : ℝ) • graphLaplacian W := by
    have hcol : ∀ i : V, ∑ j ∈ Finset.univ.erase i, ω i * A i j = ∑ j ∈ Finset.univ.erase i, A j i * ω j := by
      intro i
      have h := hωL i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
      have hd : graphLaplacian A i i = ∑ k ∈ Finset.univ.erase i, A i k := by simp [graphLaplacian]
      rw [hd, Finset.mul_sum] at h
      have hrest : ∑ j ∈ Finset.univ.erase i, ω j * graphLaplacian A j i = -∑ j ∈ Finset.univ.erase i, A j i * ω j := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j hj => by simp [graphLaplacian, Finset.ne_of_mem_erase hj]; ring
      linarith
    ext i j
    simp only [B, W, graphLaplacian, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
    congr 1
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      have hc := hcol i
      have hswap : ∑ k ∈ Finset.univ.erase i, A k i * ω k = ∑ k ∈ Finset.univ.erase i, ω k * A k i :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      have hdiag : ∑ k ∈ Finset.univ.erase i, A i k * ω i = ∑ k ∈ Finset.univ.erase i, ω i * A i k :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      linarith [hc, hswap, hdiag]
    · simp [hij, Ne.symm hij]; ring
  let U : Set (V → ℝ) := {s | (∑ i : V, (s i) ^ 2 = 1) ∧ (∀ i, 0 ≤ s i → ∃ j, s j ≤ 0) ∧ (∀ i, s i ≤ 0 → ∃ j, 0 ≤ s j)}
  by_cases hUne : U.Nonempty
  · have hU_eq : U = ({s : V → ℝ | ∑ i : V, (s i) ^ 2 = 1}) ∩
        ((⋂ i : V, ({s | s i < 0} ∪ ⋃ j : V, {s | s j ≤ 0})) ∩
         (⋂ i : V, ({s | 0 < s i} ∪ ⋃ j : V, {s | 0 ≤ s j}))) := by
      ext s; simp only [U, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun i => by by_cases hi : 0 ≤ s i; exact Or.inr (h2 i hi); exact Or.inl (lt_of_not_ge hi),
          fun i => by by_cases hi : s i ≤ 0; exact Or.inr (h3 i hi); exact Or.inl (lt_of_not_ge hi)⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, fun i hi => (h2 i).resolve_left (not_lt.mpr hi), fun i hi => (h3 i).resolve_left (not_lt.mpr hi)⟩
    have hU_closed : IsClosed U := by
      change IsClosed ({s : V → ℝ | ∑ i : V, (s i) ^ 2 = 1} ∩ ({s | ∀ i, 0 ≤ s i → ∃ j, s j ≤ 0} ∩ {s | ∀ i, s i ≤ 0 → ∃ j, 0 ≤ s j}))
      refine IsClosed.inter (isClosed_eq (continuous_sum_univ _ fun i _ => (continuous_apply i).pow 2) continuous_const) ?_
      refine IsClosed.inter ?_ ?_
      · have : {s : V → ℝ | ∀ i, 0 ≤ s i → ∃ j, s j ≤ 0} =
            ({s : V → ℝ | ∀ i, s i ≤ 0} ∪ {s : V → ℝ | ∃ j, s j ≤ 0}) := by
          ext s; constructor
          · intro h; by_cases ha : ∀ i, s i ≤ 0; exact Or.inl ha
            push Not at ha; obtain ⟨i, hi⟩ := ha; exact Or.inr (h i (le_of_lt hi))
          · rintro (ha | ⟨j, hj⟩) i _; exact ⟨i, ha i⟩; exact ⟨j, hj⟩
        have hcl_ex : IsClosed {s : V → ℝ | ∃ j : V, s j ≤ 0} := by
          rw [show {s : V → ℝ | ∃ j : V, s j ≤ 0} = ⋃ j : V, {s | s j ≤ 0} by ext; simp]
          exact isClosed_iUnion_of_finite fun j => isClosed_le (continuous_apply j) continuous_const
        have hcl_all : IsClosed {s : V → ℝ | ∀ i : V, s i ≤ 0} := by
          rw [show {s : V → ℝ | ∀ i : V, s i ≤ 0} = ⋂ i : V, {s | s i ≤ 0} by ext; simp]
          exact isClosed_iInter fun i => isClosed_le (continuous_apply i) continuous_const
        rw [this]; exact hcl_all.union hcl_ex
      · have : {s : V → ℝ | ∀ i, s i ≤ 0 → ∃ j, 0 ≤ s j} =
            ({s : V → ℝ | ∀ i, 0 ≤ s i} ∪ {s : V → ℝ | ∃ j, 0 ≤ s j}) := by
          ext s; constructor
          · intro h; by_cases ha : ∀ i, 0 ≤ s i; exact Or.inl ha
            push Not at ha; obtain ⟨i, hi⟩ := ha; exact Or.inr (h i (le_of_lt hi))
          · rintro (ha | ⟨j, hj⟩) i _; exact ⟨i, ha i⟩; exact ⟨j, hj⟩
        have hcl_ex : IsClosed {s : V → ℝ | ∃ j : V, 0 ≤ s j} := by
          rw [show {s : V → ℝ | ∃ j : V, 0 ≤ s j} = ⋃ j : V, {s | 0 ≤ s j} by ext; simp]
          exact isClosed_iUnion_of_finite fun j => isClosed_le continuous_const (continuous_apply j)
        have hcl_all : IsClosed {s : V → ℝ | ∀ i : V, 0 ≤ s i} := by
          rw [show {s : V → ℝ | ∀ i : V, 0 ≤ s i} = ⋂ i : V, {s | 0 ≤ s i} by ext; simp]
          exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
        rw [this]; exact hcl_all.union hcl_ex
    have hU_bdd : U ⊆ Metric.closedBall 0 1 := by
      intro s hs
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
      rw [Real.norm_eq_abs]
      have hsq : (s i) ^ 2 ≤ 1 := by
        calc (s i) ^ 2 ≤ ∑ k : V, (s k) ^ 2 := Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ i)
          _ = 1 := hs.1
      nlinarith [sq_abs (s i), abs_nonneg (s i)]
    have hU_comp : IsCompact U := (isCompact_closedBall 0 1).of_isClosed_subset hU_closed hU_bdd
    let q : (V → ℝ) → ℝ := fun s => dotProduct s (B.mulVec s)
    have hq_cont : Continuous q := by
      refine continuous_sum_univ _ fun i _ => (continuous_apply i).mul ?_
      exact continuous_sum_univ _ fun j _ => continuous_const.mul (continuous_apply j)
    obtain ⟨s₀, hs₀U, hs₀min⟩ := hU_comp.exists_isMinOn hUne hq_cont.continuousOn
    have hq_pos : 0 < q s₀ := by
      have hq_eq : ∀ s : V → ℝ, q s = (1 / 4 : ℝ) * ∑ i : V, ∑ j : V, W i j * (s j - s i) ^ 2 := fun s => by
        simp only [q, hB_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, graphLaplacian_quad_symm hW_symm]
        ring
      rw [hq_eq]
      have hnn : 0 ≤ (1 / 4 : ℝ) * ∑ i : V, ∑ j : V, W i j * (s₀ j - s₀ i) ^ 2 :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => mul_nonneg (hW_nn i j) (sq_nonneg _))
      refine lt_of_le_of_ne hnn (Ne.symm fun h0 => ?_)
      have hsum0 : ∑ i : V, ∑ j : V, W i j * (s₀ j - s₀ i) ^ 2 = 0 := by linarith
      have hLs : (graphLaplacian W).mulVec s₀ = 0 := by
        ext i; rw [graphLaplacian_mulVec_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
          Finset.sum_nonneg fun c _ => mul_nonneg (hW_nn a c) (sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
        have hj := (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
          mul_nonneg (hW_nn i c) (sq_nonneg _)).mp hi j (Finset.mem_univ j)
        rcases mul_eq_zero.mp hj with hw | hsq
        · simp [hw]
        · have := sq_eq_zero_iff.mp hsq; simp [show s₀ i - s₀ j = 0 by linarith]
      have ⟨v₀, hv₀⟩ : ∃ v₀ : V, True := by
        by_contra hemp; push Not at hemp
        have : IsEmpty V := ⟨fun v => hemp v⟩
        have := hs₀U.1; simp at this
      have htree : hasSpanningTree W := ⟨v₀, fun v => by
        by_cases h : v = v₀; subst h; exact Relation.ReflTransGen.refl; exact hW_sc v₀ v (Ne.symm h)⟩
      have hconst := graphLaplacian_ker_const_of_spanningTree hW_nn htree hLs
      have hs0_ne : s₀ v₀ ≠ 0 := by
        intro h0
        have : ∑ i : V, (s₀ i) ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by rw [hconst i v₀, h0]; simp
        linarith [hs₀U.1]
      rcases lt_or_gt_of_ne hs0_ne with hneg | hpos
      · obtain ⟨j, hj⟩ := hs₀U.2.2 v₀ (le_of_lt hneg)
        rw [hconst j v₀] at hj; linarith
      · obtain ⟨j, hj⟩ := hs₀U.2.1 v₀ (le_of_lt hpos)
        rw [hconst j v₀] at hj; linarith
    refine ⟨q s₀, hq_pos, fun ξ hξ s hs => ?_⟩
    by_cases hs0 : ∑ i : V, (s i) ^ 2 = 0
    · rw [hs0, mul_zero]
      simp only [hB_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, graphLaplacian_quad_symm hW_symm]
      exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => mul_nonneg (hW_nn i j) (sq_nonneg _)))
    · have hsum_pos : 0 < ∑ i : V, (s i) ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hs0)
      set r := Real.sqrt (∑ i : V, (s i) ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hsum_pos
      let sn : V → ℝ := fun i => s i / r
      have hsnU : sn ∈ U := by
        refine ⟨?_, ?_, ?_⟩
        · calc ∑ i : V, (s i / r) ^ 2 = (∑ i : V, (s i) ^ 2) / r ^ 2 := by
                rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => div_pow _ _ _
            _ = 1 := by rw [Real.sq_sqrt (le_of_lt hsum_pos), div_self (ne_of_gt hsum_pos)]
        · intro i hi
          have hsi : 0 ≤ s i := by
            have := mul_nonneg hi (le_of_lt hr_pos); simpa [sn, div_mul_cancel₀ _ (ne_of_gt hr_pos)] using this
          have hξi : 0 ≤ ξ i := by
            by_contra hc; push Not at hc; linarith [(hs i).2.mpr hc]
          by_cases hξpos : 0 < ξ i
          · obtain ⟨j, hj⟩ : ∃ j : V, ξ j < 0 := by
              by_contra h; push Not at h
              have := Finset.sum_pos' (fun k _ => mul_nonneg (le_of_lt (hω k)) (h k))
                ⟨i, Finset.mem_univ i, mul_pos (hω i) hξpos⟩
              linarith
            exact ⟨j, div_nonpos_of_nonpos_of_nonneg (le_of_lt ((hs j).2.mpr hj)) (le_of_lt hr_pos)⟩
          · have hξ0 : ξ i = 0 := le_antisymm (not_lt.mp hξpos) hξi
            have : s i = 0 := by
              by_contra hne; rcases lt_or_gt_of_ne hne with h | h
              · linarith [(hs i).2.mp h]
              · linarith [(hs i).1.mp h]
            exact ⟨i, by simp [sn, this]⟩
        · intro i hi
          have hsi : s i ≤ 0 := by
            have := mul_nonpos_of_nonpos_of_nonneg hi (le_of_lt hr_pos); simpa [sn, div_mul_cancel₀ _ (ne_of_gt hr_pos)] using this
          have hξi : ξ i ≤ 0 := by
            by_contra hc; push Not at hc; linarith [(hs i).1.mpr hc]
          by_cases hξneg : ξ i < 0
          · obtain ⟨j, hj⟩ : ∃ j : V, 0 < ξ j := by
              by_contra h; push Not at h
              have := finset_sum_neg_of_nonpos (fun k _ => mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hω k)) (h k))
                (Finset.mem_univ i) (mul_neg_of_pos_of_neg (hω i) hξneg)
              linarith
            exact ⟨j, div_nonneg (le_of_lt ((hs j).1.mpr hj)) (le_of_lt hr_pos)⟩
          · have hξ0 : ξ i = 0 := le_antisymm hξi (not_lt.mp hξneg)
            have : s i = 0 := by
              by_contra hne; rcases lt_or_gt_of_ne hne with h | h
              · linarith [(hs i).2.mp h]
              · linarith [(hs i).1.mp h]
            exact ⟨i, by simp [sn, this]⟩
      have hmin := hs₀min hsnU
      change q s₀ * ∑ i : V, (s i) ^ 2 ≤ q s
      have hscale : q s = r ^ 2 * q sn := by
        have hs_eq : s = r • sn := by ext i; simp [sn, mul_div_cancel₀ _ (ne_of_gt hr_pos)]
        simp only [q]; conv_lhs => rw [hs_eq]
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
      rw [hscale, Real.sq_sqrt (le_of_lt hsum_pos)]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hmin (le_of_lt hsum_pos)
  · refine ⟨1, one_pos, fun ξ hξ s hs => ?_⟩
    have hcard_le : Fintype.card V ≤ 1 := by
      by_contra hgt; push Not at hgt
      obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card hgt
      let s0 : V → ℝ := fun i => if i = a then (1 / Real.sqrt 2) else if i = b then -(1 / Real.sqrt 2) else 0
      apply hUne
      refine ⟨s0, ?_, ?_, ?_⟩
      · have hsum : ∑ i : V, (s0 i) ^ 2 = (1 / Real.sqrt 2) ^ 2 + (-(1 / Real.sqrt 2)) ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
          rw [← Finset.add_sum_erase _ _ hb_mem]
          have hrest : ∑ i ∈ (Finset.univ.erase a).erase b, (s0 i) ^ 2 = 0 :=
            Finset.sum_eq_zero fun i hi => by
              have hia : i ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
              have hib : i ≠ b := Finset.ne_of_mem_erase hi
              simp [s0, hia, hib]
          rw [hrest, add_zero]
          simp only [s0, ↓reduceIte, hab.symm]
        rw [hsum, neg_sq, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      · intro _ _; exact ⟨b, by simp [s0, hab.symm]⟩
      · intro _ _; exact ⟨a, by simp [s0]⟩
    have hξ0 : ∀ i : V, ξ i = 0 := by
      intro i
      have hsum : ∑ j : V, ω j * ξ j = ω i * ξ i :=
        Finset.sum_eq_single i (fun j _ hji => (hji (Fintype.card_le_one_iff.mp hcard_le j i)).elim)
          (fun hi => (hi (Finset.mem_univ i)).elim)
      rw [hsum] at hξ
      exact (mul_eq_zero.mp hξ).resolve_left (ne_of_gt (hω i))
    have hs0 : s = 0 := by
      ext i
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · linarith [(hs i).2.mp h, hξ0 i]
      · linarith [(hs i).1.mp h, hξ0 i]
    subst hs0; simp

/-- Helper: shift a vector ODE max bound to arbitrary starting time t₀ and finite index type V. -/
lemma max_le_init_of_right_deriv_V {V : Type*} [Fintype V] [Nonempty V]
    (x d : ℝ → V → ℝ) (t₀ : ℝ)
    (hcont : ContinuousOn x (Set.Ici t₀))
    (hderiv : ∀ t : ℝ, t₀ ≤ t → HasDerivWithinAt x (d t) (Set.Ici t) t)
    (hmax : ∀ t : ℝ, t₀ ≤ t → ∀ i : V, (∀ j : V, x t j ≤ x t i) → d t i ≤ 0) :
    ∀ t : ℝ, t₀ ≤ t → ∀ i : V, x t i ≤ Finset.univ.sup' Finset.univ_nonempty (fun j => x t₀ j) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hanti := max_antitoneOn_of_right_deriv Fintype.card_pos
    (fun s k => x (t₀ + s) (e.symm k))
    (fun s k => d (t₀ + s) (e.symm k))
    (by
      refine continuousOn_pi.mpr fun k => ?_
      intro s hs
      have hsh : ContinuousWithinAt (fun r => t₀ + r) (Set.Ici 0) s :=
        (continuous_const.add continuous_id).continuousWithinAt
      have hcomp := ((continuous_apply (e.symm k)).continuousAt.comp_continuousWithinAt
        (hcont (t₀ + s) (show t₀ ≤ t₀ + s by have : 0 ≤ s := hs; linarith))).comp hsh (fun r hr => show t₀ ≤ t₀ + r by have : 0 ≤ r := hr; linarith)
      exact hcomp)
    (fun s hs => by
      have hsh : HasDerivWithinAt (fun r => t₀ + r) 1 (Set.Ici s) s := by
        simpa using (hasDerivWithinAt_id s (Set.Ici s)).const_add t₀
      have hx_s : HasDerivWithinAt (fun r => x (t₀ + r)) (d (t₀ + s)) (Set.Ici s) s := by
        have hss : 0 ≤ s := Set.mem_Ici.mp hs
        have hcomp := (hderiv (t₀ + s) (by linarith)).scomp s hsh
          (show Set.MapsTo (fun r => t₀ + r) (Set.Ici s) (Set.Ici (t₀ + s)) from
            fun r hr => show t₀ + s ≤ t₀ + r by have : s ≤ r := Set.mem_Ici.mp hr; linarith)
        have h1 : HasDerivWithinAt (fun r => x (t₀ + r)) ((1 : ℝ) • d (t₀ + s)) (Set.Ici s) s := hcomp
        simpa [one_smul] using h1
      let L : (V → ℝ) →L[ℝ] (Fin (Fintype.card V) → ℝ) :=
        LinearMap.toContinuousLinearMap {
          toFun := fun v k => v (e.symm k)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact L.hasFDerivAt.comp_hasDerivWithinAt s hx_s)
    (fun s hs k hk => hmax (t₀ + s) (by linarith) (e.symm k) fun j => by
      simpa using hk (e j))
  intro t ht i
  have h := hanti (a := 0) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (show 0 ≤ t - t₀ by linarith)) (show 0 ≤ t - t₀ by linarith)
  have h1 : x t i ≤ Finset.univ.sup' ⟨⟨0, Fintype.card_pos⟩, Finset.mem_univ _⟩ (fun k => x (t₀ + (t - t₀)) (e.symm k)) := by
    have := Finset.le_sup' (fun k => x (t₀ + (t - t₀)) (e.symm k)) (Finset.mem_univ (e i))
    simpa [add_sub_cancel] using this
  have h2 : Finset.univ.sup' ⟨⟨0, Fintype.card_pos⟩, Finset.mem_univ _⟩ (fun k => x (t₀ + 0) (e.symm k)) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j => x t₀ j) :=
    Finset.sup'_le _ _ fun k _ => by
      change x (t₀ + 0) (e.symm k) ≤ _
      rw [add_zero]
      exact Finset.le_sup' (fun j => x t₀ j) (Finset.mem_univ (e.symm k))
  exact h1.trans (h.trans h2)

lemma min_ge_init_of_right_deriv_V {V : Type*} [Fintype V] [Nonempty V]
    (x d : ℝ → V → ℝ) (t₀ : ℝ)
    (hcont : ContinuousOn x (Set.Ici t₀))
    (hderiv : ∀ t : ℝ, t₀ ≤ t → HasDerivWithinAt x (d t) (Set.Ici t) t)
    (hmin : ∀ t : ℝ, t₀ ≤ t → ∀ i : V, (∀ j : V, x t i ≤ x t j) → 0 ≤ d t i) :
    ∀ t : ℝ, t₀ ≤ t → ∀ i : V, Finset.univ.inf' Finset.univ_nonempty (fun j => x t₀ j) ≤ x t i := by
  intro t ht i
  have h := max_le_init_of_right_deriv_V (fun s j => -x s j) (fun s j => -d s j) t₀
    hcont.neg (fun s hs => (hderiv s hs).neg) (fun s hs j hj => by
      have := hmin s hs j (fun k => by linarith [hj k]); linarith) t ht i
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun j => -x t₀ j) ≤
      -(Finset.univ.inf' Finset.univ_nonempty (fun j => x t₀ j)) :=
    Finset.sup'_le _ _ fun j _ => neg_le_neg (Finset.inf'_le (fun k => x t₀ k) (Finset.mem_univ j))
  linarith

/-- Derivative of V(t) = ∑_i (ω_i / (α_i + 1)) * |y_i(t)|^{α_i + 1}. -/
lemma hasDerivWithinAt_lyapV12 {V : Type*} [Fintype V]
    (ω α : V → ℝ) (y dy : ℝ → V → ℝ) (t : ℝ)
    (hα : ∀ i, 0 < α i)
    (hy : ∀ i, HasDerivWithinAt (fun s => y s i) (dy t i) (Set.Ici t) t) :
    HasDerivWithinAt (fun s => ∑ i : V, ω i / (1 + α i) * |y s i| ^ (1 + α i))
      (∑ i : V, ω i * sigPow (α i) (y t i) * dy t i) (Set.Ici t) t := by
  refine HasDerivWithinAt.fun_sum fun i _ => ?_
  have hd := (hasDerivAt_abs_rpow_div (hα i) (y t i)).comp_hasDerivWithinAt t (hy i)
  have hmul := hd.const_mul (ω i)
  have h1 : ∀ s : ℝ, ω i * (|y s i| ^ (α i + 1) / (α i + 1)) = ω i / (1 + α i) * |y s i| ^ (1 + α i) :=
    fun s => by rw [show α i + 1 = 1 + α i by ring]; ring
  refine (hmul.congr (fun s _ => (h1 s).symm) (h1 t).symm).congr_deriv ?_
  ring

/-- Helper: right-derivative shift of finite_time_lyapunov_right starting at t₀. -/
lemma finite_time_lyapunov_shift (V d : ℝ → ℝ) (t₀ K α : ℝ)
    (hK : 0 < K) (hα0 : 0 < α) (hα1 : α < 1)
    (hV0 : ∀ t : ℝ, t₀ ≤ t → 0 ≤ V t)
    (hcont : ContinuousOn V (Set.Ici t₀))
    (hderiv : ∀ t : ℝ, t₀ ≤ t → HasDerivWithinAt V (d t) (Set.Ici t) t)
    (hineq : ∀ t : ℝ, t₀ ≤ t → d t ≤ -K * (V t) ^ α) :
    ∃ tStar : ℝ, t₀ ≤ tStar ∧ ∀ t : ℝ, tStar ≤ t → V t = 0 := by
  obtain ⟨s, hs0, _, _, hzero⟩ := finite_time_lyapunov_right
    (fun u => V (t₀ + u)) (fun u => d (t₀ + u)) K α hK hα0 hα1
    (fun u hu => hV0 (t₀ + u) (by linarith))
    (hcont.comp (continuous_const.add continuous_id).continuousOn (fun u hu => show t₀ ≤ t₀ + u by have : 0 ≤ u := hu; linarith))
    (fun u hu => by
      have hsh : HasDerivWithinAt (fun r => t₀ + r) 1 (Set.Ici u) u := by
        simpa using (hasDerivWithinAt_id u (Set.Ici u)).const_add t₀
      have hcomp := (hderiv (t₀ + u) (by linarith)).comp u hsh
        (show Set.MapsTo (fun r => t₀ + r) (Set.Ici u) (Set.Ici (t₀ + u)) from
          fun r hr => show t₀ + u ≤ t₀ + r by have : u ≤ r := Set.mem_Ici.mp hr; linarith)
      have h1 : HasDerivWithinAt (fun r => V (t₀ + r)) (d (t₀ + u) * 1) (Set.Ici u) u := hcomp
      simpa [mul_one] using h1)
    (fun u hu => hineq (t₀ + u) (by linarith))
  exact ⟨t₀ + s, by linarith, fun t ht => by simpa [add_sub_cancel] using hzero (t - t₀) (by linarith)⟩

private lemma symm_diag_lap_quad_sum {V : Type*} [Fintype V] [DecidableEq V]
    (ω : V → ℝ) (L : Matrix V V ℝ) (s : V → ℝ) :
    dotProduct s (((1 / 2 : ℝ) • (Matrix.diagonal ω * L + L.transpose * Matrix.diagonal ω)).mulVec s) =
      ∑ i : V, ω i * s i * L.mulVec s i := by
  have hsym : dotProduct s ((Matrix.diagonal ω * L).mulVec s) =
      dotProduct s ((L.transpose * Matrix.diagonal ω).mulVec s) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose,
      Matrix.transpose_mul, Matrix.diagonal_transpose]
  have hm1 : dotProduct s ((Matrix.diagonal ω * L).mulVec s) =
      ∑ i : V, ω i * s i * L.mulVec s i := by
    simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (∑ j : V, ω i * L i j * s j) = ω i * ∑ j : V, L i j * s j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
    ring
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
    smul_eq_mul, ← hsym, hm1]
  ring

/-- Step 1 of Theorem 1: protocol1 on a strongly connected graph reaches consensus in finite time. -/
lemma protocol1_step1_sc {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} {α : V → ℝ}
    (hA : isNonnegMat A) (hSC : isStronglyConnected A)
    (hα : ∀ i, 0 < α i ∧ α i < 1)
    (x : ℝ → V → ℝ) (t₀ : ℝ)
    (hcont : ContinuousOn x (Set.Ici t₀))
    (hderiv : ∀ t : ℝ, t₀ ≤ t → HasDerivWithinAt x
      (fun i => sigPow (α i) (∑ j ∈ Finset.univ.erase i, A i j * (x t j - x t i))) (Set.Ici t) t) :
    ∃ tStar : ℝ, t₀ ≤ tStar ∧ ∃ κ : ℝ, ∀ t : ℝ, tStar ≤ t → ∀ i : V, x t i = κ := by
  have hx_le := max_le_init_of_right_deriv_V x
    (fun t i => sigPow (α i) (∑ j ∈ Finset.univ.erase i, A i j * (x t j - x t i))) t₀ hcont hderiv
    (fun t _ i hi => by
      have hsum : ∑ j ∈ Finset.univ.erase i, A i j * (x t j - x t i) ≤ 0 :=
        Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hA i j) (by linarith [hi j])
      by_contra hp; push Not at hp
      linarith [sigPow_pos_iff.mp hp])
  have hx_ge := min_ge_init_of_right_deriv_V x
    (fun t i => sigPow (α i) (∑ j ∈ Finset.univ.erase i, A i j * (x t j - x t i))) t₀ hcont hderiv
    (fun t _ i hi => sigPow_nonneg_iff.mpr
      (Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (by linarith [hi j])))
  obtain ⟨ω, hω, hωL⟩ := strongly_connected_left_null hA hSC
  obtain ⟨K₁, hK₁, hquad⟩ := mixed_sign_quad_lower_bound hA hSC hω hωL
  set M₀ := Finset.univ.sup' Finset.univ_nonempty (fun j => x t₀ j)
  set m₀ := Finset.univ.inf' Finset.univ_nonempty (fun j => x t₀ j)
  set R := (M₀ - m₀) * (Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ j ∈ Finset.univ.erase i, A i j)) + 1
  have hR_pos : 0 < R := by
    have h1 : 0 ≤ M₀ - m₀ := by
      obtain ⟨i⟩ := (inferInstance : Nonempty V)
      linarith [Finset.inf'_le (fun j => x t₀ j) (Finset.mem_univ i), Finset.le_sup' (fun j => x t₀ j) (Finset.mem_univ i)]
    have h2 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ j ∈ Finset.univ.erase i, A i j) := by
      obtain ⟨i⟩ := (inferInstance : Nonempty V)
      exact (Finset.sum_nonneg fun j _ => hA i j).trans (Finset.le_sup' (fun k => ∑ j ∈ Finset.univ.erase k, A k j) (Finset.mem_univ i))
    linarith [mul_nonneg h1 h2]
  let y : ℝ → V → ℝ := fun t i => ∑ j ∈ Finset.univ.erase i, A i j * (x t j - x t i)
  have hy_bound : ∀ t : ℝ, t₀ ≤ t → ∀ i : V, |y t i| ≤ R := by
    intro t ht i
    have hsum_le : |y t i| ≤ ∑ j ∈ Finset.univ.erase i, A i j * |x t j - x t i| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_of_nonneg (hA i j)]
    have hdx : ∀ j : V, |x t j - x t i| ≤ M₀ - m₀ := fun j =>
      abs_le.mpr ⟨by linarith [hx_ge t ht j, hx_le t ht i], by linarith [hx_le t ht j, hx_ge t ht i]⟩
    calc |y t i| ≤ ∑ j ∈ Finset.univ.erase i, A i j * (M₀ - m₀) :=
            hsum_le.trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hdx j) (hA i j))
      _ = (M₀ - m₀) * ∑ j ∈ Finset.univ.erase i, A i j := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ (M₀ - m₀) * Finset.univ.sup' Finset.univ_nonempty (fun k => ∑ j ∈ Finset.univ.erase k, A k j) :=
            mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k => ∑ j ∈ Finset.univ.erase k, A k j) (Finset.mem_univ i))
              (by obtain ⟨k⟩ := (inferInstance : Nonempty V)
                  linarith [Finset.inf'_le (fun j => x t₀ j) (Finset.mem_univ k), Finset.le_sup' (fun j => x t₀ j) (Finset.mem_univ k)])
      _ ≤ R := by linarith
  let α₀ := Finset.univ.sup' Finset.univ_nonempty α
  let p := 2 * α₀ / (1 + α₀)
  let W := ∑ i : V, (ω i / (1 + α i)) ^ p
  let K₂ := (1 / W) * Finset.univ.inf' Finset.univ_nonempty (fun i => R ^ (2 * α i - (1 + α i) * p))
  have ⟨hp0, hp1, hK₂_pos, _⟩ := sigPow_ratio_lower_bound ω α (y t₀) R hω hα hR_pos (hy_bound t₀ le_rfl)
  let Vfun : ℝ → ℝ := fun t => ∑ i : V, ω i / (1 + α i) * |y t i| ^ (1 + α i)
  let sfun : ℝ → V → ℝ := fun t i => sigPow (α i) (y t i)
  let dfun : ℝ → ℝ := fun t => -dotProduct (sfun t) (((1 / 2 : ℝ) • (Matrix.diagonal ω * graphLaplacian A + (graphLaplacian A).transpose * Matrix.diagonal ω)).mulVec (sfun t))
  have hy_deriv : ∀ t : ℝ, t₀ ≤ t → ∀ i : V,
      HasDerivWithinAt (fun s => y s i) (-(graphLaplacian A).mulVec (sfun t) i) (Set.Ici t) t := by
    intro t ht i
    have hxi : ∀ j : V, HasDerivWithinAt (fun s => x s j) (sfun t j) (Set.Ici t) t := fun j =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) j).hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht)
    have hsum := HasDerivWithinAt.fun_sum fun j (_ : j ∈ Finset.univ.erase i) =>
      ((hxi j).sub (hxi i)).const_mul (A i j)
    convert hsum using 1
    rw [graphLaplacian_mulVec_eq_neg, neg_neg]
  have hV_deriv : ∀ t : ℝ, t₀ ≤ t → HasDerivWithinAt Vfun (dfun t) (Set.Ici t) t := by
    intro t ht
    have hd := hasDerivWithinAt_lyapV12 ω α y (fun t i => -(graphLaplacian A).mulVec (sfun t) i) t
      (fun i => (hα i).1) (hy_deriv t ht)
    refine hd.congr_deriv ?_
    dsimp only [dfun]
    rw [symm_diag_lap_quad_sum ω (graphLaplacian A) (sfun t), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hV_cont : ContinuousOn Vfun (Set.Ici t₀) := by
    refine continuousOn_sum_univ _ fun i _ => continuousOn_const.mul ?_
    have hyi : ContinuousOn (fun s => y s i) (Set.Ici t₀) :=
      continuousOn_sum_univ (Finset.univ.erase i) fun j _ =>
        continuousOn_const.mul (((continuous_apply j).comp_continuousOn hcont).sub ((continuous_apply i).comp_continuousOn hcont))
    exact hyi.abs.rpow_const fun _ _ => Or.inr (by linarith [(hα i).1])
  have hV_nn : ∀ t : ℝ, t₀ ≤ t → 0 ≤ Vfun t := fun t _ =>
    Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (div_pos (hω i) (by linarith [(hα i).1])))
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hineq : ∀ t : ℝ, t₀ ≤ t → dfun t ≤ -(K₁ * K₂) * (Vfun t) ^ p := by
    intro t ht
    have hwy : ∑ i : V, ω i * y t i = 0 := by
      have : ∀ i : V, y t i = -(graphLaplacian A).mulVec (x t) i := fun i => by
        rw [graphLaplacian_mulVec_eq_neg, neg_neg]
      calc ∑ i : V, ω i * y t i = -∑ i : V, ω i * (graphLaplacian A).mulVec (x t) i := by
              rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [this i]; ring
        _ = -∑ j : V, (∑ i : V, ω i * graphLaplacian A i j) * x t j := by
              congr 1
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by simp [hωL]
    have hsgn : ∀ i : V, (0 < sfun t i ↔ 0 < y t i) ∧ (sfun t i < 0 ↔ y t i < 0) := fun i =>
      ⟨sigPow_pos_iff, sigPow_neg_iff⟩
    have hq := hquad (y t) hwy (sfun t) hsgn
    have hr := (sigPow_ratio_lower_bound ω α (y t) R hω hα hR_pos (hy_bound t ht)).2.2.2
    have hK : K₁ * (K₂ * (Vfun t) ^ p) ≤ K₁ * ∑ i : V, (sfun t i) ^ 2 :=
      mul_le_mul_of_nonneg_left hr (le_of_lt hK₁)
    dsimp only [dfun]; linarith
  obtain ⟨tStar, htStar, hVzero⟩ :=
    finite_time_lyapunov_shift Vfun dfun t₀ (K₁ * K₂) p (mul_pos hK₁ hK₂_pos) hp0 hp1 hV_nn hV_cont hV_deriv hineq
  have hy_zero : ∀ t : ℝ, tStar ≤ t → ∀ i : V, y t i = 0 := by
    intro t ht i
    have hsum0 : Vfun t = 0 := hVzero t ht
    have hti := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (le_of_lt (div_pos (hω k) (by linarith [(hα k).1]))) (Real.rpow_nonneg (abs_nonneg _) _)).mp
      hsum0 i (Finset.mem_univ i)
    have hrpow0 : |y t i| ^ (1 + α i) = 0 :=
      (mul_eq_zero.mp hti).resolve_left (ne_of_gt (div_pos (hω i) (by linarith [(hα i).1])))
    have habs0 : |y t i| = 0 := by
      by_contra hne
      have hp : 0 < |y t i| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      linarith [Real.rpow_pos_of_pos hp (1 + α i)]
    exact abs_eq_zero.mp habs0
  obtain ⟨i₀⟩ := (inferInstance : Nonempty V)
  have htree : hasSpanningTree A := ⟨i₀, fun v => by
    by_cases hv : v = i₀; subst hv; exact Relation.ReflTransGen.refl; exact hSC i₀ v (Ne.symm hv)⟩
  have hconst_t : ∀ t : ℝ, tStar ≤ t → ∀ i : V, x t i = x t i₀ := fun t ht =>
    have hLx : (graphLaplacian A).mulVec (x t) = 0 := by
      ext i; change (graphLaplacian A).mulVec (x t) i = 0; rw [graphLaplacian_mulVec_eq_neg, neg_eq_zero]; exact hy_zero t ht i
    fun i => graphLaplacian_ker_const_of_spanningTree hA htree hLx i i₀
  have hconst_time : ∀ t : ℝ, tStar ≤ t → x t i₀ = x tStar i₀ :=
    constant_of_hasDerivWithinAt_zero
      (fun t ht => ((continuous_apply i₀).continuousAt.comp_continuousWithinAt (hcont t (le_trans htStar ht))).mono
        (Set.Ici_subset_Ici.mpr htStar))
      (fun t ht => by
        have hd : HasDerivWithinAt (fun s => x s i₀) (sigPow (α i₀) (y t i₀)) (Set.Ici t) t :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) i₀).hasFDerivAt.comp_hasDerivWithinAt t
            (hderiv t (le_trans htStar ht))
        rwa [hy_zero t ht i₀, sigPow_zero] at hd)
  exact ⟨tStar, htStar, x tStar i₀, fun t ht i => by rw [hconst_t t ht i, hconst_time t ht]⟩

/-- Step 2 of Theorem 1: protocol1 on a strongly connected follower set pinned to constant κ reaches κ in finite time. -/
lemma protocol1_step2_pinned {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} {b α : V → ℝ} {κ : ℝ}
    (hA : isNonnegMat A) (hSC : isStronglyConnected A)
    (hb : ∀ i, 0 ≤ b i) (hb_ne : b ≠ 0)
    (hα : ∀ i, 0 < α i ∧ α i < 1)
    (x : ℝ → V → ℝ) (t₀ : ℝ)
    (hcont : ContinuousOn x (Set.Ici t₀))
    (hderiv : ∀ t : ℝ, t₀ ≤ t → HasDerivWithinAt x
      (fun i => sigPow (α i) (∑ j ∈ Finset.univ.erase i, A i j * (x t j - x t i) + b i * (κ - x t i))) (Set.Ici t) t) :
    ∃ tStar : ℝ, t₀ ≤ tStar ∧ ∀ t : ℝ, tStar ≤ t → ∀ i : V, x t i = κ := by
  set M₀ := max κ (Finset.univ.sup' Finset.univ_nonempty (fun j => x t₀ j))
  set m₀ := min κ (Finset.univ.inf' Finset.univ_nonempty (fun j => x t₀ j))
  have hx_le : ∀ t : ℝ, t₀ ≤ t → ∀ i : V, x t i ≤ M₀ := by
    let xe : ℝ → Option V → ℝ := fun t o => o.elim κ (x t)
    let de : ℝ → Option V → ℝ := fun t o => o.elim 0 fun i =>
      sigPow (α i) (∑ j ∈ Finset.univ.erase i, A i j * (x t j - x t i) + b i * (κ - x t i))
    have h := max_le_init_of_right_deriv_V xe de t₀
      (continuousOn_pi.mpr fun o => by cases o with | none => exact continuousOn_const | some i => exact fun s hs => (continuous_apply i).continuousAt.comp_continuousWithinAt (hcont s hs))
      (fun t ht => hasDerivWithinAt_pi.mpr fun o => by
        cases o with
        | none => exact hasDerivWithinAt_const t _ κ
        | some i => exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht))
      (fun t _ o ho => by
        cases o with
        | none => simp [de]
        | some i =>
          have hκ_le : κ ≤ x t i := ho none
          have hxj_le : ∀ j : V, x t j ≤ x t i := fun j => ho (some j)
          have hsum : ∑ j ∈ Finset.univ.erase i, A i j * (x t j - x t i) + b i * (κ - x t i) ≤ 0 :=
            add_nonpos (Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hA i j) (by linarith [hxj_le j]))
              (mul_nonpos_of_nonneg_of_nonpos (hb i) (by linarith))
          by_contra hp; push Not at hp
          linarith [sigPow_pos_iff.mp hp])
    intro t ht i
    have hi := h t ht (some i)
    refine hi.trans (Finset.sup'_le _ _ fun o _ => ?_)
    cases o with
    | none => exact le_max_left _ _
    | some j => exact (Finset.le_sup' (fun k => x t₀ k) (Finset.mem_univ j)).trans (le_max_right _ _)
  have hx_ge : ∀ t : ℝ, t₀ ≤ t → ∀ i : V, m₀ ≤ x t i := by
    let xe : ℝ → Option V → ℝ := fun t o => o.elim κ (x t)
    let de : ℝ → Option V → ℝ := fun t o => o.elim 0 fun i =>
      sigPow (α i) (∑ j ∈ Finset.univ.erase i, A i j * (x t j - x t i) + b i * (κ - x t i))
    have h := min_ge_init_of_right_deriv_V xe de t₀
      (continuousOn_pi.mpr fun o => by cases o with | none => exact continuousOn_const | some i => exact fun s hs => (continuous_apply i).continuousAt.comp_continuousWithinAt (hcont s hs))
      (fun t ht => hasDerivWithinAt_pi.mpr fun o => by
        cases o with
        | none => exact hasDerivWithinAt_const t _ κ
        | some i => exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht))
      (fun t _ o ho => by
        cases o with
        | none => simp [de]
        | some i =>
          have hκ_ge : x t i ≤ κ := ho none
          have hxj_ge : ∀ j : V, x t i ≤ x t j := fun j => ho (some j)
          exact sigPow_nonneg_iff.mpr (add_nonneg
            (Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (by linarith [hxj_ge j]))
            (mul_nonneg (hb i) (by linarith))))
    intro t ht i
    have hi := h t ht (some i)
    refine (Finset.le_inf' _ _ fun o _ => ?_).trans hi
    cases o with
    | none => exact min_le_left _ _
    | some j => exact (min_le_right _ _).trans (Finset.inf'_le (fun k => x t₀ k) (Finset.mem_univ j))
  obtain ⟨ω, hω, hωL⟩ := strongly_connected_left_null hA hSC
  set W := Matrix.diagonal ω * A + A.transpose * Matrix.diagonal ω
  have hW_nn : isNonnegMat W := fun i j => by
    simp only [W, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]
    exact add_nonneg (mul_nonneg (le_of_lt (hω i)) (hA i j)) (mul_nonneg (hA j i) (le_of_lt (hω j)))
  have hW_symm : W.IsSymm := by
    ext i j; simp [W, Matrix.transpose_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
  have hW_sc : isStronglyConnected W := by
    intro u v huv
    have h_ind_p := hSC u v huv
    clear huv
    induction h_ind_p with
    | refl => exact Relation.ReflTransGen.refl
    | @tail c d _ hcd ih =>
      refine Relation.ReflTransGen.tail ih ?_
      simp only [hasEdge, W, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]
      exact add_pos_of_pos_of_nonneg (mul_pos (hω d) hcd) (mul_nonneg (hA c d) (le_of_lt (hω c)))
  have hcol : ∀ i : V, ∑ j ∈ Finset.univ.erase i, ω i * A i j = ∑ j ∈ Finset.univ.erase i, A j i * ω j := by
    intro i
    have h := hωL i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
    have hd : graphLaplacian A i i = ∑ k ∈ Finset.univ.erase i, A i k := by simp [graphLaplacian]
    rw [hd, Finset.mul_sum] at h
    have hrest : ∑ j ∈ Finset.univ.erase i, ω j * graphLaplacian A j i = -∑ j ∈ Finset.univ.erase i, A j i * ω j := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj => by simp [graphLaplacian, Finset.ne_of_mem_erase hj]; ring
    linarith
  set Bbar := (1 / 2 : ℝ) • graphLaplacian W + Matrix.diagonal (fun i => ω i * b i)
  have hBbar_pd : Bbar.PosDef := by
    have h2 : (graphLaplacian ((1 / 2 : ℝ) • W) + Matrix.diagonal (fun i => ω i * b i)).PosDef :=
      posDef_laplacian_add_diag
        (fun i j => mul_nonneg (by norm_num) (hW_nn i j))
        ⟨by ext i j; simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]; congr 1; exact congrArg (fun M => M i j) hW_symm,
         fun u v huv => by
           have h_ind_p := hW_sc u v huv
           clear huv
           induction h_ind_p with
           | refl => exact Relation.ReflTransGen.refl
           | @tail c d _ hcd ih =>
             have hcd' : (0 : ℝ) < W d c := hcd
             exact Relation.ReflTransGen.tail ih (show (0 : ℝ) < ((1 / 2 : ℝ) • W) d c by simp only [Matrix.smul_apply, smul_eq_mul]; linarith)⟩
        (fun i => mul_nonneg (le_of_lt (hω i)) (hb i))
        (fun h0 => hb_ne (funext fun i => (mul_eq_zero.mp (congrFun h0 i)).resolve_left (ne_of_gt (hω i))))
    have heq : (1 / 2 : ℝ) • graphLaplacian W = graphLaplacian ((1 / 2 : ℝ) • W) := by
      ext i j
      simp only [graphLaplacian, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      split_ifs with h
      · exact Finset.mul_sum (Finset.univ.erase i) (fun k => W i k) (1 / 2)
      · ring
    show ((1 / 2 : ℝ) • graphLaplacian W + Matrix.diagonal (fun i => ω i * b i)).PosDef
    rw [heq]; exact h2
  -- Find uniform lower bound λ_1 > 0 for s^T Bbar s / s^T s on the unit sphere
  have hsphere : ∃ lam : ℝ, 0 < lam ∧ ∀ s : V → ℝ, lam * ∑ i : V, (s i) ^ 2 ≤ dotProduct s (Bbar.mulVec s) := by
    let Sph : Set (V → ℝ) := {s | ∑ i : V, (s i) ^ 2 = 1}
    have hSne : Sph.Nonempty := by
      obtain ⟨i₀⟩ := (inferInstance : Nonempty V)
      exact ⟨Pi.single i₀ 1, by simp [Sph, Pi.single_apply]⟩
    have hScl : IsClosed Sph := isClosed_eq (continuous_sum_univ _ fun i _ => (continuous_apply i).pow 2) continuous_const
    have hSbdd : Sph ⊆ Metric.closedBall 0 1 := fun s hs => by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
      rw [Real.norm_eq_abs]
      have hsq : (s i) ^ 2 ≤ 1 := (Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq hs
      nlinarith [sq_abs (s i), abs_nonneg (s i)]
    have hSc : IsCompact Sph := (isCompact_closedBall 0 1).of_isClosed_subset hScl hSbdd
    have hqc : Continuous (fun s : V → ℝ => dotProduct s (Bbar.mulVec s)) :=
      continuous_sum_univ _ fun i _ => (continuous_apply i).mul
        (continuous_sum_univ _ fun j _ => continuous_const.mul (continuous_apply j))
    obtain ⟨s₀, hs₀, hmin⟩ := hSc.exists_isMinOn hSne hqc.continuousOn
    have hs₀_ne : s₀ ≠ 0 := fun h => by simp [Sph, h] at hs₀
    have hlam_pos : 0 < dotProduct s₀ (Bbar.mulVec s₀) := by
      have := (Matrix.posDef_iff_dotProduct_mulVec.mp hBbar_pd).2 hs₀_ne
      simpa [star_trivial] using this
    refine ⟨dotProduct s₀ (Bbar.mulVec s₀), hlam_pos, fun s => ?_⟩
    by_cases hs0 : ∑ i : V, (s i) ^ 2 = 0
    · rw [hs0, mul_zero]
      by_cases hsz : s = 0
      · subst hsz; simp
      · exact le_of_lt (by simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hBbar_pd).2 hsz)
    · have hp : 0 < ∑ i : V, (s i) ^ 2 := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hs0)
      set r := Real.sqrt (∑ i : V, (s i) ^ 2)
      have hr : 0 < r := Real.sqrt_pos.mpr hp
      let sn : V → ℝ := fun i => s i / r
      have hsn : sn ∈ Sph := by
        change ∑ i : V, (s i / r) ^ 2 = 1
        calc ∑ i : V, (s i / r) ^ 2 = (∑ i : V, (s i) ^ 2) / r ^ 2 := by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => div_pow _ _ _
          _ = 1 := by rw [Real.sq_sqrt (le_of_lt hp), div_self (ne_of_gt hp)]
      have hsc : dotProduct s (Bbar.mulVec s) = r ^ 2 * dotProduct sn (Bbar.mulVec sn) := by
        have heq : s = r • sn := by ext i; simp [sn, mul_div_cancel₀ _ (ne_of_gt hr)]
        conv_lhs => rw [heq]
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
      rw [hsc, Real.sq_sqrt (le_of_lt hp)]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left (hmin hsn) (le_of_lt hp)
  obtain ⟨lam, hlam_pos, hquad⟩ := hsphere
  set R := (M₀ - m₀) * (Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ j ∈ Finset.univ.erase i, A i j + b i)) + 1
  have hMm : 0 ≤ M₀ - m₀ := by
    have h1 : m₀ ≤ κ := min_le_left _ _
    have h2 : κ ≤ M₀ := le_max_left _ _
    linarith
  have hR_pos : 0 < R := by
    have h2 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ j ∈ Finset.univ.erase i, A i j + b i) := by
      obtain ⟨i⟩ := (inferInstance : Nonempty V)
      exact (add_nonneg (Finset.sum_nonneg fun j _ => hA i j) (hb i)).trans (Finset.le_sup' (fun k => ∑ j ∈ Finset.univ.erase k, A k j + b k) (Finset.mem_univ i))
    linarith [mul_nonneg hMm h2]
  let y : ℝ → V → ℝ := fun t i => ∑ j ∈ Finset.univ.erase i, A i j * (x t j - x t i) + b i * (κ - x t i)
  have hy_bound : ∀ t : ℝ, t₀ ≤ t → ∀ i : V, |y t i| ≤ R := by
    intro t ht i
    have hdx : ∀ j : V, |x t j - x t i| ≤ M₀ - m₀ := fun j =>
      abs_le.mpr ⟨by linarith [hx_ge t ht j, hx_le t ht i], by linarith [hx_le t ht j, hx_ge t ht i]⟩
    have hdk : |κ - x t i| ≤ M₀ - m₀ :=
      abs_le.mpr ⟨by linarith [min_le_left κ (Finset.univ.inf' Finset.univ_nonempty (fun j => x t₀ j)), hx_le t ht i],
                  by linarith [le_max_left κ (Finset.univ.sup' Finset.univ_nonempty (fun j => x t₀ j)), hx_ge t ht i]⟩
    calc |y t i| ≤ |∑ j ∈ Finset.univ.erase i, A i j * (x t j - x t i)| + |b i * (κ - x t i)| := abs_add_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, A i j * (M₀ - m₀) + b i * (M₀ - m₀) := by
            refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)) ?_
            · rw [abs_mul, abs_of_nonneg (hA i j)]; exact mul_le_mul_of_nonneg_left (hdx j) (hA i j)
            · rw [abs_mul, abs_of_nonneg (hb i)]; exact mul_le_mul_of_nonneg_left hdk (hb i)
      _ = (M₀ - m₀) * (∑ j ∈ Finset.univ.erase i, A i j + b i) := by rw [← Finset.sum_mul]; ring
      _ ≤ (M₀ - m₀) * Finset.univ.sup' Finset.univ_nonempty (fun k => ∑ j ∈ Finset.univ.erase k, A k j + b k) :=
            mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k => ∑ j ∈ Finset.univ.erase k, A k j + b k) (Finset.mem_univ i)) hMm
      _ ≤ R := by linarith
  let α₀ := Finset.univ.sup' Finset.univ_nonempty α
  let p := 2 * α₀ / (1 + α₀)
  let Wt := ∑ i : V, (ω i / (1 + α i)) ^ p
  let K₃ := (1 / Wt) * Finset.univ.inf' Finset.univ_nonempty (fun i => R ^ (2 * α i - (1 + α i) * p))
  have ⟨hp0, hp1, hK₃_pos, _⟩ := sigPow_ratio_lower_bound ω α (y t₀) R hω hα hR_pos (hy_bound t₀ le_rfl)
  let Vfun : ℝ → ℝ := fun t => ∑ i : V, ω i / (1 + α i) * |y t i| ^ (1 + α i)
  let sfun : ℝ → V → ℝ := fun t i => sigPow (α i) (y t i)
  let dfun : ℝ → ℝ := fun t => -dotProduct (sfun t) (Bbar.mulVec (sfun t))
  have hy_deriv : ∀ t : ℝ, t₀ ≤ t → ∀ i : V,
      HasDerivWithinAt (fun s => y s i) (-(graphLaplacian A).mulVec (sfun t) i - b i * sfun t i) (Set.Ici t) t := by
    intro t ht i
    have hxi : ∀ j : V, HasDerivWithinAt (fun s => x s j) (sfun t j) (Set.Ici t) t := fun j =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) j).hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht)
    have h1 := HasDerivWithinAt.fun_sum fun j (_ : j ∈ Finset.univ.erase i) =>
      ((hxi j).sub (hxi i)).const_mul (A i j)
    have h2 := ((hasDerivWithinAt_const t (Set.Ici t) κ).sub (hxi i)).const_mul (b i)
    convert h1.add h2 using 1
    rw [graphLaplacian_mulVec_eq_neg]; ring
  have hBbar_eq : (1 / 2 : ℝ) • graphLaplacian W =
      (1 / 2 : ℝ) • (Matrix.diagonal ω * graphLaplacian A + (graphLaplacian A).transpose * Matrix.diagonal ω) := by
    congr 1; ext i j
    simp only [W, graphLaplacian, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      have hc := hcol i
      have hswap : ∑ k ∈ Finset.univ.erase i, A k i * ω k = ∑ k ∈ Finset.univ.erase i, ω k * A k i :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      have hdiag : ∑ k ∈ Finset.univ.erase i, A i k * ω i = ∑ k ∈ Finset.univ.erase i, ω i * A i k :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      linarith [hc, hswap, hdiag]
    · simp [hij, Ne.symm hij]; ring
  have hV_deriv : ∀ t : ℝ, t₀ ≤ t → HasDerivWithinAt Vfun (dfun t) (Set.Ici t) t := by
    intro t ht
    have hd := hasDerivWithinAt_lyapV12 ω α y (fun t i => -(graphLaplacian A).mulVec (sfun t) i - b i * sfun t i) t
      (fun i => (hα i).1) (hy_deriv t ht)
    refine hd.congr_deriv ?_
    dsimp only [dfun, Bbar]
    rw [hBbar_eq, Matrix.add_mulVec, dotProduct_add, symm_diag_lap_quad_sum ω (graphLaplacian A) (sfun t)]
    have hdiag : dotProduct (sfun t) ((Matrix.diagonal (fun i => ω i * b i)).mulVec (sfun t)) =
        ∑ i : V, ω i * sfun t i * (b i * sfun t i) := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hV_cont : ContinuousOn Vfun (Set.Ici t₀) := by
    refine continuousOn_sum_univ _ fun i _ => continuousOn_const.mul ?_
    have hyi : ContinuousOn (fun s => y s i) (Set.Ici t₀) :=
      (continuousOn_sum_univ (Finset.univ.erase i) fun j _ =>
        continuousOn_const.mul (((continuous_apply j).comp_continuousOn hcont).sub ((continuous_apply i).comp_continuousOn hcont))).add
        (continuousOn_const.mul (continuousOn_const.sub ((continuous_apply i).comp_continuousOn hcont)))
    exact hyi.abs.rpow_const fun _ _ => Or.inr (by linarith [(hα i).1])
  have hV_nn : ∀ t : ℝ, t₀ ≤ t → 0 ≤ Vfun t := fun t _ =>
    Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (div_pos (hω i) (by linarith [(hα i).1])))
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hineq : ∀ t : ℝ, t₀ ≤ t → dfun t ≤ -(lam * K₃) * (Vfun t) ^ p := by
    intro t ht
    have hq := hquad (sfun t)
    have hr := (sigPow_ratio_lower_bound ω α (y t) R hω hα hR_pos (hy_bound t ht)).2.2.2
    have hK := mul_le_mul_of_nonneg_left hr (le_of_lt hlam_pos)
    dsimp only [dfun]; linarith
  obtain ⟨tStar, htStar, hVzero⟩ :=
    finite_time_lyapunov_shift Vfun dfun t₀ (lam * K₃) p (mul_pos hlam_pos hK₃_pos) hp0 hp1 hV_nn hV_cont hV_deriv hineq
  refine ⟨tStar, htStar, fun t ht i => ?_⟩
  have hsum0 : Vfun t = 0 := hVzero t ht
  have hy0 : ∀ k : V, y t k = 0 := fun k => by
    have htk := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (le_of_lt (div_pos (hω j) (by linarith [(hα j).1]))) (Real.rpow_nonneg (abs_nonneg _) _)).mp
      hsum0 k (Finset.mem_univ k)
    have hrpow0 := (mul_eq_zero.mp htk).resolve_left (ne_of_gt (div_pos (hω k) (by linarith [(hα k).1])))
    have habs0 : |y t k| = 0 := by
      by_contra hne
      linarith [Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) (1 + α k)]
    exact abs_eq_zero.mp habs0
  let δ : V → ℝ := fun k => x t k - κ
  have hMδ : (graphLaplacian A + Matrix.diagonal b).mulVec δ = 0 := by
    ext k
    simp only [Matrix.add_mulVec, Pi.add_apply, graphLaplacian_mulVec_eq_neg, Matrix.mulVec_diagonal, Pi.zero_apply]
    have hsub : ∀ j : V, x t j - x t k = δ j - δ k := fun j => by simp [δ]
    have hdy : y t k = 0 := hy0 k
    simp only [y, hsub] at hdy
    have : ∑ j ∈ Finset.univ.erase k, A k j * (δ j - δ k) = -b k * (κ - x t k) := by linarith
    simp only [δ]; linarith
  have hδ0 : δ = 0 := by
    by_contra hne
    have hsym_pd : (Matrix.diagonal ω * (graphLaplacian A + Matrix.diagonal b) +
        (graphLaplacian A + Matrix.diagonal b).transpose * Matrix.diagonal ω).PosDef := by
      have : Matrix.diagonal ω * (graphLaplacian A + Matrix.diagonal b) +
          (graphLaplacian A + Matrix.diagonal b).transpose * Matrix.diagonal ω = (2 : ℝ) • Bbar := by
        ext a c
        simp only [Bbar, hBbar_eq, Matrix.add_apply, Matrix.mul_add, Matrix.add_mul,
          Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_add, Matrix.diagonal_transpose,
          Matrix.smul_apply, smul_eq_mul]
        by_cases hac : a = c
        · subst hac; simp [Matrix.diagonal_apply]; ring
        · simp [Matrix.diagonal_apply, hac]
      rw [this]
      rw [Matrix.posDef_iff_dotProduct_mulVec] at hBbar_pd ⊢
      refine ⟨by ext a c; simpa [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul] using congrArg (fun M => M a c) hBbar_pd.1,
        fun {v} hv => by
          have hvpos : 0 < dotProduct (star v) (Bbar.mulVec v) := hBbar_pd.2 hv
          have h2 : (0 : ℝ) < 2 * dotProduct (star v) (Bbar.mulVec v) := mul_pos two_pos hvpos
          simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using h2⟩
    have h0 : dotProduct δ ((Matrix.diagonal ω * (graphLaplacian A + Matrix.diagonal b) +
        (graphLaplacian A + Matrix.diagonal b).transpose * Matrix.diagonal ω).mulVec δ) = 0 := by
      have h1 : (graphLaplacian A + Matrix.diagonal b).mulVec δ = 0 := hMδ
      set M := graphLaplacian A + Matrix.diagonal b
      rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero, dotProduct_zero, zero_add]
      have htr : dotProduct δ ((M.transpose * Matrix.diagonal ω).mulVec δ) =
          dotProduct (M.mulVec δ) (fun k => ω k * δ k) := by
        rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose,
          Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
          ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.diagonal_transpose, dotProduct_comm]
        exact congrArg (dotProduct (M.mulVec δ)) (funext fun k => Matrix.mulVec_diagonal ω δ k)
      rw [htr, h1, zero_dotProduct]
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hsym_pd).2 hne
    simp only [star_trivial] at hpos; linarith
  linarith [show x t i - κ = 0 from congrFun hδ0 i]

/-- General SCC topological induction helper: given Step 1 (root SCC converges to κ)
    and Step 2 (any downstream SCC with incoming edges from converged set C reaches κ),
    every agent reaches κ in finite time. -/
lemma scc_topological_consensus {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : isNonnegMat A) (hT : hasSpanningTree A)
    (x : ℝ → Fin n → ℝ)
    (hstep1 : ∀ (C₀ : Finset (Fin n)), C₀.Nonempty →
      (∀ i ∈ C₀, ∀ j : Fin n, 0 < A i j → j ∈ C₀) →
      (∀ (u v : C₀), u ≠ v → hasPath (fun (a b : C₀) => A a.1 b.1) u v) →
      ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∃ κ : ℝ, ∀ t : ℝ, t₀ ≤ t → ∀ i ∈ C₀, x t i = κ)
    (hstep2 : ∀ (C S : Finset (Fin n)) (tC κ : ℝ),
      0 ≤ tC → S.Nonempty → Disjoint C S →
      (∀ i ∈ S, ∀ j : Fin n, 0 < A i j → j ∈ C ∨ j ∈ S) →
      (∃ i ∈ S, ∃ j ∈ C, 0 < A i j) →
      (∀ (u v : S), u ≠ v → hasPath (fun (a b : S) => A a.1 b.1) u v) →
      (∀ t : ℝ, tC ≤ t → ∀ j ∈ C, x t j = κ) →
      ∃ t₁ : ℝ, tC ≤ t₁ ∧ ∀ t : ℝ, t₁ ≤ t → ∀ i ∈ S, x t i = κ) :
    ∃ tStar : ℝ, 0 ≤ tStar ∧ ∃ κ : ℝ, ∀ t : ℝ, tStar ≤ t → ∀ j : Fin n, x t j = κ := by
  obtain ⟨r, hr⟩ := hT
  have hpath_sub : ∀ (S : Finset (Fin n)),
      (∀ u ∈ S, ∀ v ∈ S, hasPath A u v → ∀ w : Fin n, hasPath A u w → hasPath A w v → w ∈ S) →
      ∀ (u v : S), hasPath A u.1 v.1 → hasPath (fun (a b : S) => A a.1 b.1) u v := by
    intro S hconv u v huv
    have haux : ∀ w : Fin n, hasPath A u.1 w → hasPath A w v.1 →
        ∃ hw : w ∈ S, hasPath (fun (a b : S) => A a.1 b.1) u ⟨w, hw⟩ := by
      intro w huw
      induction huw with
      | refl => intro _; exact ⟨u.2, Relation.ReflTransGen.refl⟩
      | @tail b c hub hbc ih =>
        intro hcv
        have hbv : hasPath A b v.1 := Relation.ReflTransGen.head hbc hcv
        obtain ⟨hb, hp⟩ := ih hbv
        have hc : c ∈ S := hconv u.1 u.2 v.1 v.2 huv c (hub.tail hbc) hcv
        exact ⟨hc, hp.tail hbc⟩
    exact (haux v.1 huv Relation.ReflTransGen.refl).2
  classical
  let C₀ : Finset (Fin n) := Finset.univ.filter (fun v => isSpanningRoot A v)
  have hC₀_ne : C₀.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
  have hC₀_cl : ∀ i ∈ C₀, ∀ j : Fin n, 0 < A i j → j ∈ C₀ := fun i hi j hij =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun w =>
      Relation.ReflTransGen.head hij ((Finset.mem_filter.mp hi).2 w)⟩
  have hC₀_conv : ∀ u ∈ C₀, ∀ v ∈ C₀, hasPath A u v → ∀ w, hasPath A u w → hasPath A w v → w ∈ C₀ :=
    fun _ _ v hv _ w _ hwv => Finset.mem_filter.mpr ⟨Finset.mem_univ w, fun z => hwv.trans ((Finset.mem_filter.mp hv).2 z)⟩
  have hC₀_sc : ∀ (u v : C₀), u ≠ v → hasPath (fun (a b : C₀) => A a.1 b.1) u v :=
    fun u v _ => hpath_sub C₀ hC₀_conv u v ((Finset.mem_filter.mp u.2).2 v.1)
  obtain ⟨t₀, ht₀, κ, hκ₀⟩ := hstep1 C₀ hC₀_ne hC₀_cl hC₀_sc
  have hind : ∀ k : ℕ, ∀ (C : Finset (Fin n)) (tC : ℝ),
      n - C.card ≤ k → 0 ≤ tC → C₀ ⊆ C →
      (∀ i ∈ C, ∀ j : Fin n, 0 < A i j → j ∈ C) →
      (∀ t : ℝ, tC ≤ t → ∀ i ∈ C, x t i = κ) →
      ∃ tStar : ℝ, 0 ≤ tStar ∧ ∀ t : ℝ, tStar ≤ t → ∀ j : Fin n, x t j = κ := by
    intro k
    induction k with
    | zero =>
      intro C tC hle htC _ _ hval
      have hfull : C = Finset.univ := Finset.eq_univ_of_card C (by
        have := Finset.card_le_univ C; rw [Fintype.card_fin] at this ⊢; omega)
      exact ⟨tC, htC, fun t ht j => hval t ht j (hfull ▸ Finset.mem_univ j)⟩
    | succ k ih =>
      intro C tC hle htC hsub hcl hval
      by_cases hfull : C = Finset.univ
      · exact ⟨tC, htC, fun t ht j => hval t ht j (hfull ▸ Finset.mem_univ j)⟩
      · have hR_ne : Cᶜ.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h; apply hfull
          rw [Finset.eq_univ_iff_forall]; intro v
          by_contra hv; exact Finset.notMem_empty v (h ▸ Finset.mem_compl.mpr hv)
        classical
        let predCnt : Fin n → ℕ := fun u => (Cᶜ.filter fun w => hasPath A w u).card
        obtain ⟨u, huR, humin⟩ := Finset.exists_min_image Cᶜ predCnt hR_ne
        let S : Finset (Fin n) := Finset.univ.filter fun w => sameSCC A u w
        have hS_ne : S.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩⟩
        have hno_back : ∀ a b : Fin n, hasPath A a b → b ∈ C → a ∈ C := by
          intro a b hab
          induction hab with
          | refl => exact id
          | @tail c d _ hcd ih =>
            intro hd
            exact ih (hcl d hd c hcd)
        have hdisj : Disjoint C S := Finset.disjoint_left.mpr fun w hwC hwS => by
          have huw : hasPath A u w := (Finset.mem_filter.mp hwS).2.1
          exact (Finset.mem_compl.mp huR) (hno_back u w huw hwC)
        have hS_in : ∀ i ∈ S, ∀ j : Fin n, 0 < A i j → j ∈ C ∨ j ∈ S := by
          intro i hi j hij
          by_cases hjC : j ∈ C
          · exact Or.inl hjC
          · right
            have hjR : j ∈ Cᶜ := Finset.mem_compl.mpr hjC
            have hju : hasPath A j u := Relation.ReflTransGen.head hij (Finset.mem_filter.mp hi).2.2
            have hsub_p : (Cᶜ.filter fun w => hasPath A w j) ⊆ (Cᶜ.filter fun w => hasPath A w u) :=
              fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.trans hju⟩
            have heq_p : (Cᶜ.filter fun w => hasPath A w j) = (Cᶜ.filter fun w => hasPath A w u) :=
              Finset.eq_of_subset_of_card_le hsub_p (humin j hjR)
            have hu_mem : u ∈ Cᶜ.filter fun w => hasPath A w u :=
              Finset.mem_filter.mpr ⟨huR, Relation.ReflTransGen.refl⟩
            rw [← heq_p] at hu_mem
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hu_mem).2, hju⟩
        have hS_edge : ∃ i ∈ S, ∃ j ∈ C, 0 < A i j := by
          have hwalk : ∀ a b : Fin n, hasPath A a b → a ∈ C → b ∉ C → ∃ i b', b' ∈ C ∧ i ∉ C ∧ hasPath A i b ∧ 0 < A i b' := by
            intro a b hab
            induction hab with
            | refl => intro ha hb; exact (hb ha).elim
            | @tail c d hac hcd ih =>
              intro ha hd
              by_cases hc : c ∈ C
              · exact ⟨d, c, hc, hd, Relation.ReflTransGen.refl, hcd⟩
              · obtain ⟨i, b', hb', hi, hid, hpos⟩ := ih ha hc
                exact ⟨i, b', hb', hi, hid.tail hcd, hpos⟩
          obtain ⟨i, j, hjC, hiC, hiu, hij⟩ := hwalk r u (hr u) (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)) (Finset.mem_compl.mp huR)
          have hiR : i ∈ Cᶜ := Finset.mem_compl.mpr hiC
          have hsub_p : (Cᶜ.filter fun w => hasPath A w i) ⊆ (Cᶜ.filter fun w => hasPath A w u) :=
            fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.trans hiu⟩
          have heq_p := Finset.eq_of_subset_of_card_le hsub_p (humin i hiR)
          have hu_mem : u ∈ Cᶜ.filter fun w => hasPath A w u := Finset.mem_filter.mpr ⟨huR, Relation.ReflTransGen.refl⟩
          rw [← heq_p] at hu_mem
          have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hu_mem).2, hiu⟩
          exact ⟨i, hiS, j, hjC, hij⟩
        have hS_conv : ∀ a ∈ S, ∀ b ∈ S, hasPath A a b → ∀ w, hasPath A a w → hasPath A w b → w ∈ S :=
          fun a ha b hb _ w haw hwb => Finset.mem_filter.mpr ⟨Finset.mem_univ w,
            (Finset.mem_filter.mp ha).2.1.trans haw, hwb.trans (Finset.mem_filter.mp hb).2.2⟩
        have hS_sc : ∀ (a b : S), a ≠ b → hasPath (fun (p q : S) => A p.1 q.1) a b :=
          fun a b _ => hpath_sub S hS_conv a b
            ((Finset.mem_filter.mp a.2).2.2.trans (Finset.mem_filter.mp b.2).2.1)
        obtain ⟨t₁, ht₁, hval₁⟩ := hstep2 C S tC κ htC hS_ne hdisj hS_in hS_edge hS_sc hval
        have hlt : n - (C ∪ S).card < n - C.card := by
          have hcard_u : (C ∪ S).card = C.card + S.card := Finset.card_union_of_disjoint hdisj
          have hS_pos : 0 < S.card := Finset.card_pos.mpr hS_ne
          have hcu : (C ∪ S).card ≤ n := by simpa [Finset.card_fin] using Finset.card_le_univ (C ∪ S)
          omega
        exact ih (C ∪ S) t₁ (by omega) (le_trans htC ht₁) (hsub.trans Finset.subset_union_left)
          (fun i hi j hij => by
            rcases Finset.mem_union.mp hi with hiC | hiS
            · exact Finset.mem_union_left S (hcl i hiC j hij)
            · rcases hS_in i hiS j hij with hjC | hjS
              · exact Finset.mem_union_left S hjC
              · exact Finset.mem_union_right C hjS)
          (fun t ht i hi => by
            rcases Finset.mem_union.mp hi with hiC | hiS
            · exact hval t (le_trans ht₁ ht) i hiC
            · exact hval₁ t ht i hiS)
  obtain ⟨tStar, htStar, hval⟩ := hind n C₀ t₀ (Nat.sub_le _ _) ht₀ (Finset.Subset.refl _) hC₀_cl hκ₀
  exact ⟨tStar, htStar, κ, hval⟩

theorem prove_claim_8 : claim_8 := by
  intro n A α hA _ hT hα x₀
  have hn : 0 < n := Fin.pos hT.choose
  have hcont := continuous_protocol1 A hα
  refine ⟨peano_global_of_apriori_bound (protocol1 A α) hcont x₀ ‖x₀‖ le_rfl
    (fun x T hT hc hi => norm_le_init_of_integral_eq hn _ hcont (protocol1_max_nonpos hA) (protocol1_min_nonneg hA) x₀ T hT x hc hi), ?_⟩
  intro x hx _
  obtain ⟨tStar, htStar, κ, hκ⟩ := scc_topological_consensus hA hT x
    (fun C₀ hC₀_ne hC₀_cl hC₀_sc => by
      haveI : Nonempty C₀ := ⟨⟨hC₀_ne.choose, hC₀_ne.choose_spec⟩⟩
      let AC : Matrix C₀ C₀ ℝ := fun a b => A a.1 b.1
      have hAC : isNonnegMat AC := fun a b => hA a.1 b.1
      have hSC : isStronglyConnected AC := fun u v huv => hC₀_sc u v huv
      let xC : ℝ → C₀ → ℝ := fun t a => x t a.1
      have hxc : ContinuousOn xC (Set.Ici 0) :=
        continuousOn_pi.mpr fun a => (continuous_apply a.1).comp_continuousOn hx.1
      have hxd : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt xC
          (fun a => sigPow (α a.1) (∑ b ∈ Finset.univ.erase a, AC a b * (xC t b - xC t a))) (Set.Ici t) t := by
        intro t ht
        refine hasDerivWithinAt_pi.mpr fun a => ?_
        have hd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a.1).hasFDerivAt.comp_hasDerivWithinAt t (isODESol_right_deriv hx t ht)
        refine (hd.congr (fun _ _ => rfl) rfl).congr_deriv ?_
        have hsum_eq : ∑ j ∈ Finset.univ.erase a.1, A a.1 j * (x t j - x t a.1) =
            ∑ b ∈ Finset.univ.erase a, A a.1 b.1 * (x t b.1 - x t a.1) := by
          have h1 : ∑ j ∈ Finset.univ.erase a.1, A a.1 j * (x t j - x t a.1) =
              ∑ j ∈ C₀.erase a.1, A a.1 j * (x t j - x t a.1) := by
            symm
            refine Finset.sum_subset (Finset.erase_subset_erase _ (Finset.subset_univ _)) fun j hj hnot => ?_
            by_cases haj : A a.1 j = 0
            · simp [haj]
            · exfalso
              have hpos : 0 < A a.1 j := lt_of_le_of_ne (hA a.1 j) (Ne.symm haj)
              exact hnot (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hj, hC₀_cl a.1 a.2 j hpos⟩)
          rw [h1]
          exact (Finset.sum_nbij Subtype.val
            (fun b hb => Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hb) (Subtype.ext h), b.2⟩)
            (fun b₁ _ b₂ _ h => Subtype.ext h)
            (fun j hj => ⟨⟨j, Finset.mem_of_mem_erase hj⟩,
              Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hj) (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
            (fun _ _ => rfl)).symm
        change sigPow (α a.1) (∑ j ∈ Finset.univ.erase a.1, A a.1 j * (x t j - x t a.1)) =
          sigPow (α a.1) (∑ b ∈ Finset.univ.erase a, A a.1 b.1 * (x t b.1 - x t a.1))
        exact congrArg (sigPow (α a.1)) hsum_eq
      obtain ⟨ts, hts, κ, hκ⟩ := protocol1_step1_sc hAC hSC (fun a => hα a.1) xC 0 hxc hxd
      exact ⟨ts, hts, κ, fun t ht i hi => hκ t ht ⟨i, hi⟩⟩)
    (fun C S tC κ htC hS_ne hdisj hS_in hS_edge hS_sc hvalC => by
      haveI : Nonempty S := ⟨⟨hS_ne.choose, hS_ne.choose_spec⟩⟩
      let AS : Matrix S S ℝ := fun a b => A a.1 b.1
      let bS : S → ℝ := fun a => ∑ j ∈ C, A a.1 j
      have hAS : isNonnegMat AS := fun a b => hA a.1 b.1
      have hSC : isStronglyConnected AS := fun u v huv => hS_sc u v huv
      have hbS : ∀ a : S, 0 ≤ bS a := fun a => Finset.sum_nonneg fun j _ => hA a.1 j
      have hbS_ne : bS ≠ 0 := by
        obtain ⟨i, hiS, j, hjC, hij⟩ := hS_edge
        intro h0
        have hzero : bS ⟨i, hiS⟩ = 0 := congrFun h0 ⟨i, hiS⟩
        have hpos : 0 < bS ⟨i, hiS⟩ := Finset.sum_pos' (fun k _ => hA i k) ⟨j, hjC, hij⟩
        linarith
      let xS : ℝ → S → ℝ := fun t a => x t a.1
      have hxs : ContinuousOn xS (Set.Ici tC) :=
        continuousOn_pi.mpr fun a => ((continuous_apply a.1).comp_continuousOn hx.1).mono (Set.Ici_subset_Ici.mpr htC)
      have hxd : ∀ t : ℝ, tC ≤ t → HasDerivWithinAt xS
          (fun a => sigPow (α a.1) (∑ b ∈ Finset.univ.erase a, AS a b * (xS t b - xS t a) + bS a * (κ - xS t a))) (Set.Ici t) t := by
        intro t ht
        refine hasDerivWithinAt_pi.mpr fun a => ?_
        have hd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a.1).hasFDerivAt.comp_hasDerivWithinAt t (isODESol_right_deriv hx t (le_trans htC ht))
        refine (hd.congr (fun _ _ => rfl) rfl).congr_deriv ?_
        have hsplit : ∑ j ∈ Finset.univ.erase a.1, A a.1 j * (x t j - x t a.1) =
            ∑ j ∈ S.erase a.1, A a.1 j * (x t j - x t a.1) + ∑ j ∈ C, A a.1 j * (x t j - x t a.1) := by
          have hunion : Disjoint (S.erase a.1) C := hdisj.symm.mono_left (Finset.erase_subset _ _)
          rw [← Finset.sum_union hunion]
          refine (Finset.sum_subset ?_ ?_).symm
          · intro j hj
            rcases Finset.mem_union.mp hj with hjS | hjC
            · exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hjS, Finset.mem_univ _⟩
            · exact Finset.mem_erase.mpr ⟨fun h => (Finset.disjoint_left.mp hdisj hjC) (h ▸ a.2), Finset.mem_univ _⟩
          · intro j _ hnot
            by_cases haj : A a.1 j = 0
            · simp [haj]
            · exfalso
              have hpos : 0 < A a.1 j := lt_of_le_of_ne (hA a.1 j) (Ne.symm haj)
              rcases hS_in a.1 a.2 j hpos with hjC | hjS
              · exact hnot (Finset.mem_union_right _ hjC)
              · exact hnot (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase ‹_›, hjS⟩))
        change sigPow (α a.1) (∑ j ∈ Finset.univ.erase a.1, A a.1 j * (x t j - x t a.1)) =
          sigPow (α a.1) (∑ b ∈ Finset.univ.erase a, AS a b * (xS t b - xS t a) + bS a * (κ - xS t a))
        refine congrArg (sigPow (α a.1)) ?_
        rw [hsplit]
        congr 1
        · exact (Finset.sum_nbij (fun b : S => b.1)
            (fun b hb => Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hb) (Subtype.ext h), b.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun j hj => ⟨⟨j, Finset.mem_of_mem_erase hj⟩,
              Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hj) (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
            (fun _ _ => rfl)).symm
        · rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j hj => by rw [hvalC t ht j hj]
      obtain ⟨ts, hts, hκ⟩ := protocol1_step2_pinned hAS hSC hbS hbS_ne (fun a => hα a.1) xS tC hxs hxd
      exact ⟨ts, hts, fun t ht i hi => hκ t ht ⟨i, hi⟩⟩)
  refine ⟨fun j k => tendsto_const_nhds.congr' ?_, tStar, htStar, κ, hκ⟩
  filter_upwards [Filter.eventually_ge_atTop tStar] with t ht
  simp [hκ t ht j, hκ t ht k]

theorem prove_claim_9 : claim_9 := by
  intro n hn A ω α hA _ hSC hω hωL hα x₀ hωx₀
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcont := continuous_protocol3 A hα
  have hV_deriv_gen : ∀ (x : ℝ → Fin n → ℝ) (t : ℝ),
      HasDerivWithinAt x (protocol3 A α (x t)) (Set.Ici t) t →
      HasDerivWithinAt (fun s => ∑ i : Fin n, ω i / (1 + α i) * |x s i| ^ (1 + α i))
        (-dotProduct (fun i => sigPow (α i) (x t i))
          (((1 / 2 : ℝ) • (Matrix.diagonal ω * graphLaplacian A + (graphLaplacian A).transpose * Matrix.diagonal ω)).mulVec
            (fun i => sigPow (α i) (x t i)))) (Set.Ici t) t := by
    intro x t hxd
    have hd := hasDerivWithinAt_lyapV12 ω α x (fun t => protocol3 A α (x t)) t (fun i => (hα i).1)
      (fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t hxd)
    refine hd.congr_deriv ?_
    let s : Fin n → ℝ := fun i => sigPow (α i) (x t i)
    have hp3 : ∀ i, protocol3 A α (x t) i = -(graphLaplacian A).mulVec s i := fun i => by
      rw [graphLaplacian_mulVec_eq_neg, neg_neg]
      simp only [protocol3]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp [s]
    rw [symm_diag_lap_quad_sum ω (graphLaplacian A) s, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hp3 i]; ring
  set V₀ := ∑ i : Fin n, ω i / (1 + α i) * |x₀ i| ^ (1 + α i)
  have hV₀_nn : 0 ≤ V₀ := Finset.sum_nonneg fun i _ =>
    mul_nonneg (le_of_lt (div_pos (hω i) (by linarith [(hα i).1]))) (Real.rpow_nonneg (abs_nonneg _) _)
  set R := Finset.univ.sup' Finset.univ_nonempty (fun i => ((1 + α i) / ω i * V₀) ^ (1 / (1 + α i))) + 1
  have hR_pos : 0 < R := by
    have h0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => ((1 + α i) / ω i * V₀) ^ (1 / (1 + α i))) := by
      obtain ⟨i⟩ := (inferInstance : Nonempty (Fin n))
      exact (Real.rpow_nonneg (mul_nonneg (le_of_lt (div_pos (by have := (hα i).1; linarith) (hω i))) hV₀_nn) _).trans
        (Finset.le_sup' (fun k => ((1 + α k) / ω k * V₀) ^ (1 / (1 + α k))) (Finset.mem_univ i))
    linarith
  have hbound_from_V : ∀ z : Fin n → ℝ, ∑ i : Fin n, ω i / (1 + α i) * |z i| ^ (1 + α i) ≤ V₀ → ‖z‖ ≤ R := by
    intro z hz
    refine (pi_norm_le_iff_of_nonneg (le_of_lt hR_pos)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    have hterm : ω i / (1 + α i) * |z i| ^ (1 + α i) ≤ V₀ :=
      (Finset.single_le_sum (f := fun k => ω k / (1 + α k) * |z k| ^ (1 + α k))
        (fun k _ => mul_nonneg (le_of_lt (div_pos (hω k) (by have := (hα k).1; linarith)))
          (Real.rpow_nonneg (abs_nonneg _) _)) (Finset.mem_univ i)).trans hz
    have hpow : |z i| ^ (1 + α i) ≤ (1 + α i) / ω i * V₀ := by
      have := mul_le_mul_of_nonneg_left hterm (le_of_lt (div_pos (show 0 < 1 + α i by have := (hα i).1; linarith) (hω i)))
      calc |z i| ^ (1 + α i) = (1 + α i) / ω i * (ω i / (1 + α i) * |z i| ^ (1 + α i)) := by
            field_simp [ne_of_gt (hω i), show (1 + α i) ≠ 0 by linarith [(hα i).1]]
        _ ≤ (1 + α i) / ω i * V₀ := this
    have habs : |z i| ≤ ((1 + α i) / ω i * V₀) ^ (1 / (1 + α i)) := by
      have hpos : 0 < 1 + α i := by have := (hα i).1; linarith
      have := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hpow (by positivity : (0 : ℝ) ≤ 1 / (1 + α i))
      rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel (ne_of_gt hpos), Real.rpow_one] at this
    exact habs.trans ((Finset.le_sup' (fun k => ((1 + α k) / ω k * V₀) ^ (1 / (1 + α k))) (Finset.mem_univ i)).trans (by linarith))
  have hB_psd : ∀ s : Fin n → ℝ, 0 ≤ dotProduct s (((1 / 2 : ℝ) • (Matrix.diagonal ω * graphLaplacian A + (graphLaplacian A).transpose * Matrix.diagonal ω)).mulVec s) := by
    have ⟨_, _, hM_eq, hpsd, _, _⟩ := prove_claim_2 n hn A ω hA hSC hω hωL
    intro s
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 s
    simp only [star_trivial] at hq
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    linarith
  have hex : ∃ x : ℝ → Fin n → ℝ, isODESol (protocol3 A α) x ∧ x 0 = x₀ := by
    refine peano_global_of_apriori_bound (protocol3 A α) hcont x₀ R (hbound_from_V x₀ le_rfl) ?_
    intro x T hT hx_c hx_int t ht
    have hV_anti : ∀ s ∈ Set.Icc 0 T, ∑ i : Fin n, ω i / (1 + α i) * |x s i| ^ (1 + α i) ≤ V₀ := by
      let Vf : ℝ → ℝ := fun s => ∑ i : Fin n, ω i / (1 + α i) * |x s i| ^ (1 + α i)
      let Ve : ℝ → ℝ := fun s => if s ≤ T then Vf s else Vf T
      let de : ℝ → ℝ := fun s => if s < T then
        -dotProduct (fun i => sigPow (α i) (x s i))
          (((1 / 2 : ℝ) • (Matrix.diagonal ω * graphLaplacian A + (graphLaplacian A).transpose * Matrix.diagonal ω)).mulVec
            (fun i => sigPow (α i) (x s i))) else 0
      have hVc : ContinuousOn Ve (Set.Ici 0) := by
        have hVf_c : ContinuousOn Vf (Set.Icc 0 T) := continuousOn_sum_univ Finset.univ fun i _ =>
          continuousOn_const.mul (((continuous_apply i).comp_continuousOn hx_c).abs.rpow_const
            fun _ _ => Or.inr (by linarith [(hα i).1]))
        have h1 : ContinuousOn Ve (Set.Icc 0 T) := hVf_c.congr fun s hs => by simp [Ve, hs.2]
        have h2 : ContinuousOn Ve (Set.Ici T) := (continuousOn_const (c := Vf T)).congr fun s hs => by
          by_cases hle : s ≤ T
          · have heq : s = T := le_antisymm hle hs; simp only [Ve, heq, le_rfl, ↓reduceIte]
          · simp only [Ve, hle, ↓reduceIte]
        rw [show Set.Ici (0 : ℝ) = Set.Icc 0 T ∪ Set.Ici T by
          ext s; constructor
          · intro hs; by_cases hle : s ≤ T; exact Or.inl ⟨hs, hle⟩; exact Or.inr (le_of_not_ge hle)
          · rintro (hs | hs); exact hs.1; exact le_trans (le_of_lt hT) hs]
        exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Ici
      have hVd : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt Ve (de s) (Set.Ici s) s := by
        intro s hs
        by_cases hlt : s < T
        · simp only [de, hlt, ↓reduceIte]
          have hx0_eq : x 0 = x₀ := by simpa using hx_int 0 ⟨le_rfl, le_of_lt hT⟩
          have hxd := hasDerivWithinAt_right_of_integral_eq (x := x) hs hlt (hcont.comp_continuousOn hx_c)
            (fun r hr => by rw [hx0_eq]; exact hx_int r hr)
          refine (hV_deriv_gen x s hxd).congr_of_eventuallyEq ?_ (by simp [Ve, le_of_lt hlt, Vf])
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with r _ hr2
          simp [Ve, le_of_lt (Set.mem_Iio.mp hr2), Vf]
        · simp only [de, hlt, ↓reduceIte]
          refine (hasDerivWithinAt_const s (Set.Ici s) (Vf T)).congr (fun r hr => ?_) ?_
          · by_cases hrle : r ≤ T
            · have heq : r = T := le_antisymm hrle (le_of_not_gt hlt |>.trans hr); rw [heq]; simp [Ve]
            · simp [Ve, hrle]
          · by_cases hsle : s ≤ T
            · have heq : s = T := le_antisymm hsle (le_of_not_gt hlt); rw [heq]; simp [Ve]
            · simp [Ve, hsle]
      have hanti := antitoneOn_Ici_of_hasDerivWithinAt_nonpos hVc hVd fun s _ => by
        by_cases hlt : s < T
        · simp only [de, hlt, ↓reduceIte]; linarith [hB_psd (fun i => sigPow (α i) (x s i))]
        · simp [de, hlt]
      intro s hs
      have := hanti (Set.mem_Ici.mpr le_rfl) hs.1 hs.1
      have h0 : x 0 = x₀ := by simpa using hx_int 0 ⟨le_rfl, le_of_lt hT⟩
      simpa [Ve, hs.2, le_of_lt hT, Vf, h0, V₀] using this
    exact hbound_from_V (x t) (hV_anti t ht)
  refine ⟨hex, ?_⟩
  intro x hx hx0
  have hωx_const : ∀ t : ℝ, 0 ≤ t → ∑ i : Fin n, ω i * x t i = 0 := by
    have h := constant_of_hasDerivWithinAt_zero
      (continuousOn_sum_univ Finset.univ fun i _ => continuousOn_const.mul ((continuous_apply i).comp_continuousOn hx.1))
      (fun t ht => by
        have hd := HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t
            (isODESol_right_deriv hx t ht)).const_mul (ω i)
        let s : Fin n → ℝ := fun i => sigPow (α i) (x t i)
        have hp3 : ∀ i, protocol3 A α (x t) i = -(graphLaplacian A).mulVec s i := fun i => by
          rw [graphLaplacian_mulVec_eq_neg, neg_neg]
          simp only [protocol3]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp [s]
        have hz : ∑ i : Fin n, ω i * protocol3 A α (x t) i = 0 := by
          symm
          calc (0 : ℝ) = -∑ j : Fin n, (∑ i : Fin n, ω i * graphLaplacian A i j) * s j := by simp [hωL]
            _ = -∑ i : Fin n, ω i * (graphLaplacian A).mulVec s i := by
                  congr 1; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
                  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ i : Fin n, ω i * protocol3 A α (x t) i := by
                  rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [hp3 i]; ring
        exact (hd.congr (fun _ _ => rfl) rfl).congr_deriv hz)
    intro t ht
    have hct : ∑ i : Fin n, ω i * x t i = ∑ i : Fin n, ω i * x 0 i := h t ht
    rw [hct, hx0, hωx₀]
  obtain ⟨K₁, hK₁, hquad⟩ := mixed_sign_quad_lower_bound hA hSC hω hωL
  let Vf : ℝ → ℝ := fun t => ∑ i : Fin n, ω i / (1 + α i) * |x t i| ^ (1 + α i)
  let df : ℝ → ℝ := fun t => -dotProduct (fun i => sigPow (α i) (x t i))
    (((1 / 2 : ℝ) • (Matrix.diagonal ω * graphLaplacian A + (graphLaplacian A).transpose * Matrix.diagonal ω)).mulVec
      (fun i => sigPow (α i) (x t i)))
  have hVd : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt Vf (df t) (Set.Ici t) t :=
    fun t ht => hV_deriv_gen x t (isODESol_right_deriv hx t ht)
  have hVc : ContinuousOn Vf (Set.Ici 0) := continuousOn_sum_univ Finset.univ fun i _ =>
    continuousOn_const.mul (((continuous_apply i).comp_continuousOn hx.1).abs.rpow_const fun _ _ => Or.inr (by have := (hα i).1; linarith))
  have hV_anti := antitoneOn_Ici_of_hasDerivWithinAt_nonpos hVc hVd fun t _ => by
    dsimp only [df]; linarith [hB_psd (fun i => sigPow (α i) (x t i))]
  have hx_bound : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin n, |x t i| ≤ R := by
    intro t ht i
    have hle : Vf t ≤ V₀ := by simpa [Vf, hx0, V₀] using hV_anti (Set.mem_Ici.mpr le_rfl) ht ht
    have := hbound_from_V (x t) hle
    have hni : |x t i| ≤ ‖x t‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x t) i
    exact hni.trans this
  let α₀ := Finset.univ.sup' Finset.univ_nonempty α
  let p := 2 * α₀ / (1 + α₀)
  let Wt := ∑ i : Fin n, (ω i / (1 + α i)) ^ p
  let K₂ := (1 / Wt) * Finset.univ.inf' Finset.univ_nonempty (fun i => R ^ (2 * α i - (1 + α i) * p))
  have ⟨hp0, hp1, hK₂_pos, _⟩ := sigPow_ratio_lower_bound ω α x₀ R hω hα hR_pos (by simpa [hx0] using hx_bound 0 le_rfl)
  obtain ⟨tStar, htStar, _, _, hVzero⟩ := finite_time_lyapunov_right Vf df (K₁ * K₂) p
    (mul_pos hK₁ hK₂_pos) hp0 hp1
    (fun t _ => Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (div_pos (hω i) (by linarith [(hα i).1])))
      (Real.rpow_nonneg (abs_nonneg _) _))
    hVc hVd
    (fun t ht => by
      have hsgn : ∀ i : Fin n, (0 < sigPow (α i) (x t i) ↔ 0 < x t i) ∧ (sigPow (α i) (x t i) < 0 ↔ x t i < 0) :=
        fun i => ⟨sigPow_pos_iff, sigPow_neg_iff⟩
      have hq := hquad (x t) (hωx_const t ht) (fun i => sigPow (α i) (x t i)) hsgn
      have hr := (sigPow_ratio_lower_bound ω α (x t) R hω hα hR_pos (hx_bound t ht)).2.2.2
      have hK := mul_le_mul_of_nonneg_left hr (le_of_lt hK₁)
      dsimp only [df]; linarith)
  refine ⟨tStar, htStar, fun t ht j => ?_⟩
  have hsum0 := hVzero t ht
  have htj := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (le_of_lt (div_pos (hω i) (by linarith [(hα i).1]))) (Real.rpow_nonneg (abs_nonneg _) _)).mp
    hsum0 j (Finset.mem_univ j)
  have hrpow0 := (mul_eq_zero.mp htj).resolve_left (ne_of_gt (div_pos (hω j) (by linarith [(hα j).1])))
  have habs0 : |x t j| = 0 := by
    by_contra hne
    linarith [Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) (1 + α j)]
  exact abs_eq_zero.mp habs0

/- ======================================================================
   Block 5: Protocol (3) engines, Theorems 2-7, Corollaries 4-5
   ====================================================================== -/

/-- For nonnegative symmetric weights w_ij = w_ji with symmetric exponents α_ij = α_ji on positive edges,
    ∑_{i,j} w_ij δ_i sig(δ_j - δ_i)^{α_ij} = -(1/2) ∑_{i,j} w_ij |δ_j - δ_i|^{1 + α_ij}. -/
lemma symm_sigPow_sum_eq {V : Type*} [Fintype V]
    (w α : V → V → ℝ) (δ : V → ℝ)
    (hw_nn : ∀ i j, 0 ≤ w i j) (hw : ∀ i j, w i j = w j i)
    (hα_symm : ∀ i j, i ≠ j → 0 < w i j → α i j = α j i)
    (hα_pos : ∀ i j, 0 < α i j) :
    ∑ i : V, ∑ j : V, w i j * δ i * sigPow (α i j) (δ j - δ i) =
      -(1 / 2 : ℝ) * ∑ i : V, ∑ j : V, w i j * |δ j - δ i| ^ (1 + α i j) := by
  have hswap : ∑ i : V, ∑ j : V, w i j * δ i * sigPow (α i j) (δ j - δ i) =
      ∑ i : V, ∑ j : V, -(w i j * δ j * sigPow (α i j) (δ j - δ i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp [sigPow_zero]
    · by_cases hw0 : w i j = 0
      · simp [hw j i, hw0]
      · have hpos : 0 < w i j := lt_of_le_of_ne (hw_nn i j) (Ne.symm hw0)
        rw [hw j i, hα_symm j i (Ne.symm hij) (by rw [hw j i]; exact hpos),
          show δ i - δ j = -(δ j - δ i) by ring, sigPow_neg]
        ring
  have hadd : (2 : ℝ) * ∑ i : V, ∑ j : V, w i j * δ i * sigPow (α i j) (δ j - δ i) =
      -∑ i : V, ∑ j : V, w i j * |δ j - δ i| ^ (1 + α i j) := by
    rw [two_mul]
    conv_lhs => arg 2; rw [hswap]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hm := sigPow_mul_self (hα_pos i j) (r := δ j - δ i)
    have h1 := congrArg (fun z => -(w i j * z)) hm
    linarith
  linarith

/-- Symmetric cancellation: ∑_{i,j} w_ij sig(x_j - x_i)^{α_ij} = 0. -/
lemma symm_sigPow_sum_zero {V : Type*} [Fintype V]
    (w α : V → V → ℝ) (x : V → ℝ)
    (hw_nn : ∀ i j, 0 ≤ w i j) (hw : ∀ i j, w i j = w j i)
    (hα_symm : ∀ i j, i ≠ j → 0 < w i j → α i j = α j i) :
    ∑ i : V, ∑ j : V, w i j * sigPow (α i j) (x j - x i) = 0 := by
  have hswap : ∑ i : V, ∑ j : V, w i j * sigPow (α i j) (x j - x i) =
      -∑ i : V, ∑ j : V, w i j * sigPow (α i j) (x j - x i) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp [sigPow_zero]
    · by_cases hw0 : w i j = 0
      · simp [hw j i, hw0]
      · have hpos : 0 < w i j := lt_of_le_of_ne (hw_nn i j) (Ne.symm hw0)
        rw [hw j i, hα_symm j i (Ne.symm hij) (by rw [hw j i]; exact hpos),
          show x i - x j = -(x j - x i) by ring, sigPow_neg]
        ring
  linarith

/-- Core K₄-style lower bound: given w_ij ≥ 0, 0 < α_ij ≤ α₀ < 1, and |d_ij| ≤ B,
    K₄ * (∑ w_ij^{2/(1+α₀)} d_ij^2) ≤ ∑ w_ij^{2/(1+α₀)} |d_ij|^{2(1+α_ij)/(1+α₀)}. -/
lemma edge_power_lower_bound {ι : Type*} (s : Finset ι)
    (w α d : ι → ℝ) (α₀ B : ℝ)
    (hw : ∀ e ∈ s, 0 ≤ w e) (hα0 : ∀ e ∈ s, 0 < α e) (hα_le : ∀ e ∈ s, α e ≤ α₀)
    (hα0_lt : α₀ < 1) (hB : 0 < B) (hd : ∀ e ∈ s, |d e| ≤ B) :
    let q : ι → ℝ := fun e => (w e) ^ (2 / (1 + α₀))
    let r : ι → ℝ := fun e => (1 + α e) / (1 + α₀)
    let W := ∑ e ∈ s, q e
    (∀ e ∈ s, 0 ≤ q e) ∧
    (∀ (hW : 0 < W) (hne : s.Nonempty),
      let K := (1 / W) * s.inf' hne (fun e => (B ^ 2) ^ (r e - 1)) *
        s.inf' hne (fun e => if 0 < w e then q e else W)
      0 < K ∧
      K * ∑ e ∈ s, q e * (d e) ^ 2 ≤ ∑ e ∈ s, q e * ((d e) ^ 2) ^ (r e)) := by
  intro q r W
  by_cases hne0 : s.Nonempty
  swap
  · refine ⟨fun e he => (hne0 ⟨e, he⟩).elim, fun _ hne => (hne0 hne).elim⟩
  have hα0_pos : 0 < 1 + α₀ := by
    obtain ⟨e, he⟩ := hne0; linarith [hα0 e he, hα_le e he]
  have hq_nn : ∀ e ∈ s, 0 ≤ q e := fun e he => Real.rpow_nonneg (hw e he) _
  refine ⟨hq_nn, fun hW hne => ?_⟩
  set mB := s.inf' hne (fun e => (B ^ 2) ^ (r e - 1))
  set mQ := s.inf' hne (fun e => if 0 < w e then q e else W)
  have hmB_pos : 0 < mB := by
    obtain ⟨e, _, he⟩ := Finset.exists_mem_eq_inf' hne (fun e => (B ^ 2) ^ (r e - 1))
    change 0 < s.inf' hne (fun e => (B ^ 2) ^ (r e - 1))
    rw [he]; exact Real.rpow_pos_of_pos (sq_pos_of_pos hB) _
  have hmQ_pos : 0 < mQ := by
    obtain ⟨e, he_m, he⟩ := Finset.exists_mem_eq_inf' hne (fun e => if 0 < w e then q e else W)
    change 0 < s.inf' hne (fun e => if 0 < w e then q e else W)
    rw [he]; split_ifs with hwe
    · exact Real.rpow_pos_of_pos hwe _
    · exact hW
  set K := (1 / W) * mB * mQ
  have hK_pos : 0 < K := mul_pos (mul_pos (div_pos one_pos hW) hmB_pos) hmQ_pos
  refine ⟨hK_pos, ?_⟩
  by_cases hsum0 : ∑ e ∈ s, q e * (d e) ^ 2 = 0
  · rw [hsum0, mul_zero]
    exact Finset.sum_nonneg fun e he => mul_nonneg (hq_nn e he) (Real.rpow_nonneg (sq_nonneg _) _)
  · let spos : Finset ι := s.filter fun e => 0 < w e
    have hspos_ne : spos.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hsum0
      refine Finset.sum_eq_zero fun e he => ?_
      have hw0 : w e = 0 := by
        by_contra hne0
        have : e ∈ spos := Finset.mem_filter.mpr ⟨he, lt_of_le_of_ne (hw e he) (Ne.symm hne0)⟩
        simp [hemp] at this
      simp [q, hw0, Real.zero_rpow (by positivity : (2 / (1 + α₀) : ℝ) ≠ 0)]
    obtain ⟨e₀, he₀_sp, he₀_max⟩ := Finset.exists_max_image spos (fun e => (d e) ^ 2) hspos_ne
    have he₀_s : e₀ ∈ s := (Finset.mem_filter.mp he₀_sp).1
    have he₀_w : 0 < w e₀ := (Finset.mem_filter.mp he₀_sp).2
    have hde₀_pos : 0 < (d e₀) ^ 2 := by
      by_contra hc; push Not at hc
      have h0 : (d e₀) ^ 2 = 0 := le_antisymm hc (sq_nonneg _)
      apply hsum0
      refine Finset.sum_eq_zero fun e he => ?_
      by_cases hwe : 0 < w e
      · have hle := he₀_max e (Finset.mem_filter.mpr ⟨he, hwe⟩)
        have : (d e) ^ 2 = 0 := le_antisymm (hle.trans_eq h0) (sq_nonneg _)
        simp [this]
      · have hw0 : w e = 0 := le_antisymm (not_lt.mp hwe) (hw e he)
        simp [q, hw0, Real.zero_rpow (by positivity : (2 / (1 + α₀) : ℝ) ≠ 0)]
    have hdenom_le : ∑ e ∈ s, q e * (d e) ^ 2 ≤ W * (d e₀) ^ 2 := by
      calc ∑ e ∈ s, q e * (d e) ^ 2
          ≤ ∑ e ∈ s, q e * (d e₀) ^ 2 := Finset.sum_le_sum fun e he => by
            by_cases hwe : 0 < w e
            · exact mul_le_mul_of_nonneg_left (he₀_max e (Finset.mem_filter.mpr ⟨he, hwe⟩)) (hq_nn e he)
            · have hw0 : w e = 0 := le_antisymm (not_lt.mp hwe) (hw e he)
              simp [q, hw0, Real.zero_rpow (by positivity : (2 / (1 + α₀) : ℝ) ≠ 0)]
        _ = W * (d e₀) ^ 2 := (Finset.sum_mul _ _ _).symm
    have hre_le : r e₀ - 1 ≤ 0 := by
      have : (1 + α e₀) / (1 + α₀) ≤ 1 := (div_le_one hα0_pos).mpr (by linarith [hα_le e₀ he₀_s])
      linarith
    have hd_sq_le : (d e₀) ^ 2 ≤ B ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg (d e₀)) (hd e₀ he₀_s) 2
      simpa [sq_abs] using this
    have hmB_le : mB ≤ ((d e₀) ^ 2) ^ (r e₀ - 1) :=
      (Finset.inf'_le (fun e => (B ^ 2) ^ (r e - 1)) he₀_s).trans
        (Real.rpow_le_rpow_of_nonpos hde₀_pos hd_sq_le hre_le)
    have hmQ_le : mQ ≤ q e₀ := by
      have := Finset.inf'_le (fun e => if 0 < w e then q e else W) he₀_s
      simpa [he₀_w] using this
    calc K * ∑ e ∈ s, q e * (d e) ^ 2
        ≤ (1 / W) * mB * mQ * (W * (d e₀) ^ 2) := mul_le_mul_of_nonneg_left hdenom_le (le_of_lt hK_pos)
      _ = mQ * mB * (d e₀) ^ 2 := by field_simp [ne_of_gt hW]
      _ ≤ q e₀ * ((d e₀) ^ 2) ^ (r e₀ - 1) * (d e₀) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul hmQ_le hmB_le (le_of_lt hmB_pos) (hq_nn e₀ he₀_s)) (le_of_lt hde₀_pos)
      _ = q e₀ * ((d e₀) ^ 2) ^ (r e₀) := by
            rw [mul_assoc, ← Real.rpow_add_one (ne_of_gt hde₀_pos)]; congr 2; ring
      _ ≤ ∑ e ∈ s, q e * ((d e) ^ 2) ^ (r e) :=
            Finset.single_le_sum (fun e he => mul_nonneg (hq_nn e he) (Real.rpow_nonneg (sq_nonneg _) _)) he₀_s

/-- Core K₄ bound for a detail-balanced strongly connected graph (covers Theorems 2, 7 and Corollary 4). -/
lemma detail_balanced_protocol2_decay {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} {ω : V → ℝ} {α : V → V → ℝ} {κ B α₀ : ℝ}
    (hA : isNonnegMat A) (hSC : isStronglyConnected A)
    (hω : ∀ i, 0 < ω i) (hdb : ∀ i j, ω i * A i j = ω j * A j i)
    (hα : ∀ i j, 0 < α i j ∧ α i j < 1)
    (hα_symm : ∀ i j, i ≠ j → 0 < A i j → α i j = α j i)
    (hα_le : ∀ i j, α i j ≤ α₀) (hα0_lt : α₀ < 1) (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧
      ∀ x : V → ℝ, (∑ i : V, ω i * x i = κ * ∑ i : V, ω i) →
        (∀ i j : V, |x j - x i| ≤ B) →
        let V4 := (1 / 2 : ℝ) * ∑ i : V, ω i * (x i - κ) ^ 2
        K * V4 ^ ((1 + α₀) / 2) ≤ (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, ω i * A i j * |x j - x i| ^ (1 + α i j) := by
  by_cases hcard : Fintype.card V = 1
  · refine ⟨1, one_pos, fun x hx _ => ?_⟩
    obtain ⟨i₀⟩ := (inferInstance : Nonempty V)
    have huniq : ∀ i : V, i = i₀ := fun i => (Fintype.card_le_one_iff.mp (le_of_eq hcard)) i i₀
    have hsum1 : ∑ i : V, ω i * x i = ω i₀ * x i₀ :=
      Finset.sum_eq_single i₀ (fun j _ hj => (hj (huniq j)).elim) (fun h => (h (Finset.mem_univ _)).elim)
    have hsum2 : ∑ i : V, ω i = ω i₀ :=
      Finset.sum_eq_single i₀ (fun j _ hj => (hj (huniq j)).elim) (fun h => (h (Finset.mem_univ _)).elim)
    rw [hsum1, hsum2] at hx
    have hxi : x i₀ = κ := mul_left_cancel₀ (ne_of_gt (hω i₀)) (by linarith)
    have hV4 : (1 / 2 : ℝ) * ∑ i : V, ω i * (x i - κ) ^ 2 = 0 := by
      have hs0 : ∑ i : V, ω i * (x i - κ) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [huniq i, hxi]; ring
      rw [hs0, mul_zero]
    change 1 * ((1 / 2 : ℝ) * ∑ i : V, ω i * (x i - κ) ^ 2) ^ ((1 + α₀) / 2) ≤ _
    rw [hV4, Real.zero_rpow (by
      obtain ⟨i⟩ := (inferInstance : Nonempty V)
      have := (hα i i).1; have := hα_le i i; linarith), mul_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (le_of_lt (hω i)) (hA i j)) (Real.rpow_nonneg (abs_nonneg _) _))
  · have hcard2 : 2 ≤ Fintype.card V := by have := Fintype.card_pos (α := V); omega
    let p := (1 + α₀) / 2
    have hp0 : 0 < p := by
      obtain ⟨i⟩ := (inferInstance : Nonempty V)
      have := (hα i i).1; have := hα_le i i; dsimp only [p]; linarith
    have hp1 : p < 1 := by dsimp only [p]; linarith
    let w : V → V → ℝ := fun i j => ω i * A i j
    let Q : Matrix V V ℝ := Matrix.of fun i j => (w i j) ^ (2 / (1 + α₀))
    have hQ_nn : isNonnegMat Q := fun i j => Real.rpow_nonneg (mul_nonneg (le_of_lt (hω i)) (hA i j)) _
    have hQ_symm : Q.IsSymm := by
      ext i j; simp only [Matrix.transpose_apply, Q, Matrix.of_apply, w, hdb j i]
    have hQ_sc : isStronglyConnected Q := by
      intro u v huv
      have h_ind_p := hSC u v huv
      clear huv
      induction h_ind_p with
      | refl => exact Relation.ReflTransGen.refl
      | @tail c d _ hcd ih =>
        have hcd' : (0 : ℝ) < A d c := hcd
        exact Relation.ReflTransGen.tail ih (show (0 : ℝ) < Q d c from Real.rpow_pos_of_pos (mul_pos (hω d) hcd') _)
    -- Spectral gap of L(Q) on {δ | ω^T δ = 0} via positive compactness on the unit sphere
    have hgap : ∃ lam : ℝ, 0 < lam ∧ ∀ δ : V → ℝ, (∑ i : V, ω i * δ i = 0) →
        lam * ∑ i : V, ω i * (δ i) ^ 2 ≤ ∑ i : V, ∑ j : V, Q i j * (δ j - δ i) ^ 2 := by
      let S : Set (V → ℝ) := {δ | (∑ i : V, ω i * (δ i) ^ 2 = 1) ∧ ∑ i : V, ω i * δ i = 0}
      obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
      let δ0 : V → ℝ := fun i => if i = a then ω b else if i = b then -ω a else 0
      have hδ0_orth : ∑ i : V, ω i * δ0 i = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        rw [← Finset.add_sum_erase _ _ hb_mem]
        have hrest : ∑ i ∈ (Finset.univ.erase a).erase b, ω i * δ0 i = 0 :=
          Finset.sum_eq_zero fun i hi => by
            simp [δ0, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi), Finset.ne_of_mem_erase hi]
        rw [hrest, add_zero]
        simp only [δ0, ↓reduceIte, hab.symm]
        ring
      have hδ0_norm : 0 < ∑ i : V, ω i * (δ0 i) ^ 2 :=
        Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hω i)) (sq_nonneg _))
          ⟨a, Finset.mem_univ a, mul_pos (hω a) (by simp [δ0]; exact sq_pos_of_pos (hω b))⟩
      have hSne : S.Nonempty := by
        set r := Real.sqrt (∑ i : V, ω i * (δ0 i) ^ 2)
        have hr : 0 < r := Real.sqrt_pos.mpr hδ0_norm
        refine ⟨fun i => δ0 i / r, ?_, ?_⟩
        · calc ∑ i : V, ω i * (δ0 i / r) ^ 2 = (∑ i : V, ω i * (δ0 i) ^ 2) / r ^ 2 := by
                rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
            _ = 1 := by rw [Real.sq_sqrt (le_of_lt hδ0_norm), div_self (ne_of_gt hδ0_norm)]
        · calc ∑ i : V, ω i * (δ0 i / r) = (∑ i : V, ω i * δ0 i) / r := by
                rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
            _ = 0 := by rw [hδ0_orth, zero_div]
      have hScl : IsClosed S := IsClosed.inter
        (isClosed_eq (continuous_sum_univ _ fun i _ => continuous_const.mul ((continuous_apply i).pow 2)) continuous_const)
        (isClosed_eq (continuous_sum_univ _ fun i _ => continuous_const.mul (continuous_apply i)) continuous_const)
      set ωm := Finset.univ.inf' Finset.univ_nonempty ω
      have hωm : 0 < ωm := by
        obtain ⟨im, _, him⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty ω
        change 0 < Finset.univ.inf' Finset.univ_nonempty ω
        rw [him]; exact hω im
      have hSbdd : S ⊆ Metric.closedBall 0 (1 / Real.sqrt ωm) := fun δ hδ => by
        rw [Metric.mem_closedBall, dist_zero_right]
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
        rw [Real.norm_eq_abs]
        have h1 : ωm * (δ i) ^ 2 ≤ 1 := by
          calc ωm * (δ i) ^ 2 ≤ ω i * (δ i) ^ 2 := mul_le_mul_of_nonneg_right (Finset.inf'_le ω (Finset.mem_univ i)) (sq_nonneg _)
            _ ≤ ∑ k : V, ω k * (δ k) ^ 2 := Finset.single_le_sum (fun k _ => mul_nonneg (le_of_lt (hω k)) (sq_nonneg _)) (Finset.mem_univ i)
            _ = 1 := hδ.1
        have hsq : (δ i) ^ 2 ≤ (1 / Real.sqrt ωm) ^ 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hωm)]
          exact (le_div_iff₀ hωm).mpr (by linarith)
        nlinarith [sq_abs (δ i), abs_nonneg (δ i), show (0 : ℝ) ≤ 1 / Real.sqrt ωm by positivity]
      have hSc : IsCompact S := (isCompact_closedBall 0 _).of_isClosed_subset hScl hSbdd
      have hqc : Continuous (fun δ : V → ℝ => ∑ i : V, ∑ j : V, Q i j * (δ j - δ i) ^ 2) :=
        continuous_sum_univ _ fun i _ => continuous_sum_univ _ fun j _ =>
          continuous_const.mul (((continuous_apply j).sub (continuous_apply i)).pow 2)
      obtain ⟨δ₁, hδ₁, hmin⟩ := hSc.exists_isMinOn hSne hqc.continuousOn
      have hlam_pos : 0 < ∑ i : V, ∑ j : V, Q i j * (δ₁ j - δ₁ i) ^ 2 := by
        have hnn : 0 ≤ ∑ i : V, ∑ j : V, Q i j * (δ₁ j - δ₁ i) ^ 2 :=
          Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hQ_nn i j) (sq_nonneg _)
        refine lt_of_le_of_ne hnn (Ne.symm fun h0 => ?_)
        have hLδ : (graphLaplacian Q).mulVec δ₁ = 0 := by
          ext i; rw [graphLaplacian_mulVec_apply]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hi := (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
            Finset.sum_nonneg fun v _ => mul_nonneg (hQ_nn u v) (sq_nonneg _)).mp h0 i (Finset.mem_univ i)
          have hj := (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
            mul_nonneg (hQ_nn i v) (sq_nonneg _)).mp hi j (Finset.mem_univ j)
          rcases mul_eq_zero.mp hj with hq0 | hsq0
          · simp [hq0]
          · have := sq_eq_zero_iff.mp hsq0; simp [show δ₁ i - δ₁ j = 0 by linarith]
        have htree : hasSpanningTree Q := ⟨a, fun v => by
          by_cases hv : v = a; subst hv; exact Relation.ReflTransGen.refl; exact hQ_sc a v (Ne.symm hv)⟩
        have hconst := graphLaplacian_ker_const_of_spanningTree hQ_nn htree hLδ
        have horth := hδ₁.2
        have hsum_c : ∑ i : V, ω i * δ₁ i = (∑ i : V, ω i) * δ₁ a := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [hconst i a]
        rw [hsum_c] at horth
        have hωsum_pos : 0 < ∑ i : V, ω i := Finset.sum_pos (fun i _ => hω i) Finset.univ_nonempty
        have hδa0 : δ₁ a = 0 := (mul_eq_zero.mp horth).resolve_left (ne_of_gt hωsum_pos)
        have : ∑ i : V, ω i * (δ₁ i) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hconst i a, hδa0]; simp
        linarith [hδ₁.1]
      refine ⟨∑ i : V, ∑ j : V, Q i j * (δ₁ j - δ₁ i) ^ 2, hlam_pos, fun δ hδ => ?_⟩
      by_cases h0 : ∑ i : V, ω i * (δ i) ^ 2 = 0
      · rw [h0, mul_zero]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hQ_nn i j) (sq_nonneg _)
      · have hp : 0 < ∑ i : V, ω i * (δ i) ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hω i)) (sq_nonneg _)) (Ne.symm h0)
        set r := Real.sqrt (∑ i : V, ω i * (δ i) ^ 2)
        have hr : 0 < r := Real.sqrt_pos.mpr hp
        let δn : V → ℝ := fun i => δ i / r
        have hδn : δn ∈ S := ⟨by
          calc ∑ i : V, ω i * (δ i / r) ^ 2 = (∑ i : V, ω i * (δ i) ^ 2) / r ^ 2 := by
                rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
            _ = 1 := by rw [Real.sq_sqrt (le_of_lt hp), div_self (ne_of_gt hp)], by
          calc ∑ i : V, ω i * (δ i / r) = (∑ i : V, ω i * δ i) / r := by
                rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
            _ = 0 := by rw [hδ, zero_div]⟩
        have hsc : ∑ i : V, ∑ j : V, Q i j * (δ j - δ i) ^ 2 =
            r ^ 2 * ∑ i : V, ∑ j : V, Q i j * (δn j - δn i) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          simp only [δn]; field_simp [ne_of_gt hr]
        rw [hsc, Real.sq_sqrt (le_of_lt hp)]
        simpa [mul_comm] using mul_le_mul_of_nonneg_left (hmin hδn) (le_of_lt hp)
    obtain ⟨lam, hlam_pos, hgap_ineq⟩ := hgap
    let W := ∑ e : V × V, Q e.1 e.2
    have hW_pos : 0 < W := by
      obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
      have hpath := hQ_sc a b hab
      have hex_edge : ∀ u v : V, hasPath Q u v → u ≠ v → ∃ c d : V, 0 < Q d c := fun u v hp => by
        induction hp with
        | refl => intro h; exact (h rfl).elim
        | @tail c d _ hcd _ => intro _; exact ⟨c, d, hcd⟩
      obtain ⟨c, d, hd⟩ := hex_edge a b hpath hab
      exact Finset.sum_pos' (fun e _ => hQ_nn e.1 e.2) ⟨(d, c), Finset.mem_univ _, hd⟩
    have hK4_ex := fun x : V → ℝ => fun (hdx : ∀ i j : V, |x j - x i| ≤ B) =>
      (edge_power_lower_bound (Finset.univ : Finset (V × V))
        (fun e => w e.1 e.2) (fun e => α e.1 e.2) (fun e => x e.2 - x e.1) α₀ B
        (fun e _ => mul_nonneg (le_of_lt (hω e.1)) (hA e.1 e.2))
        (fun e _ => (hα e.1 e.2).1) (fun e _ => hα_le e.1 e.2) hα0_lt hB
        (fun e _ => hdx e.1 e.2)).2 hW_pos Finset.univ_nonempty
    let K4 := (1 / W) *
      (Finset.univ : Finset (V × V)).inf' Finset.univ_nonempty (fun e => (B ^ 2) ^ ((1 + α e.1 e.2) / (1 + α₀) - 1)) *
      (Finset.univ : Finset (V × V)).inf' Finset.univ_nonempty (fun e => if 0 < w e.1 e.2 then Q e.1 e.2 else W)
    have hK4_pos : 0 < K4 := (hK4_ex (fun _ => 0) (fun _ _ => by simp [le_of_lt hB])).1
    refine ⟨(1 / 2 : ℝ) * (2 * K4 * lam) ^ p, by positivity, fun x hx hdx => ?_⟩
    have hδ_orth : ∑ i : V, ω i * (x i - κ) = 0 := by
      have : ∑ i : V, ω i * (x i - κ) = ∑ i : V, ω i * x i - κ * ∑ i : V, ω i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hstep1 := (pow_sum_ineq (Finset.univ : Finset (V × V))
      (fun e => Q e.1 e.2 * ((x e.2 - x e.1) ^ 2) ^ ((1 + α e.1 e.2) / (1 + α₀))) p
      (fun e _ => mul_nonneg (hQ_nn e.1 e.2) (Real.rpow_nonneg (sq_nonneg _) _)) hp0 (le_of_lt hp1)).1
    have hrhs_eq : ∑ i : V, ∑ j : V, w i j * |x j - x i| ^ (1 + α i j) =
        ∑ e : V × V, (Q e.1 e.2 * ((x e.2 - x e.1) ^ 2) ^ ((1 + α e.1 e.2) / (1 + α₀))) ^ p := by
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun e _ => ?_
      have hα0p : (1 + α₀) ≠ 0 := by
        obtain ⟨i⟩ := (inferInstance : Nonempty V); linarith [(hα i i).1, hα_le i i]
      rw [Real.mul_rpow (hQ_nn e.1 e.2) (Real.rpow_nonneg (sq_nonneg _) _)]
      have h1 : (Q e.1 e.2) ^ p = w e.1 e.2 := by
        simp only [Q, Matrix.of_apply, p]
        rw [← Real.rpow_mul (mul_nonneg (le_of_lt (hω e.1)) (hA e.1 e.2))]
        have : 2 / (1 + α₀) * ((1 + α₀) / 2) = 1 := by field_simp [hα0p]
        rw [this, Real.rpow_one]
      have h2 : (((x e.2 - x e.1) ^ 2) ^ ((1 + α e.1 e.2) / (1 + α₀))) ^ p = |x e.2 - x e.1| ^ (1 + α e.1 e.2) := by
        rw [← sq_abs (x e.2 - x e.1), ← Real.rpow_natCast |x e.2 - x e.1| 2,
          ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
        congr 1; simp only [p]; push_cast; field_simp [hα0p]
      rw [h1, h2]
    have hK4_le : K4 * ∑ e : V × V, Q e.1 e.2 * (x e.2 - x e.1) ^ 2 ≤
        ∑ e : V × V, Q e.1 e.2 * ((x e.2 - x e.1) ^ 2) ^ ((1 + α e.1 e.2) / (1 + α₀)) :=
      (hK4_ex x hdx).2
    have hgap_x : lam * ∑ i : V, ω i * (x i - κ) ^ 2 ≤ ∑ e : V × V, Q e.1 e.2 * (x e.2 - x e.1) ^ 2 := by
      rw [Fintype.sum_prod_type' (fun i j => Q i j * (x j - x i) ^ 2)]
      simpa using hgap_ineq (fun i => x i - κ) hδ_orth
    have hcomb : 2 * K4 * lam * ((1 / 2 : ℝ) * ∑ i : V, ω i * (x i - κ) ^ 2) ≤
        ∑ e : V × V, Q e.1 e.2 * ((x e.2 - x e.1) ^ 2) ^ ((1 + α e.1 e.2) / (1 + α₀)) := by
      calc 2 * K4 * lam * ((1 / 2 : ℝ) * ∑ i : V, ω i * (x i - κ) ^ 2)
          = K4 * (lam * ∑ i : V, ω i * (x i - κ) ^ 2) := by ring
        _ ≤ K4 * ∑ e : V × V, Q e.1 e.2 * (x e.2 - x e.1) ^ 2 := mul_le_mul_of_nonneg_left hgap_x (le_of_lt hK4_pos)
        _ ≤ _ := hK4_le
    have hV4_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : V, ω i * (x i - κ) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hω i)) (sq_nonneg _))
    rw [hrhs_eq]
    have hpow := Real.rpow_le_rpow (mul_nonneg (by positivity) hV4_nn) hcomb (le_of_lt hp0)
    rw [Real.mul_rpow (by positivity) hV4_nn] at hpow
    linarith

/-- Helper: protocol2 on a strongly connected detail-balanced subset converges to weighted average in finite time. -/
lemma protocol2_step1_db {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} {ω : V → ℝ} {α : V → V → ℝ}
    (hA : isNonnegMat A) (hSC : isStronglyConnected A)
    (hω : ∀ i, 0 < ω i) (hdb : ∀ i j, ω i * A i j = ω j * A j i)
    (hα : ∀ i j, 0 < α i j ∧ α i j < 1)
    (hα_symm : ∀ i j, i ≠ j → 0 < A i j → α i j = α j i)
    (x : ℝ → V → ℝ) (t₀ : ℝ)
    (hcont : ContinuousOn x (Set.Ici t₀))
    (hderiv : ∀ t : ℝ, t₀ ≤ t → HasDerivWithinAt x
      (fun i => ∑ j ∈ Finset.univ.erase i, A i j * sigPow (α i j) (x t j - x t i)) (Set.Ici t) t) :
    let κ := (∑ i : V, ω i * x t₀ i) / (∑ i : V, ω i)
    ∃ tStar : ℝ, t₀ ≤ tStar ∧ ∀ t : ℝ, tStar ≤ t → ∀ i : V, x t i = κ := by
  set ωsum := ∑ i : V, ω i
  have hωsum_pos : 0 < ωsum := Finset.sum_pos (fun i _ => hω i) Finset.univ_nonempty
  set κ := (∑ i : V, ω i * x t₀ i) / ωsum
  have hinv : ∀ t : ℝ, t₀ ≤ t → ∑ i : V, ω i * x t i = κ * ωsum := by
    have hconst := constant_of_hasDerivWithinAt_zero
      (continuousOn_sum_univ Finset.univ fun i _ => continuousOn_const.mul ((continuous_apply i).comp_continuousOn hcont))
      (fun t ht => by
        have hd := HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht)).const_mul (ω i)
        have hzero : ∑ i : V, ω i * ∑ j ∈ Finset.univ.erase i, A i j * sigPow (α i j) (x t j - x t i) = 0 :=
          calc ∑ i : V, ω i * ∑ j ∈ Finset.univ.erase i, A i j * sigPow (α i j) (x t j - x t i)
            = ∑ i : V, ∑ j : V, (ω i * A i j) * sigPow (α i j) (x t j - x t i) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
                simp [sigPow_zero, mul_assoc]
          _ = 0 := symm_sigPow_sum_zero (fun i j => ω i * A i j) α (x t)
                (fun i j => mul_nonneg (le_of_lt (hω i)) (hA i j)) hdb
                (fun i j hij hw => hα_symm i j hij ((mul_pos_iff_of_pos_left (hω i)).mp hw))
        exact (hd.congr (fun _ _ => rfl) rfl).congr_deriv hzero)
    intro t ht
    have hct : ∑ i : V, ω i * x t i = ∑ i : V, ω i * x t₀ i := hconst t ht
    rw [hct]; simp [κ, div_mul_cancel₀ _ (ne_of_gt hωsum_pos)]
  have hx_le := max_le_init_of_right_deriv_V x
    (fun t i => ∑ j ∈ Finset.univ.erase i, A i j * sigPow (α i j) (x t j - x t i)) t₀ hcont hderiv
    (fun t _ i hi => Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hA i j) (by
      by_contra hp; push Not at hp; linarith [sigPow_pos_iff.mp hp, hi j]))
  have hx_ge := min_ge_init_of_right_deriv_V x
    (fun t i => ∑ j ∈ Finset.univ.erase i, A i j * sigPow (α i j) (x t j - x t i)) t₀ hcont hderiv
    (fun t _ i hi => Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (sigPow_nonneg_iff.mpr (by linarith [hi j])))
  set M₀ := Finset.univ.sup' Finset.univ_nonempty (fun j => x t₀ j)
  set m₀ := Finset.univ.inf' Finset.univ_nonempty (fun j => x t₀ j)
  set B := M₀ - m₀ + 1
  have hB : 0 < B := by
    obtain ⟨i⟩ := (inferInstance : Nonempty V)
    linarith [Finset.inf'_le (fun j => x t₀ j) (Finset.mem_univ i), Finset.le_sup' (fun j => x t₀ j) (Finset.mem_univ i)]
  have hdx : ∀ t : ℝ, t₀ ≤ t → ∀ i j : V, |x t j - x t i| ≤ B := fun t ht i j =>
    abs_le.mpr ⟨by linarith [hx_ge t ht j, hx_le t ht i], by linarith [hx_le t ht j, hx_ge t ht i]⟩
  set α₀ := (Finset.univ : Finset (V × V)).sup' Finset.univ_nonempty (fun e => α e.1 e.2)
  have hα0_lt : α₀ < 1 := by
    obtain ⟨e, _, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun e : V × V => α e.1 e.2)
    change (Finset.univ : Finset (V × V)).sup' Finset.univ_nonempty (fun e => α e.1 e.2) < 1
    rw [he]; exact (hα e.1 e.2).2
  have hα0_pos : 0 < α₀ := by
    obtain ⟨i⟩ := (inferInstance : Nonempty V)
    exact lt_of_lt_of_le (hα i i).1 (Finset.le_sup' (fun e : V × V => α e.1 e.2) (Finset.mem_univ (i, i)))
  obtain ⟨K, hK_pos, hdecay⟩ := detail_balanced_protocol2_decay hA hSC hω hdb hα hα_symm
    (fun i j => Finset.le_sup' (fun e : V × V => α e.1 e.2) (Finset.mem_univ (i, j))) hα0_lt hB
  let V4 : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ∑ i : V, ω i * (x t i - κ) ^ 2
  let d4 : ℝ → ℝ := fun t => -(1 / 2 : ℝ) * ∑ i : V, ∑ j : V, ω i * A i j * |x t j - x t i| ^ (1 + α i j)
  have hV4_d : ∀ t : ℝ, t₀ ≤ t → HasDerivWithinAt V4 (d4 t) (Set.Ici t) t := by
    intro t ht
    have hd := HasDerivWithinAt.const_mul (1 / 2 : ℝ) (HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht)).sub_const κ).pow 2).const_mul (ω i))
    refine (hd.congr (fun _ _ => rfl) rfl).congr_deriv ?_
    have hsum : ∑ i : V, ω i * (2 * (x t i - κ) ^ 1 * ∑ j ∈ Finset.univ.erase i, A i j * sigPow (α i j) (x t j - x t i)) =
        2 * ∑ i : V, ∑ j : V, (ω i * A i j) * (x t i - κ) * sigPow (α i j) ((x t j - κ) - (x t i - κ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_one, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [sub_self, sigPow_zero, mul_zero, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (x t j - κ) - (x t i - κ) = x t j - x t i by ring]; ring
    have hsym_eq := symm_sigPow_sum_eq (fun i j => ω i * A i j) α (fun i => x t i - κ)
      (fun i j => mul_nonneg (le_of_lt (hω i)) (hA i j)) hdb
      (fun i j hij hw => hα_symm i j hij ((mul_pos_iff_of_pos_left (hω i)).mp hw))
      (fun i j => (hα i j).1)
    change (1 / 2 : ℝ) * (∑ i : V, ω i * (2 * (x t i - κ) ^ 1 * ∑ j ∈ Finset.univ.erase i, A i j * sigPow (α i j) (x t j - x t i))) = d4 t
    rw [hsum, hsym_eq]
    dsimp only [d4]
    have : ∑ i : V, ∑ j : V, ω i * A i j * |(x t j - κ) - (x t i - κ)| ^ (1 + α i j) =
        ∑ i : V, ∑ j : V, ω i * A i j * |x t j - x t i| ^ (1 + α i j) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [show (x t j - κ) - (x t i - κ) = x t j - x t i by ring]
    rw [this]; ring
  have hV4_c : ContinuousOn V4 (Set.Ici t₀) :=
    continuousOn_const.mul (continuousOn_sum_univ Finset.univ fun i _ =>
      continuousOn_const.mul ((((continuous_apply i).comp_continuousOn hcont).sub continuousOn_const).pow 2))
  obtain ⟨tStar, htStar, hzero⟩ := finite_time_lyapunov_shift V4 d4 t₀ K ((1 + α₀) / 2)
    hK_pos (by linarith) (by linarith)
    (fun t _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hω i)) (sq_nonneg _)))
    hV4_c hV4_d
    (fun t ht => by
      have := hdecay (x t) (hinv t ht) (hdx t ht)
      dsimp only [d4, V4]; linarith)
  refine ⟨tStar, htStar, fun t ht i => ?_⟩
  have hsum0 : ∑ k : V, ω k * (x t k - κ) ^ 2 = 0 := by
    have hz : (1 / 2 : ℝ) * ∑ k : V, ω k * (x t k - κ) ^ 2 = 0 := hzero t ht
    linarith
  have hti := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (le_of_lt (hω k)) (sq_nonneg _)).mp
    hsum0 i (Finset.mem_univ i)
  linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hti).resolve_left (ne_of_gt (hω i)))]

/-- Step 2 for protocol2: strongly connected detail-balanced set pinned to constant κ by arbitrary edges converges to κ. -/
lemma protocol2_step2_db_pinned {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {ι : Type*} [Fintype ι]
    {A : Matrix V V ℝ} {ω : V → ℝ} {α : V → V → ℝ}
    {P : V → ι → ℝ} {β : V → ι → ℝ} {κ : ℝ}
    (hA : isNonnegMat A) (hSC : isStronglyConnected A)
    (hω : ∀ i, 0 < ω i) (hdb : ∀ i j, ω i * A i j = ω j * A j i)
    (hα : ∀ i j, 0 < α i j ∧ α i j < 1)
    (hα_symm : ∀ i j, i ≠ j → 0 < A i j → α i j = α j i)
    (hP : ∀ i k, 0 ≤ P i k) (hP_pos : ∃ i k, 0 < P i k)
    (hβ : ∀ i k, 0 < β i k ∧ β i k < 1)
    (x : ℝ → V → ℝ) (t₀ : ℝ)
    (hcont : ContinuousOn x (Set.Ici t₀))
    (hderiv : ∀ t : ℝ, t₀ ≤ t → HasDerivWithinAt x
      (fun i => ∑ j ∈ Finset.univ.erase i, A i j * sigPow (α i j) (x t j - x t i) +
        ∑ k : ι, P i k * sigPow (β i k) (κ - x t i)) (Set.Ici t) t) :
    ∃ tStar : ℝ, t₀ ≤ tStar ∧ ∀ t : ℝ, tStar ≤ t → ∀ i : V, x t i = κ := by
  haveI : Nonempty ι := ⟨hP_pos.choose_spec.choose⟩
  set M₀ := max κ (Finset.univ.sup' Finset.univ_nonempty (fun j => x t₀ j))
  set m₀ := min κ (Finset.univ.inf' Finset.univ_nonempty (fun j => x t₀ j))
  have hbound_side : ∀ t : ℝ, t₀ ≤ t → ∀ i : V, m₀ ≤ x t i ∧ x t i ≤ M₀ := by
    let xe : ℝ → Option V → ℝ := fun t o => o.elim κ (x t)
    let de : ℝ → Option V → ℝ := fun t o => o.elim 0 fun i =>
      ∑ j ∈ Finset.univ.erase i, A i j * sigPow (α i j) (x t j - x t i) +
        ∑ k : ι, P i k * sigPow (β i k) (κ - x t i)
    have hxc : ContinuousOn xe (Set.Ici t₀) := continuousOn_pi.mpr fun o => by
      cases o with
      | none => exact continuousOn_const
      | some i => exact fun s hs => (continuous_apply i).continuousAt.comp_continuousWithinAt (hcont s hs)
    have hxd : ∀ t : ℝ, t₀ ≤ t → HasDerivWithinAt xe (de t) (Set.Ici t) t := fun t ht =>
      hasDerivWithinAt_pi.mpr fun o => by
        cases o with
        | none => exact hasDerivWithinAt_const t _ κ
        | some i => exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht)
    have hmax := max_le_init_of_right_deriv_V xe de t₀ hxc hxd fun t _ o ho => by
      cases o with
      | none => simp [de]
      | some i =>
        refine add_nonpos (Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hA i j) ?_)
          (Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hP i k) ?_)
        · by_contra hp; push Not at hp
          have h1 : x t j ≤ x t i := ho (some j)
          linarith [sigPow_pos_iff.mp hp, h1]
        · by_contra hp; push Not at hp
          have h1 : κ ≤ x t i := ho none
          linarith [sigPow_pos_iff.mp hp, h1]
    have hmin := min_ge_init_of_right_deriv_V xe de t₀ hxc hxd fun t _ o ho => by
      cases o with
      | none => simp [de]
      | some i =>
        refine add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (sigPow_nonneg_iff.mpr (by have h1 : x t i ≤ x t j := ho (some j); linarith)))
          (Finset.sum_nonneg fun k _ => mul_nonneg (hP i k) (sigPow_nonneg_iff.mpr (by have h1 : x t i ≤ κ := ho none; linarith)))
    intro t ht i
    constructor
    · refine (Finset.le_inf' _ _ fun o _ => ?_).trans (hmin t ht (some i))
      cases o with | none => exact min_le_left _ _ | some j => exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
    · refine (hmax t ht (some i)).trans (Finset.sup'_le _ _ fun o _ => ?_)
      cases o with | none => exact le_max_left _ _ | some j => exact (Finset.le_sup' _ (Finset.mem_univ j)).trans (le_max_right _ _)
  set B := M₀ - m₀ + 1
  have hB : 0 < B := by
    have h1 : m₀ ≤ κ := min_le_left _ _
    have h2 : κ ≤ M₀ := le_max_left _ _
    linarith
  set α₀ := max ((Finset.univ : Finset (V × V)).sup' Finset.univ_nonempty (fun e => α e.1 e.2))
                ((Finset.univ : Finset (V × ι)).sup' Finset.univ_nonempty (fun e => β e.1 e.2))
  have hα0_pos : 0 < α₀ := by
    obtain ⟨i⟩ := (inferInstance : Nonempty V)
    exact (lt_of_lt_of_le (hα i i).1 (Finset.le_sup' (fun e : V × V => α e.1 e.2) (Finset.mem_univ (i, i)))).trans_le (le_max_left _ _)
  have hα0_lt : α₀ < 1 := by
    refine max_lt ?_ ?_
    · obtain ⟨e, _, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun e : V × V => α e.1 e.2)
      rw [he]; exact (hα e.1 e.2).2
    · obtain ⟨e, _, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun e : V × ι => β e.1 e.2)
      rw [he]; exact (hβ e.1 e.2).2
  set p := (1 + α₀) / 2
  have hp0 : 0 < p := by dsimp only [p]; linarith
  have hp1 : p < 1 := by dsimp only [p]; linarith
  have hα0p : (1 + α₀) ≠ 0 := by linarith
  let E := (V × V) ⊕ (V × ι)
  let ew : E → ℝ := fun e => match e with
    | Sum.inl (i, j) => ω i * A i j
    | Sum.inr (i, k) => 2 * (ω i * P i k)
  let eα : E → ℝ := fun e => match e with
    | Sum.inl (i, j) => α i j
    | Sum.inr (i, k) => β i k
  let eq_ : E → ℝ := fun e => (ew e) ^ (2 / (1 + α₀))
  let W := ∑ e : E, eq_ e
  have hew_nn : ∀ e ∈ (Finset.univ : Finset E), 0 ≤ ew e := fun e _ => by
    cases e with
    | inl p => exact mul_nonneg (le_of_lt (hω p.1)) (hA p.1 p.2)
    | inr p => exact mul_nonneg (by norm_num) (mul_nonneg (le_of_lt (hω p.1)) (hP p.1 p.2))
  have heα_pos : ∀ e ∈ (Finset.univ : Finset E), 0 < eα e := fun e _ => by
    cases e with | inl p => exact (hα p.1 p.2).1 | inr p => exact (hβ p.1 p.2).1
  have heα_le : ∀ e ∈ (Finset.univ : Finset E), eα e ≤ α₀ := fun e _ => by
    cases e with
    | inl p => exact (Finset.le_sup' (fun e : V × V => α e.1 e.2) (Finset.mem_univ p)).trans (le_max_left _ _)
    | inr p => exact (Finset.le_sup' (fun e : V × ι => β e.1 e.2) (Finset.mem_univ p)).trans (le_max_right _ _)
  have hW_pos : 0 < W := by
    obtain ⟨ip, kp, hp⟩ := hP_pos
    exact Finset.sum_pos' (fun e he => Real.rpow_nonneg (hew_nn e he) _)
      ⟨Sum.inr (ip, kp), Finset.mem_univ _, Real.rpow_pos_of_pos (mul_pos two_pos (mul_pos (hω ip) hp)) _⟩
  let Qmat : Matrix V V ℝ := Matrix.of fun i j => (ω i * A i j) ^ (2 / (1 + α₀))
  let bvec : V → ℝ := fun i => ∑ k : ι, (ω i * P i k) ^ (2 / (1 + α₀))
  have hQ_nn : isNonnegMat Qmat := fun i j => Real.rpow_nonneg (mul_nonneg (le_of_lt (hω i)) (hA i j)) _
  have hQ_symm : Qmat.IsSymm := by ext i j; simp [Qmat, hdb j i]
  have hQ_sc : isStronglyConnected Qmat := fun u v huv => by
    have h_ind_p := hSC u v huv
    clear huv
    induction h_ind_p with
    | refl => exact Relation.ReflTransGen.refl
    | @tail c d _ hcd ih =>
      have hcd' : (0 : ℝ) < A d c := hcd
      exact Relation.ReflTransGen.tail ih (show (0 : ℝ) < Qmat d c from Real.rpow_pos_of_pos (mul_pos (hω d) hcd') _)
  have hb_nn : ∀ i, 0 ≤ bvec i := fun i => Finset.sum_nonneg fun k _ => Real.rpow_nonneg (mul_nonneg (le_of_lt (hω i)) (hP i k)) _
  have hb_ne : bvec ≠ 0 := by
    obtain ⟨ip, kp, hp⟩ := hP_pos
    intro h0
    have hpos : 0 < bvec ip := Finset.sum_pos' (fun k _ => Real.rpow_nonneg (mul_nonneg (le_of_lt (hω ip)) (hP ip k)) _)
      ⟨kp, Finset.mem_univ kp, Real.rpow_pos_of_pos (mul_pos (hω ip) hp) _⟩
    have hb0 : bvec ip = 0 := congrFun h0 ip
    linarith
  have hpd := posDef_laplacian_add_diag hQ_nn ⟨hQ_symm, hQ_sc⟩ hb_nn hb_ne
  -- Uniform lower bound λ > 0 on δ^T (L(Q) + diag b) δ / ∑ ω_i δ_i^2
  have hlam_ex : ∃ lam : ℝ, 0 < lam ∧ ∀ δ : V → ℝ,
      lam * ∑ i : V, ω i * (δ i) ^ 2 ≤ dotProduct δ ((graphLaplacian Qmat + Matrix.diagonal bvec).mulVec δ) := by
    let S : Set (V → ℝ) := {δ | ∑ i : V, ω i * (δ i) ^ 2 = 1}
    obtain ⟨i₀⟩ := (inferInstance : Nonempty V)
    have hSne : S.Nonempty := ⟨Pi.single i₀ (1 / Real.sqrt (ω i₀)), by
      simp [S, Pi.single_apply, div_pow, Real.sq_sqrt (le_of_lt (hω i₀)), mul_inv_cancel₀ (ne_of_gt (hω i₀))]⟩
    have hScl : IsClosed S := isClosed_eq (continuous_sum_univ _ fun i _ => continuous_const.mul ((continuous_apply i).pow 2)) continuous_const
    set ωm := Finset.univ.inf' Finset.univ_nonempty ω
    have hωm : 0 < ωm := by
      obtain ⟨im, _, him⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty ω
      change 0 < Finset.univ.inf' Finset.univ_nonempty ω
      rw [him]; exact hω im
    have hSbdd : S ⊆ Metric.closedBall 0 (1 / Real.sqrt ωm) := fun δ hδ => by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      rw [Real.norm_eq_abs]
      have h1 : ωm * (δ i) ^ 2 ≤ 1 :=
        (mul_le_mul_of_nonneg_right (Finset.inf'_le ω (Finset.mem_univ i)) (sq_nonneg _)).trans
          ((Finset.single_le_sum (fun k _ => mul_nonneg (le_of_lt (hω k)) (sq_nonneg _)) (Finset.mem_univ i)).trans_eq hδ)
      have hsq : (δ i) ^ 2 ≤ (1 / Real.sqrt ωm) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hωm)]
        exact (le_div_iff₀ hωm).mpr (by linarith)
      nlinarith [sq_abs (δ i), abs_nonneg (δ i), show (0 : ℝ) ≤ 1 / Real.sqrt ωm by positivity]
    have hSc : IsCompact S := (isCompact_closedBall 0 _).of_isClosed_subset hScl hSbdd
    have hqc : Continuous (fun δ : V → ℝ => dotProduct δ ((graphLaplacian Qmat + Matrix.diagonal bvec).mulVec δ)) :=
      continuous_sum_univ _ fun i _ => (continuous_apply i).mul
        (continuous_sum_univ _ fun j _ => continuous_const.mul (continuous_apply j))
    obtain ⟨δ₁, hδ₁, hmin⟩ := hSc.exists_isMinOn hSne hqc.continuousOn
    have hδ₁_ne : δ₁ ≠ 0 := fun h => by simp [S, h] at hδ₁
    have hpos : 0 < dotProduct δ₁ ((graphLaplacian Qmat + Matrix.diagonal bvec).mulVec δ₁) := by
      simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hδ₁_ne
    refine ⟨dotProduct δ₁ ((graphLaplacian Qmat + Matrix.diagonal bvec).mulVec δ₁), hpos, fun δ => ?_⟩
    by_cases h0 : ∑ i : V, ω i * (δ i) ^ 2 = 0
    · rw [h0, mul_zero]
      by_cases hdz : δ = 0
      · subst hdz; simp
      · exact le_of_lt (by simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hdz)
    · have hp : 0 < ∑ i : V, ω i * (δ i) ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hω i)) (sq_nonneg _)) (Ne.symm h0)
      set r := Real.sqrt (∑ i : V, ω i * (δ i) ^ 2)
      have hr : 0 < r := Real.sqrt_pos.mpr hp
      let δn : V → ℝ := fun i => δ i / r
      have hδn : δn ∈ S := by
        change ∑ i : V, ω i * (δ i / r) ^ 2 = 1
        calc ∑ i : V, ω i * (δ i / r) ^ 2 = (∑ i : V, ω i * (δ i) ^ 2) / r ^ 2 := by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = 1 := by rw [Real.sq_sqrt (le_of_lt hp), div_self (ne_of_gt hp)]
      have hsc : dotProduct δ ((graphLaplacian Qmat + Matrix.diagonal bvec).mulVec δ) =
          r ^ 2 * dotProduct δn ((graphLaplacian Qmat + Matrix.diagonal bvec).mulVec δn) := by
        have heq : δ = r • δn := by ext i; simp [δn, mul_div_cancel₀ _ (ne_of_gt hr)]
        conv_lhs => rw [heq]
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
      rw [hsc, Real.sq_sqrt (le_of_lt hp)]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left (hmin hδn) (le_of_lt hp)
  obtain ⟨lam, hlam_pos, hlam_ineq⟩ := hlam_ex
  let K4 := (1 / W) *
    (Finset.univ : Finset E).inf' Finset.univ_nonempty (fun e => (B ^ 2) ^ ((1 + eα e) / (1 + α₀) - 1)) *
    (Finset.univ : Finset E).inf' Finset.univ_nonempty (fun e => if 0 < ew e then eq_ e else W)
  have hK4_pos : 0 < K4 := by
    have h := (edge_power_lower_bound (Finset.univ : Finset E) ew eα (fun _ => 0) α₀ B hew_nn heα_pos heα_le hα0_lt hB (fun _ _ => by simp [le_of_lt hB])).2 hW_pos Finset.univ_nonempty
    exact h.1
  let V4 : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ∑ i : V, ω i * (x t i - κ) ^ 2
  let d4 : ℝ → ℝ := fun t => -(1 / 2 : ℝ) * (∑ i : V, ∑ j : V, ω i * A i j * |x t j - x t i| ^ (1 + α i j) +
    2 * ∑ i : V, ∑ k : ι, ω i * P i k * |κ - x t i| ^ (1 + β i k))
  have hV4_d : ∀ t : ℝ, t₀ ≤ t → HasDerivWithinAt V4 (d4 t) (Set.Ici t) t := by
    intro t ht
    have hd := HasDerivWithinAt.const_mul (1 / 2 : ℝ) (HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht)).sub_const κ).pow 2).const_mul (ω i))
    refine (hd.congr (fun _ _ => rfl) rfl).congr_deriv ?_
    have h1 : ∑ i : V, ω i * (2 * (x t i - κ) ^ 1 * ∑ j ∈ Finset.univ.erase i, A i j * sigPow (α i j) (x t j - x t i)) =
        -∑ i : V, ∑ j : V, ω i * A i j * |x t j - x t i| ^ (1 + α i j) := by
      have heq : ∑ i : V, ω i * (2 * (x t i - κ) ^ 1 * ∑ j ∈ Finset.univ.erase i, A i j * sigPow (α i j) (x t j - x t i)) =
          2 * ∑ i : V, ∑ j : V, (ω i * A i j) * (x t i - κ) * sigPow (α i j) ((x t j - κ) - (x t i - κ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_one, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [sub_self, sigPow_zero, mul_zero, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [show (x t j - κ) - (x t i - κ) = x t j - x t i by ring]; ring
      have hsym_eq := symm_sigPow_sum_eq (fun i j => ω i * A i j) α (fun i => x t i - κ)
        (fun i j => mul_nonneg (le_of_lt (hω i)) (hA i j)) hdb
        (fun i j hij hw => hα_symm i j hij ((mul_pos_iff_of_pos_left (hω i)).mp hw))
        (fun i j => (hα i j).1)
      rw [heq, hsym_eq]
      have hc : ∑ i : V, ∑ j : V, ω i * A i j * |(x t j - κ) - (x t i - κ)| ^ (1 + α i j) =
          ∑ i : V, ∑ j : V, ω i * A i j * |x t j - x t i| ^ (1 + α i j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [show (x t j - κ) - (x t i - κ) = x t j - x t i by ring]
      rw [hc]; ring
    have h2 : ∑ i : V, ω i * (2 * (x t i - κ) ^ 1 * ∑ k : ι, P i k * sigPow (β i k) (κ - x t i)) =
        -2 * ∑ i : V, ∑ k : ι, ω i * P i k * |κ - x t i| ^ (1 + β i k) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_one, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hm := sigPow_mul_self (hβ i k).1 (r := κ - x t i)
      have h1 := congrArg (fun z => -2 * (ω i * P i k * z)) hm
      linarith
    have hsp : ∑ i : V, ω i * (2 * (x t i - κ) ^ 1 * (∑ j ∈ Finset.univ.erase i, A i j * sigPow (α i j) (x t j - x t i) +
        ∑ k : ι, P i k * sigPow (β i k) (κ - x t i))) =
        ∑ i : V, ω i * (2 * (x t i - κ) ^ 1 * ∑ j ∈ Finset.univ.erase i, A i j * sigPow (α i j) (x t j - x t i)) +
        ∑ i : V, ω i * (2 * (x t i - κ) ^ 1 * ∑ k : ι, P i k * sigPow (β i k) (κ - x t i)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    change (1 / 2 : ℝ) * (∑ i : V, ω i * (2 * (x t i - κ) ^ 1 * (∑ j ∈ Finset.univ.erase i, A i j * sigPow (α i j) (x t j - x t i) +
      ∑ k : ι, P i k * sigPow (β i k) (κ - x t i)))) = d4 t
    rw [hsp, h1, h2]; dsimp only [d4]; ring
  set K := (1 / 2 : ℝ) * (4 * K4 * lam) ^ p
  have hK_pos : 0 < K := by positivity
  have hV4_c : ContinuousOn V4 (Set.Ici t₀) :=
    continuousOn_const.mul (continuousOn_sum_univ Finset.univ fun i _ =>
      continuousOn_const.mul ((((continuous_apply i).comp_continuousOn hcont).sub continuousOn_const).pow 2))
  obtain ⟨tStar, htStar, hzero⟩ := finite_time_lyapunov_shift V4 d4 t₀ K p hK_pos hp0 hp1
    (fun t _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hω i)) (sq_nonneg _)))
    hV4_c hV4_d
    (fun t ht => by
      let ed : E → ℝ := fun e => match e with
        | Sum.inl (i, j) => x t j - x t i
        | Sum.inr (i, k) => κ - x t i
      have hed_b : ∀ e ∈ (Finset.univ : Finset E), |ed e| ≤ B := fun e _ => by
        cases e with
        | inl q =>
          have hi := hbound_side t ht q.1; have hj := hbound_side t ht q.2
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        | inr q =>
          have hi := hbound_side t ht q.1
          have h1 : m₀ ≤ κ := min_le_left _ _; have h2 : κ ≤ M₀ := le_max_left _ _
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hstep1 := (pow_sum_ineq (Finset.univ : Finset E)
        (fun e => eq_ e * ((ed e) ^ 2) ^ ((1 + eα e) / (1 + α₀))) p
        (fun e he => mul_nonneg (Real.rpow_nonneg (hew_nn e he) _) (Real.rpow_nonneg (sq_nonneg _) _))
        hp0 (le_of_lt hp1)).1
      have hpow_eq : ∑ e : E, (eq_ e * ((ed e) ^ 2) ^ ((1 + eα e) / (1 + α₀))) ^ p =
          ∑ i : V, ∑ j : V, ω i * A i j * |x t j - x t i| ^ (1 + α i j) +
          2 * ∑ i : V, ∑ k : ι, ω i * P i k * |κ - x t i| ^ (1 + β i k) := by
        rw [Fintype.sum_sum_type, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type', Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun e _ => ?_
          simp only [eq_, ew, eα, ed, p]
          rw [Real.mul_rpow (Real.rpow_nonneg (mul_nonneg (le_of_lt (hω e.1)) (hA e.1 e.2)) _) (Real.rpow_nonneg (sq_nonneg _) _)]
          rw [← Real.rpow_mul (mul_nonneg (le_of_lt (hω e.1)) (hA e.1 e.2)), show 2 / (1 + α₀) * ((1 + α₀) / 2) = 1 by field_simp [hα0p], Real.rpow_one]
          rw [← sq_abs (x t e.2 - x t e.1), ← Real.rpow_natCast |x t e.2 - x t e.1| 2,
            ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
          congr 2; push_cast; field_simp [hα0p]
        · refine Finset.sum_congr rfl fun e _ => ?_
          simp only [eq_, ew, eα, ed, p]
          have hnn : 0 ≤ 2 * (ω e.1 * P e.1 e.2) := by have := hω e.1; have := hP e.1 e.2; positivity
          rw [Real.mul_rpow (Real.rpow_nonneg hnn _) (Real.rpow_nonneg (sq_nonneg _) _)]
          rw [← Real.rpow_mul hnn, show 2 / (1 + α₀) * ((1 + α₀) / 2) = 1 by field_simp [hα0p], Real.rpow_one]
          rw [← sq_abs (κ - x t e.1), ← Real.rpow_natCast |κ - x t e.1| 2,
            ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
          have : (2 : ℕ) * ((1 + β e.1 e.2) / (1 + α₀)) * ((1 + α₀) / 2) = 1 + β e.1 e.2 := by push_cast; field_simp [hα0p]
          rw [this]; ring
      have hK4_le := (edge_power_lower_bound (Finset.univ : Finset E) ew eα ed α₀ B hew_nn heα_pos heα_le hα0_lt hB hed_b).2 hW_pos Finset.univ_nonempty |>.2
      have h2p : (1 : ℝ) ≤ 2 ^ (2 / (1 + α₀)) := Real.one_le_rpow (by norm_num) (by positivity)
      have hquad_le : 2 * dotProduct (fun i => x t i - κ) ((graphLaplacian Qmat + Matrix.diagonal bvec).mulVec (fun i => x t i - κ)) ≤
          ∑ e : E, eq_ e * (ed e) ^ 2 := by
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type' (fun i j => eq_ (Sum.inl (i, j)) * (ed (Sum.inl (i, j))) ^ 2),
          Fintype.sum_prod_type' (fun i k => eq_ (Sum.inr (i, k)) * (ed (Sum.inr (i, k))) ^ 2)]
        simp only [Matrix.add_mulVec, dotProduct_add, graphLaplacian_quad_symm hQ_symm, Matrix.mulVec_diagonal]
        have h1 : ∑ i : V, ∑ j : V, Qmat i j * ((x t j - κ) - (x t i - κ)) ^ 2 =
            ∑ i : V, ∑ j : V, eq_ (Sum.inl (i, j)) * (ed (Sum.inl (i, j))) ^ 2 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            simp only [Qmat, Matrix.of_apply, eq_, ew, ed]; rw [show (x t j - κ) - (x t i - κ) = x t j - x t i by ring]
        have h2 : 2 * ∑ i : V, (x t i - κ) * (bvec i * (x t i - κ)) ≤
            ∑ i : V, ∑ k : ι, eq_ (Sum.inr (i, k)) * (ed (Sum.inr (i, k))) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
          simp only [bvec, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          simp only [eq_, ew, ed]
          rw [Real.mul_rpow (by norm_num) (mul_nonneg (le_of_lt (hω i)) (hP i k))]
          have hsq : (κ - x t i) ^ 2 = (x t i - κ) * (x t i - κ) := by ring
          rw [hsq]
          have hterm_nn : 0 ≤ (ω i * P i k) ^ (2 / (1 + α₀)) * ((x t i - κ) * (x t i - κ)) :=
            mul_nonneg (Real.rpow_nonneg (mul_nonneg (le_of_lt (hω i)) (hP i k)) _) (mul_self_nonneg _)
          have hle2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 / (1 + α₀)) := by
            have : (1 : ℝ) ≤ 2 / (1 + α₀) := (one_le_div (by linarith)).mpr (by linarith)
            simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) this
          calc 2 * ((x t i - κ) * ((ω i * P i k) ^ (2 / (1 + α₀)) * (x t i - κ)))
              = 2 * ((ω i * P i k) ^ (2 / (1 + α₀)) * ((x t i - κ) * (x t i - κ))) := by ring
            _ ≤ (2 : ℝ) ^ (2 / (1 + α₀)) * ((ω i * P i k) ^ (2 / (1 + α₀)) * ((x t i - κ) * (x t i - κ))) :=
                mul_le_mul_of_nonneg_right hle2 hterm_nn
            _ = _ := by ring
        rw [h1]
        have hdiag_eq : (fun i => x t i - κ) ⬝ᵥ (Matrix.diagonal bvec).mulVec (fun i => x t i - κ) =
            ∑ i : V, ∑ k : ι, (x t i - κ) * ((ω i * P i k) ^ (2 / (1 + α₀)) * (x t i - κ)) := by
          simp only [dotProduct, Matrix.mulVec_diagonal, bvec, Finset.sum_mul, Finset.mul_sum]
        rw [hdiag_eq]
        have h2' : 2 * ∑ i : V, ∑ k : ι, (x t i - κ) * ((ω i * P i k) ^ (2 / (1 + α₀)) * (x t i - κ)) ≤
            ∑ i : V, ∑ k : ι, eq_ (Sum.inr (i, k)) * (ed (Sum.inr (i, k))) ^ 2 := by
          calc 2 * ∑ i : V, ∑ k : ι, (x t i - κ) * ((ω i * P i k) ^ (2 / (1 + α₀)) * (x t i - κ))
              = ∑ i : V, ∑ k : ι, 2 * ((x t i - κ) * ((ω i * P i k) ^ (2 / (1 + α₀)) * (x t i - κ))) := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
            _ ≤ _ := by simpa only [bvec, Finset.sum_mul, Finset.mul_sum] using h2
        linarith [h2']
      have hlam_x := hlam_ineq (fun i => x t i - κ)
      have hcomb : 4 * K4 * lam * V4 t ≤ ∑ e : E, eq_ e * ((ed e) ^ 2) ^ ((1 + eα e) / (1 + α₀)) := by
        calc 4 * K4 * lam * V4 t = K4 * (2 * (lam * ∑ i : V, ω i * (x t i - κ) ^ 2)) := by dsimp only [V4]; ring
          _ ≤ K4 * (2 * dotProduct (fun i => x t i - κ) ((graphLaplacian Qmat + Matrix.diagonal bvec).mulVec (fun i => x t i - κ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlam_x (by norm_num)) (le_of_lt hK4_pos)
          _ ≤ K4 * ∑ e : E, eq_ e * (ed e) ^ 2 := mul_le_mul_of_nonneg_left hquad_le (le_of_lt hK4_pos)
          _ ≤ _ := hK4_le
      have hV4_nn : 0 ≤ V4 t := mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hω i)) (sq_nonneg _))
      have hpow := Real.rpow_le_rpow (mul_nonneg (by positivity) hV4_nn) hcomb (le_of_lt hp0)
      rw [Real.mul_rpow (by positivity) hV4_nn] at hpow
      dsimp only [d4, K]; linarith)
  refine ⟨tStar, htStar, fun t ht i => ?_⟩
  have hsum0 : ∑ k : V, ω k * (x t k - κ) ^ 2 = 0 := by
    have hz : (1 / 2 : ℝ) * ∑ k : V, ω k * (x t k - κ) ^ 2 = 0 := hzero t ht
    linarith
  have hti := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (le_of_lt (hω k)) (sq_nonneg _)).mp
    hsum0 i (Finset.mem_univ i)
  linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hti).resolve_left (ne_of_gt (hω i)))]

theorem prove_claim_12 : claim_12 := by
  intro n hn A α hA _ hSC ⟨ω, hω, hdb⟩ hα hα_symm x₀
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcont := continuous_protocol2 A hα
  refine ⟨peano_global_of_apriori_bound (protocol2 A α) hcont x₀ ‖x₀‖ le_rfl
    (fun x T hT hc hi => norm_le_init_of_integral_eq hn _ hcont (protocol2_max_nonpos hA) (protocol2_min_nonneg hA) x₀ T hT x hc hi), ?_⟩
  intro x hx _
  obtain ⟨tStar, htStar, hzero⟩ := protocol2_step1_db hA hSC hω hdb hα hα_symm x 0 hx.1 (isODESol_right_deriv hx)
  set κ := (∑ i : Fin n, ω i * x 0 i) / (∑ i : Fin n, ω i)
  refine ⟨fun j k => tendsto_const_nhds.congr' ?_, tStar, htStar, κ, hzero⟩
  filter_upwards [Filter.eventually_ge_atTop tStar] with t ht
  simp [hzero t ht j, hzero t ht k]

theorem prove_claim_10 : claim_10 := by
  intro n hn A α hA _ hc hα hα_symm x₀
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcont := continuous_protocol2 A hα
  have hdb : ∀ i j : Fin n, (1 : ℝ) * A i j = (1 : ℝ) * A j i := fun i j => by
    have := congrArg (fun M => M i j) hc.1; simpa [Matrix.transpose_apply] using this.symm
  refine ⟨peano_global_of_apriori_bound (protocol2 A α) hcont x₀ ‖x₀‖ le_rfl
    (fun x T hT hc hi => norm_le_init_of_integral_eq hn _ hcont (protocol2_max_nonpos hA) (protocol2_min_nonneg hA) x₀ T hT x hc hi), ?_⟩
  intro x hx hx0
  obtain ⟨tStar, htStar, hzero⟩ := protocol2_step1_db hA hc.2 (fun _ => one_pos) hdb hα hα_symm x 0 hx.1 (isODESol_right_deriv hx)
  have hκ : (∑ i : Fin n, (1 : ℝ) * x 0 i) / (∑ _i : Fin n, (1 : ℝ)) = (∑ i : Fin n, x₀ i) / (n : ℝ) := by
    simp [hx0, Finset.sum_const, nsmul_eq_mul]
  rw [hκ] at hzero
  refine ⟨fun j k => tendsto_const_nhds.congr' ?_, tStar, htStar, hzero⟩
  filter_upwards [Filter.eventually_ge_atTop tStar] with t ht
  simp [hzero t ht j, hzero t ht k]

/-- Unique leader has zero incoming edges and at least one outgoing edge to a follower. -/
lemma unique_leader_props {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} {r : Fin n}
    (hA : isNonnegMat A) (hd : hasZeroDiag A)
    (hr : isSpanningRoot A r) (huniq : ∀ j : Fin n, isSpanningRoot A j → j = r) :
    (∀ j : Fin n, A r j = 0) ∧ ∃ i : Fin n, i ≠ r ∧ 0 < A i r := by
  constructor
  · intro j
    by_contra hne0
    have hpos : 0 < A r j := lt_of_le_of_ne (hA r j) (Ne.symm hne0)
    have hjr : j ≠ r := fun h => hne0 (by rw [h]; exact hd r)
    have hj_root : isSpanningRoot A j := fun w => Relation.ReflTransGen.head hpos (hr w)
    exact hjr (huniq j hj_root)
  · obtain ⟨v, hv⟩ : ∃ v : Fin n, v ≠ r := by
      have : 1 < Fintype.card (Fin n) := by simp; omega
      obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card this
      by_cases ha : a = r; exact ⟨b, ha ▸ hab.symm⟩; exact ⟨a, ha⟩
    have hpath : hasPath A r v := hr v
    have hfirst : ∀ w : Fin n, hasPath A r w → w ≠ r → ∃ i : Fin n, i ≠ r ∧ 0 < A i r := by
      intro w hp
      induction hp with
      | refl => intro h; exact (h rfl).elim
      | @tail c d hrc hcd ih =>
        intro hd_ne
        by_cases hc : c = r
        · subst hc; exact ⟨d, hd_ne, hcd⟩
        · exact ih hc
    exact hfirst v hpath hv

theorem prove_claim_13 : claim_13 := by
  intro n hn A α r hA hd hr huniq hSC ⟨ω, hω, hdb⟩ hα hα_symm x₀
  have hn0 : 0 < n := by omega
  have hcont := continuous_protocol2 A hα
  refine ⟨peano_global_of_apriori_bound (protocol2 A α) hcont x₀ ‖x₀‖ le_rfl
    (fun x T hT hc hi => norm_le_init_of_integral_eq hn0 _ hcont (protocol2_max_nonpos hA) (protocol2_min_nonneg hA) x₀ T hT x hc hi), ?_⟩
  intro x hx _
  obtain ⟨hr_zero, i_out, hi_ne, hi_pos⟩ := unique_leader_props hn hA hd hr huniq
  have hxr_const : ∀ t : ℝ, 0 ≤ t → x t r = x 0 r :=
    constant_of_hasDerivWithinAt_zero
      (fun t ht => (continuous_apply r).continuousAt.comp_continuousWithinAt (hx.1 t ht))
      (fun t ht => by
        have hd_r := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) r).hasFDerivAt.comp_hasDerivWithinAt t (isODESol_right_deriv hx t ht)
        have h0 : protocol2 A α (x t) r = 0 := Finset.sum_eq_zero fun j _ => by simp [hr_zero j]
        exact (hd_r.congr (fun _ _ => rfl) rfl).congr_deriv h0)
  let F := {k : Fin n // k ≠ r}
  haveI : Nonempty F := ⟨⟨i_out, hi_ne⟩⟩
  let AF : Matrix F F ℝ := fun a b => A a.1 b.1
  let PF : F → Unit → ℝ := fun a _ => A a.1 r
  let βF : F → Unit → ℝ := fun a _ => α a.1 r
  have hxd : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun s (a : F) => x s a.1)
      (fun a => ∑ b ∈ Finset.univ.erase a, AF a b * sigPow (α a.1 b.1) (x t b.1 - x t a.1) +
        ∑ _k : Unit, PF a _k * sigPow (βF a _k) (x 0 r - x t a.1)) (Set.Ici t) t := by
    intro t ht
    refine hasDerivWithinAt_pi.mpr fun a => ?_
    have hda := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a.1).hasFDerivAt.comp_hasDerivWithinAt t (isODESol_right_deriv hx t ht)
    refine (hda.congr (fun _ _ => rfl) rfl).congr_deriv ?_
    change (∑ j ∈ Finset.univ.erase a.1, A a.1 j * sigPow (α a.1 j) (x t j - x t a.1)) =
      ∑ b ∈ Finset.univ.erase a, AF a b * sigPow (α a.1 b.1) (x t b.1 - x t a.1) +
      ∑ _k : Unit, PF a _k * sigPow (βF a _k) (x 0 r - x t a.1)
    rw [Fintype.sum_unique]
    have hr_mem : r ∈ Finset.univ.erase a.1 := Finset.mem_erase.mpr ⟨Ne.symm a.2, Finset.mem_univ r⟩
    rw [← Finset.add_sum_erase _ _ hr_mem, hxr_const t ht, add_comm]
    congr 1
    exact (Finset.sum_nbij (fun b : F => b.1)
      (fun b hb => Finset.mem_erase.mpr ⟨b.2, Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hb) (Subtype.ext h), Finset.mem_univ _⟩⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun j hj =>
        have hjr : j ≠ r := Finset.ne_of_mem_erase hj
        have hja : j ≠ a.1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
        ⟨⟨j, hjr⟩, Finset.mem_erase.mpr ⟨fun h => hja (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ => rfl)).symm
  obtain ⟨tStar, htStar, hzero⟩ := protocol2_step2_db_pinned
    (fun a b => hA a.1 b.1) hSC hω hdb
    (fun a b => hα a.1 b.1)
    (fun a b hab ha => hα_symm a.1 b.1 (fun h => hab (Subtype.ext h)) ha (by
      have hba : ω b * A b.1 a.1 = ω a * A a.1 b.1 := hdb b a
      exact (mul_pos_iff_of_pos_left (hω b)).mp (hba.symm ▸ mul_pos (hω a) ha)))
    (fun a _ => hA a.1 r) ⟨⟨i_out, hi_ne⟩, (), hi_pos⟩
    (fun a _ => hα a.1 r)
    (fun s (a : F) => x s a.1) 0
    (continuousOn_pi.mpr fun a => fun s hs => (continuous_apply a.1).continuousAt.comp_continuousWithinAt (hx.1 s hs))
    hxd
  have hall : ∀ t : ℝ, tStar ≤ t → ∀ j : Fin n, x t j = x 0 r := fun t ht j => by
    by_cases hj : j = r
    · rw [hj]; exact hxr_const t (le_trans htStar ht)
    · exact hzero t ht ⟨j, hj⟩
  refine ⟨fun j k => tendsto_const_nhds.congr' ?_, tStar, htStar, x 0 r, hall⟩
  filter_upwards [Filter.eventually_ge_atTop tStar] with t ht
  simp [hall t ht j, hall t ht k]

theorem prove_claim_11 : claim_11 := by
  intro n hn A α r hA hd hr huniq hc hα hα_symm x₀
  have hdb : isDetailBalanced (fun (i j : {k : Fin n // k ≠ r}) => A i.1 j.1) :=
    ⟨fun _ => 1, fun _ => one_pos, fun i j => by
      show 1 * A i.1 j.1 = 1 * A j.1 i.1
      rw [one_mul, one_mul]
      exact (congrFun (congrFun hc.1 i) j).symm⟩
  obtain ⟨hex, hconv⟩ := prove_claim_13 n hn A α r hA hd hr huniq hc.2 hdb hα hα_symm x₀
  refine ⟨hex, fun x hx hx0 => ?_⟩
  obtain ⟨htend, tStar, htStar, κ, hκ⟩ := hconv x hx hx0
  have hr_const : x tStar r = x₀ r := by
    rw [← hx0]
    exact constant_of_hasDerivWithinAt_zero
      (fun t ht => (continuous_apply r).continuousAt.comp_continuousWithinAt (hx.1 t ht))
      (fun t ht => by
        have hd_r := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) r).hasFDerivAt.comp_hasDerivWithinAt t (isODESol_right_deriv hx t ht)
        have h0 : protocol2 A α (x t) r = 0 := Finset.sum_eq_zero fun j _ => by
          simp [(unique_leader_props hn hA hd hr huniq).1 j]
        exact (hd_r.congr (fun _ _ => rfl) rfl).congr_deriv h0) tStar htStar
  have hκ_eq : κ = x₀ r := by rw [← hκ tStar le_rfl r, hr_const]
  exact ⟨htend, tStar, htStar, fun t ht j => (hκ t ht j).trans hκ_eq⟩

private lemma claim14_step1 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {α : Fin n → Fin n → ℝ}
    (hA : isNonnegMat A)
    (hdb_scc : ∀ u : Fin n, isDetailBalanced (fun (i j : {v : Fin n // sameSCC A u v}) => A i.1 j.1))
    (hα : ∀ i j : Fin n, 0 < α i j ∧ α i j < 1)
    (hα_symm : ∀ i j : Fin n, i ≠ j → 0 < A i j → 0 < A j i → α i j = α j i)
    {x : ℝ → Fin n → ℝ} (hx : isODESol (protocol2 A α) x)
    (C₀ : Finset (Fin n)) (hC₀_ne : C₀.Nonempty)
    (hC₀_cl : ∀ i ∈ C₀, ∀ j : Fin n, 0 < A i j → j ∈ C₀)
    (hC₀_sc : ∀ (u v : C₀), u ≠ v → hasPath (fun (a b : C₀) => A a.1 b.1) u v) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∃ κ : ℝ, ∀ t : ℝ, t₀ ≤ t → ∀ i ∈ C₀, x t i = κ := by
  obtain ⟨u, hu⟩ := hC₀_ne
  haveI : Nonempty C₀ := ⟨⟨u, hu⟩⟩
  have hC₀_eq : ∀ v : Fin n, v ∈ C₀ ↔ sameSCC A u v := by
    intro v; constructor
    · intro hv
      by_cases huv : u = v; subst huv; exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      have hlift : ∀ (p q : C₀), hasPath (fun (a b : C₀) => A a.1 b.1) p q → hasPath A p.1 q.1 := by
        intro p q hp
        induction hp with
        | refl => exact Relation.ReflTransGen.refl
        | @tail b c _ hbc ih => exact ih.tail hbc
      have h1 : hasPath A u v := hlift ⟨u, hu⟩ ⟨v, hv⟩ (hC₀_sc ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)))
      have h2 : hasPath A v u := hlift ⟨v, hv⟩ ⟨u, hu⟩ (hC₀_sc ⟨v, hv⟩ ⟨u, hu⟩ (fun h => huv (congrArg Subtype.val h).symm))
      exact ⟨h1, h2⟩
    · rintro ⟨_, hvu⟩
      have hback : ∀ a b : Fin n, hasPath A a b → b ∈ C₀ → a ∈ C₀ := fun a b hab => by
        induction hab with | refl => exact id | @tail c d _ hcd ih => intro hd; exact ih (hC₀_cl d hd c hcd)
      exact hback v u hvu hu
  obtain ⟨ω₀, hω₀, hdb₀⟩ := hdb_scc u
  let ω : C₀ → ℝ := fun a => ω₀ ⟨a.1, (hC₀_eq a.1).mp a.2⟩
  have hdbC : ∀ a b : C₀, ω a * A a.1 b.1 = ω b * A b.1 a.1 := fun a b =>
    hdb₀ ⟨a.1, (hC₀_eq a.1).mp a.2⟩ ⟨b.1, (hC₀_eq b.1).mp b.2⟩
  have hxd : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun s (a : C₀) => x s a.1)
      (fun a => ∑ b ∈ Finset.univ.erase a, A a.1 b.1 * sigPow (α a.1 b.1) (x t b.1 - x t a.1)) (Set.Ici t) t := by
    intro t ht
    refine hasDerivWithinAt_pi.mpr fun a => ?_
    have hd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a.1).hasFDerivAt.comp_hasDerivWithinAt t (isODESol_right_deriv hx t ht)
    refine (hd.congr (fun _ _ => rfl) rfl).congr_deriv ?_
    change (∑ j ∈ Finset.univ.erase a.1, A a.1 j * sigPow (α a.1 j) (x t j - x t a.1)) = _
    have h1 : ∑ j ∈ Finset.univ.erase a.1, A a.1 j * sigPow (α a.1 j) (x t j - x t a.1) =
        ∑ j ∈ C₀.erase a.1, A a.1 j * sigPow (α a.1 j) (x t j - x t a.1) := by
      symm; refine Finset.sum_subset (Finset.erase_subset_erase _ (Finset.subset_univ _)) fun j hj hnot => ?_
      by_cases haj : A a.1 j = 0; simp [haj]
      exfalso; exact hnot (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hj, hC₀_cl a.1 a.2 j (lt_of_le_of_ne (hA a.1 j) (Ne.symm haj))⟩)
    rw [h1]
    exact (Finset.sum_nbij (fun b : C₀ => b.1)
      (fun b hb => Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hb) (Subtype.ext h), b.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun j hj => ⟨⟨j, Finset.mem_of_mem_erase hj⟩,
        Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hj) (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ => rfl)).symm
  obtain ⟨tStar, htStar, hzero⟩ := protocol2_step1_db (A := fun (a b : C₀) => A a.1 b.1)
    (fun a b => hA a.1 b.1) hC₀_sc
    (fun a => hω₀ ⟨a.1, (hC₀_eq a.1).mp a.2⟩) hdbC
    (fun a b => hα a.1 b.1)
    (fun a b hab ha => hα_symm a.1 b.1 (fun h => hab (Subtype.ext h)) ha (by
      have hba := hdbC b a
      exact (mul_pos_iff_of_pos_left (hω₀ ⟨b.1, (hC₀_eq b.1).mp b.2⟩)).mp
        (hba.symm ▸ mul_pos (hω₀ ⟨a.1, (hC₀_eq a.1).mp a.2⟩) ha)))
    (fun s (a : C₀) => x s a.1) 0
    (continuousOn_pi.mpr fun a => (continuous_apply a.1).comp_continuousOn hx.1)
    hxd
  exact ⟨tStar, htStar, _, fun t ht i hi => hzero t ht ⟨i, hi⟩⟩

private lemma claim14_step2_deriv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {α : Fin n → Fin n → ℝ}
    (hA : isNonnegMat A) {x : ℝ → Fin n → ℝ} (hx : isODESol (protocol2 A α) x)
    (C S : Finset (Fin n)) (tC κ : ℝ) (htC : 0 ≤ tC) (hdisj : Disjoint C S)
    (hS_in : ∀ i ∈ S, ∀ j : Fin n, 0 < A i j → j ∈ C ∨ j ∈ S)
    (hvalC : ∀ t : ℝ, tC ≤ t → ∀ j ∈ C, x t j = κ) :
    ∀ t : ℝ, tC ≤ t → HasDerivWithinAt (fun s (a : S) => x s a.1)
      (fun a => ∑ b ∈ Finset.univ.erase a, A a.1 b.1 * sigPow (α a.1 b.1) (x t b.1 - x t a.1) +
        ∑ j : C, A a.1 j.1 * sigPow (α a.1 j.1) (κ - x t a.1)) (Set.Ici t) t := by
  intro t ht
  refine hasDerivWithinAt_pi.mpr fun a => ?_
  have hd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a.1).hasFDerivAt.comp_hasDerivWithinAt t (isODESol_right_deriv hx t (le_trans htC ht))
  refine (hd.congr (fun _ _ => rfl) rfl).congr_deriv ?_
  have hsplit : ∑ j ∈ Finset.univ.erase a.1, A a.1 j * sigPow (α a.1 j) (x t j - x t a.1) =
      ∑ j ∈ S.erase a.1, A a.1 j * sigPow (α a.1 j) (x t j - x t a.1) +
      ∑ j ∈ C, A a.1 j * sigPow (α a.1 j) (x t j - x t a.1) := by
    have hunion : Disjoint (S.erase a.1) C := hdisj.symm.mono_left (Finset.erase_subset _ _)
    rw [← Finset.sum_union hunion]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro j hj; rcases Finset.mem_union.mp hj with hjS | hjC
      · exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hjS, Finset.mem_univ _⟩
      · exact Finset.mem_erase.mpr ⟨fun h => (Finset.disjoint_left.mp hdisj hjC) (h ▸ a.2), Finset.mem_univ _⟩
    · intro j hj hnot
      by_cases haj : A a.1 j = 0; simp [haj]
      exfalso; rcases hS_in a.1 a.2 j (lt_of_le_of_ne (hA a.1 j) (Ne.symm haj)) with hjC | hjS
      · exact hnot (Finset.mem_union_right _ hjC)
      · exact hnot (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hj, hjS⟩))
  change (∑ j ∈ Finset.univ.erase a.1, A a.1 j * sigPow (α a.1 j) (x t j - x t a.1)) =
    ∑ b ∈ Finset.univ.erase a, A a.1 b.1 * sigPow (α a.1 b.1) (x t b.1 - x t a.1) +
    ∑ j : C, A a.1 j.1 * sigPow (α a.1 j.1) (κ - x t a.1)
  rw [hsplit]
  congr 1
  · exact (Finset.sum_nbij (fun b : S => b.1)
      (fun b hb => Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hb) (Subtype.ext h), b.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun j hj => ⟨⟨j, Finset.mem_of_mem_erase hj⟩,
        Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hj) (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ => rfl)).symm
  · exact (Finset.sum_nbij (fun j : C => j.1)
      (fun j _ => j.2) (fun _ _ _ _ h => Subtype.ext h)
      (fun j hj => ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ => by rw [hvalC t ht j.1 j.2])).symm

private lemma claim14_step2 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {α : Fin n → Fin n → ℝ}
    (hA : isNonnegMat A)
    (hdb_scc : ∀ u : Fin n, isDetailBalanced (fun (i j : {v : Fin n // sameSCC A u v}) => A i.1 j.1))
    (hα : ∀ i j : Fin n, 0 < α i j ∧ α i j < 1)
    (hα_symm : ∀ i j : Fin n, i ≠ j → 0 < A i j → 0 < A j i → α i j = α j i)
    {x : ℝ → Fin n → ℝ} (hx : isODESol (protocol2 A α) x)
    (C S : Finset (Fin n)) (tC κ : ℝ)
    (htC : 0 ≤ tC) (hS_ne : S.Nonempty) (hdisj : Disjoint C S)
    (hS_in : ∀ i ∈ S, ∀ j : Fin n, 0 < A i j → j ∈ C ∨ j ∈ S)
    (hS_edge : ∃ i ∈ S, ∃ j ∈ C, 0 < A i j)
    (hS_sc : ∀ (u v : S), u ≠ v → hasPath (fun (a b : S) => A a.1 b.1) u v)
    (hvalC : ∀ t : ℝ, tC ≤ t → ∀ j ∈ C, x t j = κ) :
    ∃ t₁ : ℝ, tC ≤ t₁ ∧ ∀ t : ℝ, t₁ ≤ t → ∀ i ∈ S, x t i = κ := by
  obtain ⟨u, hu⟩ := hS_ne
  haveI : Nonempty S := ⟨⟨u, hu⟩⟩
  have hS_sub : ∀ v : Fin n, v ∈ S → sameSCC A u v := fun v hv => by
    by_cases huv : u = v; subst huv; exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    have hlift : ∀ (p q : S), hasPath (fun (a b : S) => A a.1 b.1) p q → hasPath A p.1 q.1 := by
      intro p q hp
      induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih => exact ih.tail hbc
    have h1 : hasPath A u v := hlift ⟨u, hu⟩ ⟨v, hv⟩ (hS_sc ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)))
    have h2 : hasPath A v u := hlift ⟨v, hv⟩ ⟨u, hu⟩ (hS_sc ⟨v, hv⟩ ⟨u, hu⟩ (fun h => huv (congrArg Subtype.val h).symm))
    exact ⟨h1, h2⟩
  obtain ⟨ω₀, hω₀, hdb₀⟩ := hdb_scc u
  let ω : S → ℝ := fun a => ω₀ ⟨a.1, hS_sub a.1 a.2⟩
  have hdbS : ∀ a b : S, ω a * A a.1 b.1 = ω b * A b.1 a.1 := fun a b =>
    hdb₀ ⟨a.1, hS_sub a.1 a.2⟩ ⟨b.1, hS_sub b.1 b.2⟩
  let PS : S → C → ℝ := fun a j => A a.1 j.1
  let βS : S → C → ℝ := fun a j => α a.1 j.1
  have hP_pos : ∃ a : S, ∃ j : C, 0 < PS a j := by
    obtain ⟨i, hiS, j, hjC, hij⟩ := hS_edge
    exact ⟨⟨i, hiS⟩, ⟨j, hjC⟩, hij⟩
  have hxd := claim14_step2_deriv hA hx C S tC κ htC hdisj hS_in hvalC
  have hωS : ∀ a : S, 0 < ω a := fun a => hω₀ ⟨a.1, hS_sub a.1 a.2⟩
  have hαS_symm : ∀ a b : S, a ≠ b → 0 < A a.1 b.1 → α a.1 b.1 = α b.1 a.1 :=
    fun a b hab ha => hα_symm a.1 b.1 (fun h => hab (Subtype.ext h)) ha (by
      have hba := hdbS b a
      exact (mul_pos_iff_of_pos_left (hωS b)).mp (hba.symm ▸ mul_pos (hωS a) ha))
  have hxcS : ContinuousOn (fun s (a : S) => x s a.1) (Set.Ici tC) :=
    continuousOn_pi.mpr fun a => ((continuous_apply a.1).comp_continuousOn hx.1).mono (Set.Ici_subset_Ici.mpr htC)
  obtain ⟨t₁, ht₁, hzero⟩ := protocol2_step2_db_pinned
    (A := fun (a b : S) => A a.1 b.1) (ω := ω) (α := fun a b => α a.1 b.1)
    (P := PS) (β := βS) (κ := κ)
    (fun a b => hA a.1 b.1) hS_sc hωS hdbS (fun a b => hα a.1 b.1) hαS_symm
    (fun a j => hA a.1 j.1) hP_pos (fun a j => hα a.1 j.1)
    (fun s (a : S) => x s a.1) tC hxcS hxd
  exact ⟨t₁, ht₁, fun t ht i hi => hzero t ht ⟨i, hi⟩⟩

theorem prove_claim_14 : claim_14 := by
  intro n A α hA _ hT hdb_scc hα hα_symm x₀
  have hn : 0 < n := Fin.pos hT.choose
  have hcont := continuous_protocol2 A hα
  refine ⟨peano_global_of_apriori_bound (protocol2 A α) hcont x₀ ‖x₀‖ le_rfl
    (fun x T hT hc hi => norm_le_init_of_integral_eq hn _ hcont (protocol2_max_nonpos hA) (protocol2_min_nonneg hA) x₀ T hT x hc hi), ?_⟩
  intro x hx _
  obtain ⟨tStar, htStar, κ, hκ⟩ := scc_topological_consensus hA hT x
    (claim14_step1 hA hdb_scc hα hα_symm hx)
    (claim14_step2 hA hdb_scc hα hα_symm hx)
  refine ⟨fun j k => tendsto_const_nhds.congr' ?_, tStar, htStar, κ, hκ⟩
  filter_upwards [Filter.eventually_ge_atTop tStar] with t ht
  simp [hκ t ht j, hκ t ht k]

theorem prove_claim_15 : claim_15 := by
  intro n hn A hA _ hc α_lo α_hi hlo hlt hhi
  set L := graphLaplacian A
  set hL := isHermitian_graphLaplacian hc.1
  set lam2 := symEigAsc L hL ⟨1, by omega⟩
  set lamn := symEigAsc L hL ⟨n - 1, by omega⟩
  obtain ⟨hlam2_pos, hlam2_le, _, _, hL2⟩ := spectral_quad_bounds hn hA hc
  have hlamn_pos : 0 < lamn := lt_of_lt_of_le hlam2_pos hlam2_le
  refine ⟨hlam2_pos, hlamn_pos, ?_⟩
  intro x_lo x_hi t d_lo d_hi ht hx_lo hx_hi hxe q_lo q_hi
  have hV5_eq : ∀ z : Fin n → ℝ, lyapV5 A z = (1 / 2 : ℝ) * dotProduct z (L.mulVec z) := fun z => by
    rw [lyapV5, show dotProduct z (L.mulVec z) = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A i j * (z j - z i) ^ 2 from graphLaplacian_quad_symm hc.1 z]
    ring
  have hd_eq : ∀ (α : ℝ) (hα0 : 0 < α) (x : ℝ → Fin n → ℝ) (d : ℝ),
      isODESol (protocol1 A (fun _ => α)) x →
      HasDerivWithinAt (fun s => lyapV5 A (x s)) d (Set.Ici t) t →
      d = -∑ i : Fin n, ((L.mulVec (x t)) i ^ 2) ^ ((1 + α) / 2) := by
    intro α hα0 x d hx hd
    have hxi : ∀ i : Fin n, HasDerivWithinAt (fun s => x s i) (protocol1 A (fun _ => α) (x t) i) (Set.Ici t) t :=
      fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t
        (isODESol_right_deriv hx t ht)
    have hV_eq : (fun s => lyapV5 A (x s)) = fun s => (1 / 2 : ℝ) * ∑ i : Fin n, x s i * (L.mulVec (x s) i) := by
      ext s; rw [hV5_eq]; rfl
    have hderiv := HasDerivWithinAt.const_mul (1 / 2 : ℝ) (HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      (hxi i).mul (HasDerivWithinAt.fun_sum fun j (_ : j ∈ Finset.univ) => (hxi j).const_mul (L i j)))
    have htr : L.transpose = L := by
      ext i j; simpa [Matrix.conjTranspose_apply] using congrArg (fun M => M i j) hL
    have hd' : HasDerivWithinAt (fun s => lyapV5 A (x s))
        (-∑ i : Fin n, ((L.mulVec (x t)) i ^ 2) ^ ((1 + α) / 2)) (Set.Ici t) t := by
      rw [hV_eq]
      refine (hderiv.congr (fun _ _ => rfl) rfl).congr_deriv ?_
      have hsym : ∑ i : Fin n, x t i * ∑ j : Fin n, L i j * protocol1 A (fun _ => α) (x t) j =
          ∑ i : Fin n, protocol1 A (fun _ => α) (x t) i * L.mulVec (x t) i := by
        calc ∑ i : Fin n, x t i * ∑ j : Fin n, L i j * protocol1 A (fun _ => α) (x t) j
            = ∑ j : Fin n, protocol1 A (fun _ => α) (x t) j * ∑ i : Fin n, L j i * x t i := by
                simp only [Finset.mul_sum]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
                have hij : L i j = L j i := by simpa [Matrix.transpose_apply] using congrArg (fun M => M j i) htr
                rw [hij]; ring
          _ = _ := rfl
      have hsum : (1 / 2 : ℝ) * ∑ i : Fin n, (protocol1 A (fun _ => α) (x t) i * ∑ j : Fin n, L i j * x t j +
          x t i * ∑ j : Fin n, L i j * protocol1 A (fun _ => α) (x t) j) =
          ∑ i : Fin n, protocol1 A (fun _ => α) (x t) i * L.mulVec (x t) i := by
        rw [Finset.sum_add_distrib, hsym]
        change (1 / 2 : ℝ) * ((∑ i : Fin n, protocol1 A (fun _ => α) (x t) i * L.mulVec (x t) i) +
          ∑ i : Fin n, protocol1 A (fun _ => α) (x t) i * L.mulVec (x t) i) =
          ∑ i : Fin n, protocol1 A (fun _ => α) (x t) i * L.mulVec (x t) i
        ring
      change (1 / 2 : ℝ) * ∑ i : Fin n, (protocol1 A (fun _ => α) (x t) i * ∑ j : Fin n, L i j * x t j +
        x t i * ∑ j : Fin n, L i j * protocol1 A (fun _ => α) (x t) j) = _
      rw [hsum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hp : protocol1 A (fun _ => α) (x t) i = sigPow α (-(L.mulVec (x t) i)) := by
        dsimp only [protocol1]
        rw [graphLaplacian_mulVec_eq_neg, neg_neg]
      rw [hp, sigPow_neg]
      have hm := sigPow_mul_self hα0 (r := L.mulVec (x t) i)
      have hsq : ((L.mulVec (x t) i) ^ 2) ^ ((1 + α) / 2) = |L.mulVec (x t) i| ^ (1 + α) := by
        rw [← sq_abs, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _)]
        congr 1; push_cast; ring
      rw [hsq]; linarith
    exact (uniqueDiffWithinAt_Ici t).eq_deriv _ hd hd'
  have hd_lo := hd_eq α_lo hlo x_lo d_lo hx_lo q_lo
  have hd_hi := hd_eq α_hi (by linarith) x_hi d_hi hx_hi q_hi
  rw [← hxe] at hd_hi
  set S := dotProduct (L.mulVec (x_lo t)) (L.mulVec (x_lo t))
  have hS_eq : S = ∑ i : Fin n, (L.mulVec (x_lo t) i) ^ 2 := by simp [S, dotProduct, sq]
  have hS_nn : 0 ≤ S := by rw [hS_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS_b := hL2 (x_lo t)
  have hV_eq_t : dotProduct (x_lo t) (L.mulVec (x_lo t)) = 2 * lyapV5 A (x_lo t) := by rw [hV5_eq]; ring
  rw [hV_eq_t] at hS_b
  have hlo_ineq := pow_sum_ineq Finset.univ (fun i => (L.mulVec (x_lo t) i) ^ 2) ((1 + α_lo) / 2)
    (fun _ _ => sq_nonneg _) (by linarith) (by linarith)
  have hhi_ineq := pow_sum_ineq Finset.univ (fun i => (L.mulVec (x_lo t) i) ^ 2) ((1 + α_hi) / 2)
    (fun _ _ => sq_nonneg _) (by linarith) (by linarith)
  rw [Finset.card_fin, ← hS_eq] at hlo_ineq hhi_ineq
  constructor
  · intro hge
    have h1 : 2 * lam2 * lyapV5 A (x_lo t) ≤ S := by linarith [hS_b.1]
    have h2 : (n : ℝ) ^ ((1 - α_lo) / 2) ≤ S ^ ((α_hi - α_lo) / 2) := by
      have hge' : (n : ℝ) ^ ((1 - α_lo) / (α_hi - α_lo)) ≤ 2 * lam2 * lyapV5 A (x_lo t) := by
        have := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ 2 * lam2)
        have hc : 2 * lam2 * ((1 / (2 * lam2)) * (n : ℝ) ^ ((1 - α_lo) / (α_hi - α_lo))) =
            (n : ℝ) ^ ((1 - α_lo) / (α_hi - α_lo)) := by
          have hl : lam2 ≠ 0 := ne_of_gt hlam2_pos
          field_simp [hl]
        linarith
      have hp := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _) (hge'.trans h1)
        (by linarith : (0 : ℝ) ≤ (α_hi - α_lo) / 2)
      rw [← Real.rpow_mul (Nat.cast_nonneg n),
        show (1 - α_lo) / (α_hi - α_lo) * ((α_hi - α_lo) / 2) = (1 - α_lo) / 2 by field_simp [show α_hi - α_lo ≠ 0 by linarith]] at hp
      exact hp
    have hpow_hi : (n : ℝ) ^ ((1 - α_lo) / 2) * S ^ ((1 + α_lo) / 2) ≤ S ^ ((1 + α_hi) / 2) := by
      calc (n : ℝ) ^ ((1 - α_lo) / 2) * S ^ ((1 + α_lo) / 2)
          ≤ S ^ ((α_hi - α_lo) / 2) * S ^ ((1 + α_lo) / 2) :=
              mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hS_nn _)
        _ = S ^ ((1 + α_hi) / 2) := by
              rw [← Real.rpow_add' hS_nn (by linarith : (α_hi - α_lo) / 2 + (1 + α_lo) / 2 ≠ 0)]
              congr 1; ring
    have hexp : 1 - (1 + α_lo) / 2 = (1 - α_lo) / 2 := by ring
    rw [hexp] at hlo_ineq
    linarith [hhi_ineq.1, hlo_ineq.2]
  · intro hle
    have hS1 : S ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * lamn)
      have hc : 2 * lamn * (1 / (2 * lamn)) = 1 := by field_simp [ne_of_gt hlamn_pos]
      linarith [hS_b.2]
    have hterm : ∑ i : Fin n, ((L.mulVec (x_lo t) i) ^ 2) ^ ((1 + α_hi) / 2) ≤
        ∑ i : Fin n, ((L.mulVec (x_lo t) i) ^ 2) ^ ((1 + α_lo) / 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi1 : (L.mulVec (x_lo t) i) ^ 2 ≤ 1 :=
        (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (hS_eq ▸ hS1)
      by_cases hi0 : (L.mulVec (x_lo t) i) ^ 2 = 0
      · rw [hi0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
      · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hi0)) hi1 (by linarith)
    linarith

theorem prove_claim_16 : claim_16 := by
  intro n hn A hA _ hc α_lo α_hi hlo hlt hhi
  have hB_nn : ∀ α : ℝ, isNonnegMat (lapPowMat A α) := fun α i j => Real.rpow_nonneg (hA i j) _
  have hB_uc : ∀ α : ℝ, 0 < α → isUndirectedConnected (lapPowMat A α) := fun α hα =>
    ⟨isSymm_lapPowMat hc.1 α, fun u v huv => by
      have h_ind_p := hc.2 u v huv
      clear huv
      induction h_ind_p with
      | refl => exact Relation.ReflTransGen.refl
      | @tail c d _ hcd ih =>
        exact Relation.ReflTransGen.tail ih (Real.rpow_pos_of_pos hcd _)⟩
  obtain ⟨hlam2_lo, hlam_le_lo, hb_lo, _, _⟩ := spectral_quad_bounds hn (hB_nn α_lo) (hB_uc α_lo hlo)
  obtain ⟨hlam2_hi, hlam_le_hi, hb_hi, _, _⟩ := spectral_quad_bounds hn (hB_nn α_hi) (hB_uc α_hi (by linarith))
  set L_lo := graphLaplacian (lapPowMat A α_lo)
  set L_hi := graphLaplacian (lapPowMat A α_hi)
  set hL_lo := isHermitian_graphLaplacian (isSymm_lapPowMat hc.1 α_lo)
  set hL_hi := isHermitian_graphLaplacian (isSymm_lapPowMat hc.1 α_hi)
  set lam2_lo := symEigAsc L_lo hL_lo ⟨1, by omega⟩
  set lamn_lo := symEigAsc L_lo hL_lo ⟨n - 1, by omega⟩
  set lam2_hi := symEigAsc L_hi hL_hi ⟨1, by omega⟩
  set lamn_hi := symEigAsc L_hi hL_hi ⟨n - 1, by omega⟩
  have hlamn_lo : 0 < lamn_lo := lt_of_lt_of_le hlam2_lo hlam_le_lo
  have hlamn_hi : 0 < lamn_hi := lt_of_lt_of_le hlam2_hi hlam_le_hi
  refine ⟨hlam2_lo, hlamn_lo, hlam2_hi, hlamn_hi, ?_⟩
  intro x_lo x_hi t d_lo d_hi ht hx_lo hx_hi hxe q_lo q_hi
  have hdb : ∀ i j : Fin n, (1 : ℝ) * A i j = (1 : ℝ) * A j i := fun i j => by
    have := congrArg (fun M => M i j) hc.1; simpa [Matrix.transpose_apply] using this.symm
  have hV3_eq : ∀ (α : ℝ) (hα : 0 < α) (x : ℝ → Fin n → ℝ) (d : ℝ),
      isODESol (protocol2 A (fun _ _ => α)) x →
      HasDerivWithinAt (fun s => lyapV3 (x s)) d (Set.Ici t) t →
      d = -(1 / 2 : ℝ) * ∑ e : Fin n × Fin n, (lapPowMat A α e.1 e.2 * (x t e.2 - x t e.1) ^ 2) ^ ((1 + α) / 2) := by
    intro α hα x d hx hd
    have hxi : ∀ i : Fin n, HasDerivWithinAt (fun s => x s i) (protocol2 A (fun _ _ => α) (x t) i) (Set.Ici t) t :=
      fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t
        (isODESol_right_deriv hx t ht)
    have havg : HasDerivWithinAt (fun s => (∑ j : Fin n, x s j) / (n : ℝ)) 0 (Set.Ici t) t := by
      have hs := (HasDerivWithinAt.fun_sum fun j (_ : j ∈ Finset.univ) => hxi j).div_const (n : ℝ)
      have h0 : ∑ j : Fin n, protocol2 A (fun _ _ => α) (x t) j = 0 := by
        calc ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, A j k * sigPow α (x t k - x t j)
            = ∑ j : Fin n, ∑ k : Fin n, A j k * sigPow α (x t k - x t j) :=
              Finset.sum_congr rfl fun j _ => by rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; simp [sigPow_zero]
          _ = 0 := symm_sigPow_sum_zero (fun i j => A i j) (fun _ _ => α) (x t) hA
                (fun i j => by have := congrArg (fun M => M i j) hc.1; simpa [Matrix.transpose_apply] using this.symm)
                (fun _ _ _ _ => rfl)
      simpa [h0] using hs
    have hd' : HasDerivWithinAt (fun s => lyapV3 (x s))
        (-(1 / 2 : ℝ) * ∑ e : Fin n × Fin n, (lapPowMat A α e.1 e.2 * (x t e.2 - x t e.1) ^ 2) ^ ((1 + α) / 2)) (Set.Ici t) t := by
      have hsum_d := HasDerivWithinAt.const_mul (1 / 2 : ℝ) (HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
        ((hxi i).sub havg).pow 2)
      refine (hsum_d.congr (fun _ _ => rfl) rfl).congr_deriv ?_
      set μ := (∑ j : Fin n, x t j) / (n : ℝ)
      have hsum1 : ∑ i : Fin n, 2 * (x t i - μ) ^ 1 * (protocol2 A (fun _ _ => α) (x t) i - 0) =
          -∑ i : Fin n, ∑ j : Fin n, A i j * |x t j - x t i| ^ (1 + α) := by
        have heq : ∑ i : Fin n, 2 * (x t i - μ) ^ 1 * (protocol2 A (fun _ _ => α) (x t) i - 0) =
            2 * ∑ i : Fin n, ∑ j : Fin n, A i j * (x t i - μ) * sigPow α ((x t j - μ) - (x t i - μ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          simp only [sub_zero, pow_one, protocol2]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [sub_self, sigPow_zero, mul_zero, zero_add, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [show (x t j - μ) - (x t i - μ) = x t j - x t i by ring]; ring
        rw [heq, symm_sigPow_sum_eq (fun i j => A i j) (fun _ _ => α) (fun i => x t i - μ) hA
          (fun i j => by have := congrArg (fun M => M i j) hc.1; simpa [Matrix.transpose_apply] using this.symm)
          (fun _ _ _ _ => rfl) (fun _ _ => hα)]
        have hc' : ∑ i : Fin n, ∑ j : Fin n, A i j * |(x t j - μ) - (x t i - μ)| ^ (1 + α) =
            ∑ i : Fin n, ∑ j : Fin n, A i j * |x t j - x t i| ^ (1 + α) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [show (x t j - μ) - (x t i - μ) = x t j - x t i by ring]
        rw [hc']; ring
      have hterm_eq : ∑ i : Fin n, ∑ j : Fin n, A i j * |x t j - x t i| ^ (1 + α) =
          ∑ e : Fin n × Fin n, (lapPowMat A α e.1 e.2 * (x t e.2 - x t e.1) ^ 2) ^ ((1 + α) / 2) := by
        rw [← Fintype.sum_prod_type']; refine Finset.sum_congr rfl fun e _ => ?_
        simp only [lapPowMat, Matrix.of_apply]
        rw [Real.mul_rpow (Real.rpow_nonneg (hA e.1 e.2) _) (sq_nonneg _)]
        rw [← Real.rpow_mul (hA e.1 e.2), show 2 / (1 + α) * ((1 + α) / 2) = 1 by field_simp [show (1 + α) ≠ 0 by linarith], Real.rpow_one]
        rw [← sq_abs, ← Real.rpow_natCast |x t e.2 - x t e.1| 2, ← Real.rpow_mul (abs_nonneg _)]
        congr 2; push_cast; ring
      change (1 / 2 : ℝ) * ∑ i : Fin n, 2 * (x t i - μ) ^ 1 * (protocol2 A (fun _ _ => α) (x t) i - 0) = _
      rw [hsum1, hterm_eq]; ring
    exact (uniqueDiffWithinAt_Ici t).eq_deriv _ hd hd'
  have hd_lo := hV3_eq α_lo hlo x_lo d_lo hx_lo q_lo
  have hd_hi := hV3_eq α_hi (by linarith) x_hi d_hi hx_hi q_hi
  rw [← hxe] at hd_hi
  set V := lyapV3 (x_lo t)
  have hV_nn : 0 ≤ V := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let δ : Fin n → ℝ := fun i => x_lo t i - (∑ j : Fin n, x_lo t j) / (n : ℝ)
  have hδ_sum : ∑ i : Fin n, δ i = 0 := by
    simp only [δ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0), sub_self]
  have hδ_sq : dotProduct δ δ = 2 * V := by simp [V, lyapV3, δ, dotProduct, sq]
  have hband : ∀ (α : ℝ) (hα : 0 < α) (hα1 : α < 1) (lam2 lamn : ℝ) (hlam2_nn : 0 ≤ lam2),
      (lam2 * dotProduct δ δ ≤ dotProduct δ ((graphLaplacian (lapPowMat A α)).mulVec δ) ∧
       dotProduct δ ((graphLaplacian (lapPowMat A α)).mulVec δ) ≤ lamn * dotProduct δ δ) →
      (4 * lam2 * V) ^ ((1 + α) / 2) ≤ ∑ e : Fin n × Fin n, (lapPowMat A α e.1 e.2 * (x_lo t e.2 - x_lo t e.1) ^ 2) ^ ((1 + α) / 2) ∧
      ∑ e : Fin n × Fin n, (lapPowMat A α e.1 e.2 * (x_lo t e.2 - x_lo t e.1) ^ 2) ^ ((1 + α) / 2) ≤
        (n : ℝ) ^ (1 - α) * (4 * lamn * V) ^ ((1 + α) / 2) := by
    intro α hα hα1 lam2 lamn hlam2_nn ⟨hbl, hbu⟩
    have hq_eq : ∑ e : Fin n × Fin n, lapPowMat A α e.1 e.2 * (x_lo t e.2 - x_lo t e.1) ^ 2 =
        2 * dotProduct δ ((graphLaplacian (lapPowMat A α)).mulVec δ) := by
      rw [graphLaplacian_quad_symm (isSymm_lapPowMat hc.1 α), Fintype.sum_prod_type' (fun i j => lapPowMat A α i j * (x_lo t j - x_lo t i) ^ 2)]
      have : ∑ i : Fin n, ∑ j : Fin n, lapPowMat A α i j * (δ j - δ i) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, lapPowMat A α i j * (x_lo t j - x_lo t i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [show δ j - δ i = x_lo t j - x_lo t i by simp [δ]]
      linarith
    have hps := pow_sum_ineq (Finset.univ : Finset (Fin n × Fin n))
      (fun e => lapPowMat A α e.1 e.2 * (x_lo t e.2 - x_lo t e.1) ^ 2) ((1 + α) / 2)
      (fun e _ => mul_nonneg (hB_nn α e.1 e.2) (sq_nonneg _)) (by linarith) (by linarith)
    have hcard_n : ((Finset.univ : Finset (Fin n × Fin n)).card : ℝ) ^ (1 - (1 + α) / 2) = (n : ℝ) ^ (1 - α) := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← sq,
        ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg n)]
      congr 1; push_cast; ring
    rw [hcard_n, hq_eq] at hps
    have hlow : 4 * lam2 * V ≤ 2 * dotProduct δ ((graphLaplacian (lapPowMat A α)).mulVec δ) := by
      rw [hδ_sq] at hbl; linarith
    have hup : 2 * dotProduct δ ((graphLaplacian (lapPowMat A α)).mulVec δ) ≤ 4 * lamn * V := by
      rw [hδ_sq] at hbu; linarith
    have hlam2_V_nn : 0 ≤ 4 * lam2 * V := by positivity
    exact ⟨(Real.rpow_le_rpow hlam2_V_nn hlow (by linarith)).trans hps.1,
      hps.2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hup (by linarith)) (Real.rpow_nonneg (Nat.cast_nonneg n) _))⟩
  have hlo_b := hband α_lo hlo (by linarith) lam2_lo lamn_lo (le_of_lt hlam2_lo) (hb_lo δ hδ_sum)
  have hhi_b := hband α_hi (by linarith) hhi lam2_hi lamn_hi (le_of_lt hlam2_hi) (hb_hi δ hδ_sum)
  have hd_diff_pos : 0 < α_hi - α_lo := by linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  constructor
  · intro hge
    have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hge
    have hpow := Real.rpow_le_rpow (by positivity) hge (by linarith : (0 : ℝ) ≤ (α_hi - α_lo) / 2)
    have hcalc : ((2 : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (2 * (1 - α_lo) / (α_hi - α_lo)) *
        lamn_lo ^ ((1 + α_lo) / (α_hi - α_lo)) * lam2_hi ^ ((1 + α_hi) / (α_lo - α_hi))) ^ ((α_hi - α_lo) / 2) =
        (n : ℝ) ^ (1 - α_lo) * (4 * lamn_lo) ^ ((1 + α_lo) / 2) / (4 * lam2_hi) ^ ((1 + α_hi) / 2) := by
      repeat rw [Real.mul_rpow (by positivity) (by positivity)]
      repeat rw [← Real.rpow_mul (by positivity)]
      rw [show (-2 : ℝ) * ((α_hi - α_lo) / 2) = α_lo - α_hi by ring,
          show 2 * (1 - α_lo) / (α_hi - α_lo) * ((α_hi - α_lo) / 2) = 1 - α_lo by field_simp [ne_of_gt hd_diff_pos],
          show (1 + α_lo) / (α_hi - α_lo) * ((α_hi - α_lo) / 2) = (1 + α_lo) / 2 by field_simp [ne_of_gt hd_diff_pos],
          show (1 + α_hi) / (α_lo - α_hi) * ((α_hi - α_lo) / 2) = -((1 + α_hi) / 2) by field_simp [show α_lo - α_hi ≠ 0 by linarith]; ring]

      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h2exp : (2 : ℝ) ^ (α_lo - α_hi) = (2 : ℝ) ^ (2 * ((1 + α_lo) * 2⁻¹)) / (2 : ℝ) ^ (2 * ((1 + α_hi) / 2)) := by
        rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      rw [h2exp, Real.rpow_neg (le_of_lt hlam2_hi)]
      ring
    rw [hcalc, div_le_iff₀ (by positivity)] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (le_of_lt hV_pos) ((1 + α_lo) / 2))
    have hV_add : V ^ ((α_hi - α_lo) / 2) * V ^ ((1 + α_lo) / 2) = V ^ ((1 + α_hi) / 2) := by
      rw [← Real.rpow_add hV_pos]; congr 1; ring
    have hL : (n : ℝ) ^ (1 - α_lo) * (4 * lamn_lo * V) ^ ((1 + α_lo) / 2) ≤ (4 * lam2_hi * V) ^ ((1 + α_hi) / 2) := by
      rw [Real.mul_rpow (by positivity) (le_of_lt hV_pos), Real.mul_rpow (by positivity) (le_of_lt hV_pos)]
      calc (n : ℝ) ^ (1 - α_lo) * ((4 * lamn_lo) ^ ((1 + α_lo) / 2) * V ^ ((1 + α_lo) / 2))
          = (n : ℝ) ^ (1 - α_lo) * (4 * lamn_lo) ^ ((1 + α_lo) / 2) * V ^ ((1 + α_lo) / 2) := by ring
        _ ≤ V ^ ((α_hi - α_lo) / 2) * (4 * lam2_hi) ^ ((1 + α_hi) / 2) * V ^ ((1 + α_lo) / 2) := hmul
        _ = (4 * lam2_hi) ^ ((1 + α_hi) / 2) * (V ^ ((α_hi - α_lo) / 2) * V ^ ((1 + α_lo) / 2)) := by ring
        _ = (4 * lam2_hi) ^ ((1 + α_hi) / 2) * V ^ ((1 + α_hi) / 2) := by rw [hV_add]
    linarith [hlo_b.2, hhi_b.1]
  · intro hle
    by_cases hV0 : V = 0
    · have h1 : (4 * lam2_lo * V) ^ ((1 + α_lo) / 2) = 0 := by simp [hV0, Real.zero_rpow (by linarith : (1 + α_lo) / 2 ≠ 0)]
      have h2 : (4 * lamn_hi * V) ^ ((1 + α_hi) / 2) = 0 := by simp [hV0, Real.zero_rpow (by linarith : (1 + α_hi) / 2 ≠ 0)]
      rw [h1] at hlo_b; rw [h2, mul_zero] at hhi_b
      linarith [hlo_b.1, hhi_b.2]
    · have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
      have hpow := Real.rpow_le_rpow (le_of_lt hV_pos) hle (by linarith : (0 : ℝ) ≤ (α_hi - α_lo) / 2)
      have hcalc : ((2 : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (2 * (1 - α_hi) / (α_lo - α_hi)) *
          lamn_hi ^ ((1 + α_hi) / (α_lo - α_hi)) * lam2_lo ^ ((1 + α_lo) / (α_hi - α_lo))) ^ ((α_hi - α_lo) / 2) =
          (4 * lam2_lo) ^ ((1 + α_lo) / 2) / ((n : ℝ) ^ (1 - α_hi) * (4 * lamn_hi) ^ ((1 + α_hi) / 2)) := by
        repeat rw [Real.mul_rpow (by positivity) (by positivity)]
        repeat rw [← Real.rpow_mul (by positivity)]
        rw [show (-2 : ℝ) * ((α_hi - α_lo) / 2) = α_lo - α_hi by ring,
            show 2 * (1 - α_hi) / (α_lo - α_hi) * ((α_hi - α_lo) / 2) = -(1 - α_hi) by field_simp [show α_lo - α_hi ≠ 0 by linarith]; ring,
            show (1 + α_hi) / (α_lo - α_hi) * ((α_hi - α_lo) / 2) = -((1 + α_hi) / 2) by field_simp [show α_lo - α_hi ≠ 0 by linarith]; ring,
            show (1 + α_lo) / (α_hi - α_lo) * ((α_hi - α_lo) / 2) = (1 + α_lo) / 2 by field_simp [ne_of_gt hd_diff_pos]]

        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have h2exp : (2 : ℝ) ^ (α_lo - α_hi) = (2 : ℝ) ^ (2 * ((1 + α_lo) / 2)) / (2 : ℝ) ^ (2 * ((1 + α_hi) * 2⁻¹)) := by
          rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        rw [h2exp, Real.rpow_neg (le_of_lt hn_pos), Real.rpow_neg (le_of_lt hlamn_hi)]
        ring
      rw [hcalc, le_div_iff₀ (by positivity)] at hpow
      have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (le_of_lt hV_pos) ((1 + α_lo) / 2))
      have hV_add : V ^ ((α_hi - α_lo) / 2) * V ^ ((1 + α_lo) / 2) = V ^ ((1 + α_hi) / 2) := by
        rw [← Real.rpow_add hV_pos]; congr 1; ring
      have hL : (n : ℝ) ^ (1 - α_hi) * (4 * lamn_hi * V) ^ ((1 + α_hi) / 2) ≤ (4 * lam2_lo * V) ^ ((1 + α_lo) / 2) := by
        rw [Real.mul_rpow (by positivity) (le_of_lt hV_pos), Real.mul_rpow (by positivity) (le_of_lt hV_pos)]
        calc (n : ℝ) ^ (1 - α_hi) * ((4 * lamn_hi) ^ ((1 + α_hi) / 2) * V ^ ((1 + α_hi) / 2))
            = V ^ ((α_hi - α_lo) / 2) * ((n : ℝ) ^ (1 - α_hi) * (4 * lamn_hi) ^ ((1 + α_hi) / 2)) * V ^ ((1 + α_lo) / 2) := by
                rw [← hV_add]; ring
          _ ≤ (4 * lam2_lo) ^ ((1 + α_lo) / 2) * V ^ ((1 + α_lo) / 2) := hmul
      linarith [hhi_b.2, hlo_b.1]

private lemma hasDerivWithinAt_shift_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ℝ → E} {v : E} {a s : ℝ}
    (hz : HasDerivWithinAt z v (Set.Ici (s - a)) (s - a)) :
    HasDerivWithinAt (fun r => z (r - a)) v (Set.Ici s) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hz ⊢
  rw [Metric.tendsto_nhdsWithin_nhds] at hz ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ_lt⟩ := hz ε hε
  refine ⟨δ, hδ, fun r hr hdist => ?_⟩
  have h1 : r - a ∈ Set.Ici (s - a) \ {s - a} :=
    ⟨Set.mem_Ici.mpr (sub_le_sub_right (Set.mem_Ici.mp hr.1) a),
     fun h => hr.2 (Set.mem_singleton_iff.mpr (by have heq : r - a = s - a := Set.mem_singleton_iff.mp h; linarith))⟩
  have h2 : dist (r - a) (s - a) < δ := by simpa [Real.dist_eq] using hdist
  have h3 := hδ_lt h1 h2
  have hslope : slope (fun u => z (u - a)) s r = slope z (s - a) (r - a) := by
    simp only [slope_def_module, sub_sub_sub_cancel_right]
  rwa [hslope]

private lemma protocol2_const_seg {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℝ) (α : Fin n → Fin n → ℝ)
    (hM : isNonnegMat M) (hα : ∀ i j : Fin n, 0 < α i j ∧ α i j < 1)
    (a b : ℝ) (hab : a ≤ b) (ya : Fin n → ℝ) (R : ℝ) (hya : ‖ya‖ ≤ R) :
    ∃ y : ℝ → Fin n → ℝ,
      ContinuousOn y (Set.Icc a b) ∧ y a = ya ∧
      (∀ t ∈ Set.Icc a b, ‖y t‖ ≤ R) ∧
      ∀ t ∈ Set.Icc a b, y t = ya + ∫ s in a..t, protocol2 M α (y s) := by
  rcases eq_or_lt_of_le hab with rfl | _
  · exact ⟨fun _ => ya, continuousOn_const, rfl, fun _ _ => hya, fun t ht => by
      have := le_antisymm ht.2 ht.1; rw [this]; simp⟩
  · have hcont := continuous_protocol2 M hα
    obtain ⟨z, hz, hz0⟩ := peano_global_of_apriori_bound (protocol2 M α) hcont ya ‖ya‖ le_rfl
      (fun x T hT hc hi => norm_le_init_of_integral_eq hn _ hcont (protocol2_max_nonpos hM) (protocol2_min_nonneg hM) ya T hT x hc hi)
    let y : ℝ → Fin n → ℝ := fun t => z (t - a)
    have hy_c : ContinuousOn y (Set.Icc a b) :=
      hz.1.comp (continuous_id.sub continuous_const).continuousOn (fun t ht => Set.mem_Ici.mpr (by linarith [ht.1]))
    have hy_0 : y a = ya := by simp [y, hz0]
    have hy_n : ∀ t ∈ Set.Icc a b, ‖y t‖ ≤ R := fun t ht => by
      have hmax := max_antitoneOn_of_right_deriv hn z (fun s => protocol2 M α (z s))
        hz.1 (isODESol_right_deriv hz) (fun s _ i hi => protocol2_max_nonpos hM (z s) i hi)
      have hmin := min_monotoneOn_of_right_deriv hn z (fun s => protocol2 M α (z s))
        hz.1 (isODESol_right_deriv hz) (fun s _ i hi => protocol2_min_nonneg hM (z s) i hi)
      have hnrm := norm_antitoneOn_of_max_min hn z hmax hmin (Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr (show 0 ≤ t - a by linarith [ht.1])) (show 0 ≤ t - a by linarith [ht.1])
      change ‖z (t - a)‖ ≤ ‖z 0‖ at hnrm
      rw [hz0] at hnrm; exact hnrm.trans hya
    have hy_int : ∀ t ∈ Set.Icc a b, y t = ya + ∫ s in a..t, protocol2 M α (y s) := by
      intro t ht
      have hftc : ∫ s in a..t, protocol2 M α (y s) = y t - y a := by
        refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
          (hy_c.mono (Set.Icc_subset_Icc_right ht.2)) ?_ ?_
        · intro s hs
          exact (hasDerivWithinAt_shift_sub (isODESol_right_deriv hz (s - a) (by have := hs.1; linarith))).mono Set.Ioi_subset_Ici_self
        · exact (hcont.comp_continuousOn (hy_c.mono (Set.Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
      rw [hy_0] at hftc
      exact eq_add_of_sub_eq' hftc.symm
    exact ⟨y, hy_c, hy_0, hy_n, hy_int⟩

/-- Existence of a global switching solution for piecewise-constant right-continuous protocol2. -/
lemma peano_switching_protocol2_exists {n : ℕ} (hn : 0 < n)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (α : ℝ → Fin n → Fin n → ℝ)
    (hApw : isPiecewiseConstRC A) (hαpw : isPiecewiseConstRC α)
    (hA_nn : ∀ t : ℝ, 0 ≤ t → isNonnegMat (A t))
    (hα_b : ∀ t : ℝ, 0 ≤ t → ∀ i j : Fin n, 0 < α t i j ∧ α t i j < 1)
    (x₀ : Fin n → ℝ) :
    ∃ x : ℝ → Fin n → ℝ, isSwitchingSol (fun t => protocol2 (A t) (α t)) x ∧ x 0 = x₀ := by
  -- Helper: given a constant ODE on [a, b] starting from ya with ‖ya‖ ≤ ‖x₀‖, extend it keeping ‖x t‖ ≤ ‖x₀‖
  have hconst_seg : ∀ (t0 : ℝ) (ht0 : 0 ≤ t0) (a b : ℝ), a ≤ b →
      ∀ (ya : Fin n → ℝ), ‖ya‖ ≤ ‖x₀‖ →
      ∃ y : ℝ → Fin n → ℝ,
        ContinuousOn y (Set.Icc a b) ∧ y a = ya ∧
        (∀ t ∈ Set.Icc a b, ‖y t‖ ≤ ‖x₀‖) ∧
        ∀ t ∈ Set.Icc a b, y t = ya + ∫ s in a..t, protocol2 (A t0) (α t0) (y s) :=
    fun t0 ht0 a b hab ya hya => protocol2_const_seg hn (A t0) (α t0) (hA_nn t0 ht0) (hα_b t0 ht0) a b hab ya ‖x₀‖ hya
  -- Build solution on [0, N] for each N ∈ ℕ inductively, keeping exact consistency on [0, N]
  have hstep_N : ∀ (a b : ℝ) (ya : Fin n → ℝ), 0 ≤ a → a < b → ‖ya‖ ≤ ‖x₀‖ →
      ∃ y : ℝ → Fin n → ℝ,
        ContinuousOn y (Set.Icc a b) ∧ y a = ya ∧
        (∀ t ∈ Set.Icc a b, ‖y t‖ ≤ ‖x₀‖) ∧
        ∀ t ∈ Set.Ico a b, HasDerivWithinAt y (protocol2 (A t) (α t) (y t)) (Set.Ici t) t := by
    intro a b ya ha hab hya
    obtain ⟨mA, τA, hτA_m, hτA_0, hτA_l, hτA_c⟩ := hApw b (by linarith)
    obtain ⟨mα, τα, hτα_m, hτα_0, hτα_l, hτα_c⟩ := hαpw b (by linarith)
    let pts : Finset ℝ := ({a, b} : Finset ℝ) ∪
      (Finset.univ.image τA).filter (fun t => a ≤ t ∧ t ≤ b) ∪
      (Finset.univ.image τα).filter (fun t => a ≤ t ∧ t ≤ b)
    have hpts_ne : pts.Nonempty := ⟨a, by simp [pts]⟩
    let L : List ℝ := pts.sort (· ≤ ·)
    have hL_sorted : List.Pairwise (· < ·) L := by
      have hle : List.Pairwise (· ≤ ·) L := Finset.pairwise_sort pts (· ≤ ·)
      have hnd : L.Nodup := Finset.sort_nodup pts (· ≤ ·)
      exact (hle.and hnd).imp fun {u v} ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
    have hL_mem : ∀ t, t ∈ L ↔ t ∈ pts := fun t => Finset.mem_sort (· ≤ ·)
    have hL_const : ∀ (p q : ℝ), p < q → (∀ t ∈ Set.Ioo p q, t ∉ pts) → a ≤ p → q ≤ b →
        ∀ t ∈ Set.Ico p q, A t = A p ∧ α t = α p := by
      intro p q hpq hno hap hqb t ht
      have hfindA : ∃ k : Fin mA, τA k.castSucc ≤ p ∧ q ≤ τA k.succ := by
        have hp_mem : p ∈ Set.Ico (0 : ℝ) b := ⟨le_trans ha hap, lt_of_lt_of_le hpq hqb⟩
        have hex : ∃ k : Fin mA, τA k.castSucc ≤ p ∧ p < τA k.succ := by
          have : ∃ j : Fin (mA + 1), p < τA j := ⟨Fin.last mA, by rw [hτA_l]; exact hp_mem.2⟩
          let j₀ := (Finset.univ.filter fun j : Fin (mA + 1) => p < τA j).min'
            ⟨Fin.last mA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hτA_l]; exact hp_mem.2⟩⟩
          have hj₀_lt : p < τA j₀ := (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun j : Fin (mA + 1) => p < τA j) _)).2
          have hj₀_pos : 0 < j₀.1 := by
            by_contra h0; push Not at h0
            have hval : j₀.1 = 0 := by omega
            have : j₀ = 0 := Fin.ext (by simpa using hval)
            rw [this, hτA_0] at hj₀_lt; linarith [hp_mem.1]
          let k : Fin mA := ⟨j₀.1 - 1, by have := j₀.2; omega⟩
          have hk_succ : k.succ = j₀ := Fin.ext (by simp [k]; omega)
          refine ⟨k, ?_, hk_succ ▸ hj₀_lt⟩
          by_contra hgt; push Not at hgt
          have hmem_k : k.castSucc ∈ Finset.univ.filter (fun j : Fin (mA + 1) => p < τA j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
          have hle := Finset.min'_le (Finset.univ.filter fun j : Fin (mA + 1) => p < τA j) k.castSucc hmem_k
          change j₀ ≤ k.castSucc at hle
          have : j₀.1 ≤ k.1 := hle; simp [k] at this; omega
        obtain ⟨k, h1, h2⟩ := hex
        refine ⟨k, h1, ?_⟩
        by_contra hgt; push Not at hgt
        have hin : τA k.succ ∈ pts := by
          refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨k.succ, Finset.mem_univ _, rfl⟩, le_trans hap (le_of_lt h2), le_trans (le_of_lt hgt) hqb⟩))
        exact hno (τA k.succ) ⟨h2, hgt⟩ hin
      have hfindα : ∃ k : Fin mα, τα k.castSucc ≤ p ∧ q ≤ τα k.succ := by
        have hp_mem : p ∈ Set.Ico (0 : ℝ) b := ⟨le_trans ha hap, lt_of_lt_of_le hpq hqb⟩
        have hex : ∃ k : Fin mα, τα k.castSucc ≤ p ∧ p < τα k.succ := by
          let j₀ := (Finset.univ.filter fun j : Fin (mα + 1) => p < τα j).min'
            ⟨Fin.last mα, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hτα_l]; exact hp_mem.2⟩⟩
          have hj₀_lt : p < τα j₀ := (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun j : Fin (mα + 1) => p < τα j) _)).2
          have hj₀_pos : 0 < j₀.1 := by
            by_contra h0; push Not at h0
            have hval : j₀.1 = 0 := by omega
            have : j₀ = 0 := Fin.ext (by simpa using hval)
            rw [this, hτα_0] at hj₀_lt; linarith [hp_mem.1]
          let k : Fin mα := ⟨j₀.1 - 1, by have := j₀.2; omega⟩
          have hk_succ : k.succ = j₀ := Fin.ext (by simp [k]; omega)
          refine ⟨k, ?_, hk_succ ▸ hj₀_lt⟩
          by_contra hgt; push Not at hgt
          have hmem_k : k.castSucc ∈ Finset.univ.filter (fun j : Fin (mα + 1) => p < τα j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
          have hle := Finset.min'_le (Finset.univ.filter fun j : Fin (mα + 1) => p < τα j) k.castSucc hmem_k
          have : j₀.1 ≤ k.1 := hle; simp [k] at this; omega
        obtain ⟨k, h1, h2⟩ := hex
        refine ⟨k, h1, ?_⟩
        by_contra hgt; push Not at hgt
        have hin : τα k.succ ∈ pts := by
          refine Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨k.succ, Finset.mem_univ _, rfl⟩, le_trans hap (le_of_lt h2), le_trans (le_of_lt hgt) hqb⟩)
        exact hno (τα k.succ) ⟨h2, hgt⟩ hin
      obtain ⟨kA, hA1, hA2⟩ := hfindA
      obtain ⟨kα, hα1, hα2⟩ := hfindα
      exact ⟨(hτA_c kA t ⟨hA1.trans ht.1, lt_of_lt_of_le ht.2 hA2⟩).trans
              (hτA_c kA p ⟨hA1, lt_of_lt_of_le hpq hA2⟩).symm,
             (hτα_c kα t ⟨hα1.trans ht.1, lt_of_lt_of_le ht.2 hα2⟩).trans
              (hτα_c kα p ⟨hα1, lt_of_lt_of_le hpq hα2⟩).symm⟩
    -- Build solution along the sorted list L by list induction
    have hlist : ∀ (ls : List ℝ), List.Pairwise (· < ·) ls →
        ∀ (p : ℝ) (yp : Fin n → ℝ), a ≤ p → p < b → ‖yp‖ ≤ ‖x₀‖ →
        (∀ t ∈ ls, p < t ∧ t ≤ b) →
        (ls = [] → False) →
        (ls.getLast? = some b) →
        (∀ q₁ q₂, (q₁, q₂) ∈ ls.zip ls.tail → ∀ t ∈ Set.Ioo q₁ q₂, t ∉ pts) →
        (∀ t ∈ Set.Ioo p (ls.head!), t ∉ pts) →
        ∃ y : ℝ → Fin n → ℝ,
          ContinuousOn y (Set.Icc p b) ∧ y p = yp ∧
          (∀ t ∈ Set.Icc p b, ‖y t‖ ≤ ‖x₀‖) ∧
          ∀ t ∈ Set.Ico p b, HasDerivWithinAt y (protocol2 (A t) (α t) (y t)) (Set.Ici t) t := by
      intro ls
      induction ls with
      | nil => intro _ _ _ _ _ _ _ hne; exact (hne rfl).elim
      | cons q rest ih =>
        intro hsort p yp hap hpb hyp hmem _ hlast hzip hhead
        have hq_bounds := hmem q (by simp)
        have hq_no : ∀ t ∈ Set.Ioo p q, t ∉ pts := by simpa using hhead
        obtain ⟨y1, hy1_c, hy1_0, hy1_n, hy1_int⟩ :=
          hconst_seg p (le_trans ha hap) p q (le_of_lt hq_bounds.1) yp hyp
        have hconst_pq := hL_const p q hq_bounds.1 hq_no hap hq_bounds.2
        have hy1_d : ∀ t ∈ Set.Ico p q, HasDerivWithinAt y1 (protocol2 (A t) (α t) (y1 t)) (Set.Ici t) t := by
          intro t ht
          have hct := hconst_pq t ht
          rw [hct.1, hct.2]
          have hcont_p := continuous_protocol2 (A p) (hα_b p (le_trans ha hap))
          exact hasDerivWithinAt_right_of_integral_eq ht.1 ht.2 (hcont_p.comp_continuousOn hy1_c)
            (fun s hs => by rw [hy1_0]; exact hy1_int s hs)
        cases rest with
        | nil =>
          have hqb : q = b := by simpa using hlast
          subst hqb; exact ⟨y1, hy1_c, hy1_0, hy1_n, hy1_d⟩
        | cons q2 rest2 =>
          have hqq2 : q < q2 := (List.pairwise_cons.mp hsort).1 q2 (List.mem_cons_self)
          have hqb_lt : q < b := lt_of_lt_of_le hqq2 (hmem q2 (by simp)).2
          have hrest_sort : List.Pairwise (· < ·) (q2 :: rest2) := (List.pairwise_cons.mp hsort).2
          have hrest_mem : ∀ t ∈ (q2 :: rest2), q < t ∧ t ≤ b := fun t ht =>
            ⟨(List.pairwise_cons.mp hsort).1 t ht, (hmem t (List.mem_cons_of_mem q ht)).2⟩
          have hrest_last : (q2 :: rest2).getLast? = some b := by simpa using hlast
          have hrest_zip : ∀ a₁ a₂, (a₁, a₂) ∈ (q2 :: rest2).zip (q2 :: rest2).tail → ∀ t ∈ Set.Ioo a₁ a₂, t ∉ pts :=
            fun a₁ a₂ hm => hzip a₁ a₂ (by
              simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]
              exact Or.inr hm)
          have hrest_head : ∀ t ∈ Set.Ioo q ((q2 :: rest2).head!), t ∉ pts := fun t ht =>
            hzip q q2 (by simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, true_or]) t ht
          obtain ⟨y2, hy2_c, hy2_0, hy2_n, hy2_d⟩ := ih hrest_sort q (y1 q)
            (le_trans hap (le_of_lt hq_bounds.1)) hqb_lt (hy1_n q ⟨le_of_lt hq_bounds.1, le_rfl⟩)
            hrest_mem (by simp) hrest_last hrest_zip hrest_head
          let y : ℝ → Fin n → ℝ := fun t => if t < q then y1 t else y2 t
          have hy_c : ContinuousOn y (Set.Icc p b) := by
            have h1 : ContinuousOn y (Set.Icc p q) := hy1_c.congr fun t ht => by
              by_cases hlt : t < q; simp [y, hlt]
              have heq : t = q := le_antisymm ht.2 (not_lt.mp hlt); rw [heq]; simp [y, hy2_0]
            have h2 : ContinuousOn y (Set.Icc q b) := hy2_c.congr fun t ht => by simp [y, not_lt.mpr ht.1]
            rw [show Set.Icc p b = Set.Icc p q ∪ Set.Icc q b by
              ext t; constructor
              · intro ht; by_cases hlt : t ≤ q; exact Or.inl ⟨ht.1, hlt⟩; exact Or.inr ⟨le_of_not_ge hlt, ht.2⟩
              · rintro (ht | ht); exact ⟨ht.1, ht.2.trans (le_of_lt hqb_lt)⟩; exact ⟨(le_of_lt hq_bounds.1).trans ht.1, ht.2⟩]
            exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
          have hy_0 : y p = yp := by simp [y, hq_bounds.1, hy1_0]
          have hy_n : ∀ t ∈ Set.Icc p b, ‖y t‖ ≤ ‖x₀‖ := fun t ht => by
            by_cases hlt : t < q
            · dsimp only [y]; rw [if_pos hlt]; exact hy1_n t ⟨ht.1, le_of_lt hlt⟩
            · dsimp only [y]; rw [if_neg hlt]; exact hy2_n t ⟨not_lt.mp hlt, ht.2⟩
          have hy_d : ∀ t ∈ Set.Ico p b, HasDerivWithinAt y (protocol2 (A t) (α t) (y t)) (Set.Ici t) t := by
            intro t ht
            by_cases hlt : t < q
            · have htx : y t = y1 t := by dsimp only [y]; rw [if_pos hlt]
              have hd := (hy1_d t ⟨ht.1, hlt⟩).congr_of_eventuallyEq
                (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs; dsimp only [y]; rw [if_pos (Set.mem_Iio.mp hs)]) htx
              rwa [← htx] at hd
            · have hge : q ≤ t := not_lt.mp hlt
              have htx : y t = y2 t := by dsimp only [y]; rw [if_neg hlt]
              have hd := (hy2_d t ⟨hge, ht.2⟩).congr_of_eventuallyEq
                (by filter_upwards [self_mem_nhdsWithin] with s hs; dsimp only [y]; rw [if_neg (not_lt.mpr (hge.trans hs))]) htx
              rwa [← htx] at hd
          exact ⟨y, hy_c, hy_0, hy_n, hy_d⟩
    have hL_tail : L.tail ≠ [] := by
      have ha_in : a ∈ pts := by simp [pts]
      have hb_in : b ∈ pts := by simp [pts]
      cases hL : L with
      | nil => have := (hL_mem a).mpr ha_in; simp [hL] at this
      | cons hd tl =>
        have hhd_le : ∀ t ∈ pts, hd ≤ t := fun t ht => by
          have hm := (hL_mem t).mpr ht; rw [hL] at hm
          rcases List.mem_cons.mp hm with rfl | htl; exact le_rfl
          exact le_of_lt ((List.pairwise_cons.mp (hL ▸ hL_sorted)).1 t htl)
        have ha_ge : ∀ t ∈ pts, a ≤ t := fun t ht => by
          simp only [pts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at ht
          rcases ht with ((rfl | rfl) | ⟨_, h1, _⟩) | ⟨_, h1, _⟩ <;> linarith
        have hhd_a : hd = a := le_antisymm (hhd_le a ha_in) (ha_ge hd ((hL_mem hd).mp (by simp [hL])))
        intro hnil
        have htl : tl = [] := by simpa using hnil
        have hm := (hL_mem b).mpr hb_in; rw [hL, htl] at hm; simp [hhd_a] at hm; linarith
    have hL_eq : ∃ rest, L = a :: rest := by
      cases hL : L with
      | nil => have := (hL_mem a).mpr (by simp [pts]); simp [hL] at this
      | cons hd tl =>
        have ha_ge : ∀ t ∈ pts, a ≤ t := fun t ht => by
          simp only [pts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at ht
          rcases ht with ((rfl | rfl) | ⟨_, h1, _⟩) | ⟨_, h1, _⟩ <;> linarith
        have hhd_le : hd ≤ a := by
          have hm := (hL_mem a).mpr (by simp [pts]); rw [hL] at hm
          rcases List.mem_cons.mp hm with rfl | htl; exact le_rfl
          exact le_of_lt ((List.pairwise_cons.mp (hL ▸ hL_sorted)).1 a htl)
        exact ⟨tl, by rw [le_antisymm hhd_le (ha_ge hd ((hL_mem hd).mp (by simp [hL])))]⟩
    obtain ⟨rest, hL_cons⟩ := hL_eq
    have hrest_sort : List.Pairwise (· < ·) rest := (List.pairwise_cons.mp (hL_cons ▸ hL_sorted)).2
    have hrest_ne : rest ≠ [] := by intro h; apply hL_tail; rw [hL_cons, h]; rfl
    have hrest_mem : ∀ t ∈ rest, a < t ∧ t ≤ b := fun t ht => by
      have hgt : a < t := (List.pairwise_cons.mp (hL_cons ▸ hL_sorted)).1 t ht
      have htp : t ∈ pts := (hL_mem t).mp (by simp [hL_cons, ht])
      have hle : t ≤ b := by
        simp only [pts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at htp
        rcases htp with ((rfl | rfl) | ⟨_, _, h2⟩) | ⟨_, _, h2⟩ <;> linarith
      exact ⟨hgt, hle⟩
    have hrest_last : rest.getLast? = some b := by
      have hlast_mem : rest.getLast hrest_ne ∈ rest := List.getLast_mem hrest_ne
      have hle_b := (hrest_mem _ hlast_mem).2
      have hge : ∀ t ∈ rest, t ≤ rest.getLast hrest_ne := fun t ht => by
        rw [List.getLast_eq_getElem]
        have hidx := List.mem_iff_getElem.mp ht; obtain ⟨i, hi, rfl⟩ := hidx
        rcases eq_or_lt_of_le (Nat.le_pred_of_lt hi) with heq | hlt
        · simp [heq]
        · exact le_of_lt (List.pairwise_iff_getElem.mp hrest_sort i (rest.length - 1) hi (by omega) hlt)
      have hb_rest : b ∈ rest := by
        have hm := (hL_mem b).mpr (by simp [pts]); rw [hL_cons] at hm
        exact (List.mem_cons.mp hm).resolve_left (ne_of_gt hab)
      have heq : rest.getLast hrest_ne = b := le_antisymm hle_b (hge b hb_rest)
      rw [List.getLast?_eq_some_getLast hrest_ne, heq]
    have hno_between : ∀ (u v : ℝ), (u, v) ∈ L.zip L.tail → ∀ t ∈ Set.Ioo u v, t ∉ pts := by
      intro u v huv t ht htp
      have htm : t ∈ L := (hL_mem t).mpr htp
      obtain ⟨i, hi, hpair⟩ := List.mem_iff_getElem.mp huv
      have hlen : (L.zip L.tail).length = L.length - 1 := by simp [List.length_zip, List.length_tail]
      have hi1 : i + 1 < L.length := by omega
      have hu : u = L[i] := by
        have := congrArg Prod.fst hpair; simpa [List.getElem_zip] using this.symm
      have hv : v = L[i + 1] := by
        have := congrArg Prod.snd hpair; simpa [List.getElem_zip, List.getElem_tail] using this.symm
      obtain ⟨j, hj, htj⟩ := List.mem_iff_getElem.mp htm
      have hgt_i : i < j := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · linarith [ht.1, hu, htj]
        · linarith [ht.1, hu, htj, List.pairwise_iff_getElem.mp hL_sorted j i hj (by omega) hlt]
      have hlt_i1 : j < i + 1 := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hlt
        · linarith [ht.2, hv, htj]
        · linarith [ht.2, hv, htj, List.pairwise_iff_getElem.mp hL_sorted (i + 1) j hi1 hj hlt]
      omega
    exact hlist rest hrest_sort a ya le_rfl hab hya hrest_mem hrest_ne hrest_last
      (fun q₁ q₂ hm => hno_between q₁ q₂ (by
        cases hrest : rest with
        | nil => exact (hrest_ne hrest).elim
        | cons r1 r2 =>
          rw [hL_cons, hrest]
          rw [hrest] at hm
          simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hm ⊢
          exact Or.inr hm))
      (fun t ht => by
        cases rest with
        | nil => exact (hrest_ne rfl).elim
        | cons q1 _ => exact hno_between a q1 (by simp [hL_cons, List.zip_cons_cons]) t (by simpa using ht))
  -- Concatenate [k, k+1] pieces for k = 0, 1, 2, ...
  let nextSeg : (k : ℕ) → (prev : {x : ℝ → Fin n → ℝ // ContinuousOn x (Set.Icc 0 (k : ℝ)) ∧ x 0 = x₀ ∧ ‖x (k : ℝ)‖ ≤ ‖x₀‖ ∧
      ∀ t ∈ Set.Ico 0 (k : ℝ), HasDerivWithinAt x (protocol2 (A t) (α t) (x t)) (Set.Ici t) t}) →
      {x : ℝ → Fin n → ℝ // ContinuousOn x (Set.Icc 0 ((k + 1 : ℕ) : ℝ)) ∧ x 0 = x₀ ∧ ‖x ((k + 1 : ℕ) : ℝ)‖ ≤ ‖x₀‖ ∧
      (∀ t ∈ Set.Ico 0 ((k + 1 : ℕ) : ℝ), HasDerivWithinAt x (protocol2 (A t) (α t) (x t)) (Set.Ici t) t) ∧
      ∀ t ∈ Set.Icc 0 (k : ℝ), x t = prev.1 t} := by
    intro k ⟨xk, hxc, hx0, hxn, hxd⟩
    have hex := hstep_N (k : ℝ) ((k + 1 : ℕ) : ℝ) (xk (k : ℝ)) (Nat.cast_nonneg k) (by push_cast; linarith) hxn
    let y := Classical.choose hex
    have ⟨hyc, hy0, hyn, hyd⟩ := Classical.choose_spec hex
    let x : ℝ → Fin n → ℝ := fun t => if t ≤ (k : ℝ) then xk t else y t
    have hxc' : ContinuousOn x (Set.Icc 0 ((k + 1 : ℕ) : ℝ)) := by
      have h1 : ContinuousOn x (Set.Icc 0 (k : ℝ)) := hxc.congr fun t ht => by simp [x, ht.2]
      have h2 : ContinuousOn x (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := hyc.congr fun t ht => by
        by_cases hle : t ≤ (k : ℝ)
        · have heq : t = (k : ℝ) := le_antisymm hle ht.1; rw [heq]; dsimp only [x]; rw [if_pos le_rfl, hy0]
        · dsimp only [x]; rw [if_neg hle]
      rw [show Set.Icc (0 : ℝ) ((k + 1 : ℕ) : ℝ) = Set.Icc 0 (k : ℝ) ∪ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) by
        ext t; constructor
        · intro ht; by_cases hle : t ≤ (k : ℝ); exact Or.inl ⟨ht.1, hle⟩; exact Or.inr ⟨le_of_not_ge hle, ht.2⟩
        · rintro (ht | ht); exact ⟨ht.1, ht.2.trans (by push_cast; linarith)⟩; exact ⟨(Nat.cast_nonneg k).trans ht.1, ht.2⟩]
      exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    have hxd' : ∀ t ∈ Set.Ico 0 ((k + 1 : ℕ) : ℝ), HasDerivWithinAt x (protocol2 (A t) (α t) (x t)) (Set.Ici t) t := by
      intro t ht
      by_cases hlt : t < (k : ℝ)
      · have htx : x t = xk t := by dsimp only [x]; rw [if_pos (le_of_lt hlt)]
        have hdt := (hxd t ⟨ht.1, hlt⟩).congr_of_eventuallyEq
          (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs; dsimp only [x]; rw [if_pos (le_of_lt hs)]) htx
        rwa [← htx] at hdt
      · have hge : (k : ℝ) ≤ t := not_lt.mp hlt
        have htx : x t = y t := by
          by_cases hle : t ≤ (k : ℝ)
          · have heq : t = (k : ℝ) := le_antisymm hle hge; rw [heq]; dsimp only [x]; rw [if_pos le_rfl]; exact hy0.symm
          · dsimp only [x]; rw [if_neg hle]
        have heq_f : ∀ s ∈ Set.Ici t, x s = y s := fun s hs => by
          by_cases hle : s ≤ (k : ℝ)
          · have heq : s = (k : ℝ) := le_antisymm hle (hge.trans hs); rw [heq]; dsimp only [x]; rw [if_pos le_rfl]; exact hy0.symm
          · dsimp only [x]; rw [if_neg hle]
        have hdt := (hyd t ⟨hge, ht.2⟩).congr_of_eventuallyEq
          (by filter_upwards [self_mem_nhdsWithin] with s hs; exact heq_f s hs) htx
        exact hdt.congr_deriv (congrArg (protocol2 (A t) (α t)) htx.symm)
    have hx_end : x ((k + 1 : ℕ) : ℝ) = y ((k + 1 : ℕ) : ℝ) := by dsimp only [x]; rw [if_neg (by push_cast; linarith)]
    exact ⟨x, hxc', by dsimp only [x]; rw [if_pos (Nat.cast_nonneg k), hx0],
      hx_end.symm ▸ hyn _ ⟨by push_cast; linarith, le_rfl⟩, hxd',
      fun t ht => by dsimp only [x]; rw [if_pos ht.2]⟩
  let chain : (k : ℕ) → {x : ℝ → Fin n → ℝ // ContinuousOn x (Set.Icc 0 (k : ℝ)) ∧ x 0 = x₀ ∧ ‖x (k : ℝ)‖ ≤ ‖x₀‖ ∧
      ∀ t ∈ Set.Ico 0 (k : ℝ), HasDerivWithinAt x (protocol2 (A t) (α t) (x t)) (Set.Ici t) t} :=
    Nat.rec ⟨fun _ => x₀, continuousOn_const, rfl, le_rfl, fun _ ht => by exfalso; have h1 := ht.1; have h2 := ht.2; norm_num at h2; linarith⟩
      (fun k prev => let s := nextSeg k prev; ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1⟩)
  have hagree : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → ∀ t ∈ Set.Icc 0 (k₁ : ℝ), (chain k₂).1 t = (chain k₁).1 t := by
    intro k₁ k₂ h12; induction h12 with
    | refl => intro _ _; rfl
    | @step m hm ih => intro t ht; exact ((nextSeg m (chain m)).2.2.2.2.2 t ⟨ht.1, ht.2.trans (Nat.cast_le.mpr hm)⟩).trans (ih t ht)
  let x : ℝ → Fin n → ℝ := fun t => (chain (Nat.ceil t + 1)).1 t
  have hx_eq : ∀ k : ℕ, ∀ t ∈ Set.Icc 0 (k : ℝ), x t = (chain k).1 t := fun k t ht => by
    set m := Nat.ceil t + 1
    rcases le_total k m with hkm | hmk
    · exact hagree k m hkm t ht
    · exact (hagree m k hmk t ⟨ht.1, by have := Nat.le_ceil t; push_cast [m]; linarith⟩).symm
  refine ⟨x, ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    set k := Nat.ceil t + 1
    have hlt : t < (k : ℝ) := by have := Nat.le_ceil t; push_cast [k]; linarith
    have hc := (chain k).2.1.congr (fun s hs => hx_eq k s hs)
    exact (hc t ⟨ht, le_of_lt hlt⟩).mono_of_mem_nhdsWithin (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs1 hs2
      exact ⟨hs1, le_of_lt hs2⟩)
  · intro t ht
    set k := Nat.ceil t + 1
    have hlt : t < (k : ℝ) := by have := Nat.le_ceil t; push_cast [k]; linarith
    refine ((chain k).2.2.2.2 t ⟨ht, hlt⟩).congr_of_eventuallyEq ?_ (hx_eq k t ⟨ht, le_of_lt hlt⟩)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs1 hs2
    exact hx_eq k s ⟨le_trans ht hs1, le_of_lt hs2⟩
  · rw [hx_eq 0 0 ⟨le_rfl, by simp⟩]; exact (chain 0).2.2.1

theorem prove_claim_17 : claim_17 := by
  intro n hn A α hApw hαpw hAfin hαfin hA hα x₀
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hex := peano_switching_protocol2_exists hn A α hApw hαpw
    (fun t ht => (hA t ht).1) (fun t ht i j => ⟨(hα t ht i j).1, (hα t ht i j).2.1⟩) x₀
  refine ⟨hex, ?_⟩
  intro x hx hx0
  have havg : ∀ t : ℝ, 0 ≤ t → ∑ i : Fin n, x t i = ∑ i : Fin n, x₀ i := by
    have hconst := constant_of_hasDerivWithinAt_zero
      (continuousOn_sum_univ Finset.univ fun i _ => (continuous_apply i).comp_continuousOn hx.1)
      (fun t ht => by
        have hd := HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t (hx.2 t ht)
        have hz : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, A t i j * sigPow (α t i j) (x t j - x t i) = 0 :=
          calc ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, A t i j * sigPow (α t i j) (x t j - x t i)
            = ∑ i : Fin n, ∑ j : Fin n, A t i j * sigPow (α t i j) (x t j - x t i) :=
              Finset.sum_congr rfl fun i _ => by rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp [sigPow_zero]
          _ = 0 := symm_sigPow_sum_zero (fun i j => A t i j) (α t) (x t) (hA t ht).1
                (fun i j => by have := congrArg (fun M => M i j) (hA t ht).2.2.1; simpa [Matrix.transpose_apply] using this.symm)
                (fun i j _ _ => (hα t ht i j).2.2)
        exact (hd.congr (fun _ _ => rfl) rfl).congr_deriv hz)
    intro t ht
    have hct : ∑ i : Fin n, x t i = ∑ i : Fin n, x 0 i := hconst t ht
    rw [hct, hx0]
  have hmax := max_antitoneOn_of_right_deriv hn x (fun t => protocol2 (A t) (α t) (x t))
    hx.1 hx.2 (fun t ht i hi => protocol2_max_nonpos (hA t ht).1 (x t) i hi)
  have hmin := min_monotoneOn_of_right_deriv hn x (fun t => protocol2 (A t) (α t) (x t))
    hx.1 hx.2 (fun t ht i hi => protocol2_min_nonneg (hA t ht).1 (x t) i hi)
  set M₀ := Finset.univ.sup' Finset.univ_nonempty (fun j => x₀ j)
  set m₀ := Finset.univ.inf' Finset.univ_nonempty (fun j => x₀ j)
  set B := M₀ - m₀ + 1
  have hB : 0 < B := by
    obtain ⟨i⟩ := (inferInstance : Nonempty (Fin n))
    linarith [Finset.inf'_le (fun j => x₀ j) (Finset.mem_univ i), Finset.le_sup' (fun j => x₀ j) (Finset.mem_univ i)]
  have hdx : ∀ t : ℝ, 0 ≤ t → ∀ i j : Fin n, |x t j - x t i| ≤ B := fun t ht i j => by
    have hhi : x t j ≤ M₀ := (Finset.le_sup' (fun k => x t k) (Finset.mem_univ j)).trans (by simpa [hx0] using hmax (Set.mem_Ici.mpr le_rfl) ht ht)
    have hlo : m₀ ≤ x t i := (by simpa [hx0] using hmin (Set.mem_Ici.mpr le_rfl) ht ht : m₀ ≤ _).trans (Finset.inf'_le (fun k => x t k) (Finset.mem_univ i))
    have hhi2 : x t i ≤ M₀ := (Finset.le_sup' (fun k => x t k) (Finset.mem_univ i)).trans (by simpa [hx0] using hmax (Set.mem_Ici.mpr le_rfl) ht ht)
    have hlo2 : m₀ ≤ x t j := (by simpa [hx0] using hmin (Set.mem_Ici.mpr le_rfl) ht ht : m₀ ≤ _).trans (Finset.inf'_le (fun k => x t k) (Finset.mem_univ j))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Finite set of pairs (A(t), α(t)) for t ≥ 0
  let S_pair : Set (Matrix (Fin n) (Fin n) ℝ × (Fin n → Fin n → ℝ)) := (fun t => (A t, α t)) '' Set.Ici 0
  have hS_fin : S_pair.Finite := (hAfin.prod hαfin).subset fun _ ⟨t, ht, h⟩ => by
    subst h; exact ⟨⟨t, ht, rfl⟩, ⟨t, ht, rfl⟩⟩
  let Fset : Finset (Matrix (Fin n) (Fin n) ℝ × (Fin n → Fin n → ℝ)) := hS_fin.toFinset
  have hF_ne : Fset.Nonempty := ⟨(A 0, α 0), hS_fin.mem_toFinset.mpr ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩⟩
  let α₀ := Fset.sup' hF_ne fun p => (Finset.univ : Finset (Fin n × Fin n)).sup' Finset.univ_nonempty (fun e => p.2 e.1 e.2)
  have hα0_pos : 0 < α₀ := by
    have h0 : (A 0, α 0) ∈ Fset := hS_fin.mem_toFinset.mpr ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩
    have h1 := (hα 0 le_rfl ⟨0, hn⟩ ⟨0, hn⟩).1
    have h2 : α 0 ⟨0, hn⟩ ⟨0, hn⟩ ≤ (Finset.univ : Finset (Fin n × Fin n)).sup' Finset.univ_nonempty (fun e => α 0 e.1 e.2) :=
      Finset.le_sup' (fun e : Fin n × Fin n => α 0 e.1 e.2) (Finset.mem_univ (⟨0, hn⟩, ⟨0, hn⟩))
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2)
      (Finset.le_sup' (fun p => (Finset.univ : Finset (Fin n × Fin n)).sup' Finset.univ_nonempty (fun e => p.2 e.1 e.2)) h0)
  have hα0_lt : α₀ < 1 := by
    obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup' hF_ne (fun p => (Finset.univ : Finset (Fin n × Fin n)).sup' Finset.univ_nonempty (fun e => p.2 e.1 e.2))
    obtain ⟨t, ht, rfl⟩ := hS_fin.mem_toFinset.mp hp
    obtain ⟨e, _, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun e : Fin n × Fin n => α t e.1 e.2)
    change Fset.sup' hF_ne (fun p => (Finset.univ : Finset (Fin n × Fin n)).sup' Finset.univ_nonempty (fun e => p.2 e.1 e.2)) < 1
    rw [hpeq, he]; exact (hα t ht e.1 e.2).2.1
  set κ := (∑ i : Fin n, x₀ i) / (n : ℝ)
  have hK_each : ∀ p ∈ Fset, ∃ Kp : ℝ, 0 < Kp ∧
      ∀ z : Fin n → ℝ, (∑ i : Fin n, (1 : ℝ) * z i = κ * ∑ _i : Fin n, (1 : ℝ)) →
      (∀ i j : Fin n, |z j - z i| ≤ B) →
      Kp * ((1 / 2 : ℝ) * ∑ i : Fin n, (1 : ℝ) * (z i - κ) ^ 2) ^ ((1 + α₀) / 2) ≤
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (1 : ℝ) * p.1 i j * |z j - z i| ^ (1 + p.2 i j) := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := hS_fin.mem_toFinset.mp hp
    exact detail_balanced_protocol2_decay (hA t ht).1 (hA t ht).2.2.2 (fun _ => one_pos)
      (fun i j => by have := congrArg (fun M => M i j) (hA t ht).2.2.1; simpa [Matrix.transpose_apply] using this.symm)
      (fun i j => ⟨(hα t ht i j).1, (hα t ht i j).2.1⟩)
      (fun i j _ _ => (hα t ht i j).2.2)
      (fun i j => (Finset.le_sup' (fun e : Fin n × Fin n => α t e.1 e.2) (Finset.mem_univ (i, j))).trans
        (Finset.le_sup' (fun p => (Finset.univ : Finset (Fin n × Fin n)).sup' Finset.univ_nonempty (fun e => p.2 e.1 e.2)) hp))
      hα0_lt hB
  choose Kof hKof_pos hKof_ineq using hK_each
  let Kmin := Fset.inf' hF_ne fun p => if hp : p ∈ Fset then Kof p hp else 1
  have hKmin_pos : 0 < Kmin := by
    obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_inf' hF_ne (fun p => if hp : p ∈ Fset then Kof p hp else 1)
    change 0 < Fset.inf' hF_ne (fun p => if hp : p ∈ Fset then Kof p hp else 1)
    rw [hpeq]; simp [hp, hKof_pos p hp]
  let V3 : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ∑ i : Fin n, (x t i - κ) ^ 2
  let d3 : ℝ → ℝ := fun t => -(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A t i j * |x t j - x t i| ^ (1 + α t i j)
  have hV3_d : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt V3 (d3 t) (Set.Ici t) t := by
    intro t ht
    have hd := HasDerivWithinAt.const_mul (1 / 2 : ℝ) (HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t (hx.2 t ht)).sub_const κ).pow 2)
    refine (hd.congr (fun _ _ => rfl) rfl).congr_deriv ?_
    have hsum : ∑ i : Fin n, 2 * (x t i - κ) ^ 1 * protocol2 (A t) (α t) (x t) i =
        2 * ∑ i : Fin n, ∑ j : Fin n, A t i j * (x t i - κ) * sigPow (α t i j) ((x t j - κ) - (x t i - κ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [pow_one, protocol2]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [sub_self, sigPow_zero, mul_zero, zero_add, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [show (x t j - κ) - (x t i - κ) = x t j - x t i by ring]; ring
    change (1 / 2 : ℝ) * ∑ i : Fin n, 2 * (x t i - κ) ^ 1 * protocol2 (A t) (α t) (x t) i = d3 t
    rw [hsum, symm_sigPow_sum_eq (fun i j => A t i j) (α t) (fun i => x t i - κ) (hA t ht).1
      (fun i j => by have := congrArg (fun M => M i j) (hA t ht).2.2.1; simpa [Matrix.transpose_apply] using this.symm)
      (fun i j _ _ => (hα t ht i j).2.2) (fun i j => (hα t ht i j).1)]
    have hc' : ∑ i : Fin n, ∑ j : Fin n, A t i j * |(x t j - κ) - (x t i - κ)| ^ (1 + α t i j) =
        ∑ i : Fin n, ∑ j : Fin n, A t i j * |x t j - x t i| ^ (1 + α t i j) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [show (x t j - κ) - (x t i - κ) = x t j - x t i by ring]
    rw [hc']; dsimp only [d3]; ring
  have hV3_c : ContinuousOn V3 (Set.Ici 0) :=
    continuousOn_const.mul (continuousOn_sum_univ Finset.univ fun i _ =>
      (((continuous_apply i).comp_continuousOn hx.1).sub continuousOn_const).pow 2)
  obtain ⟨tStar, htStar, _, _, hzero⟩ := finite_time_lyapunov_right V3 d3 Kmin ((1 + α₀) / 2)
    hKmin_pos (by linarith) (by linarith)
    (fun t _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    hV3_c hV3_d
    (fun t ht => by
      have hp : (A t, α t) ∈ Fset := hS_fin.mem_toFinset.mpr ⟨t, ht, rfl⟩
      have hK_le : Kmin ≤ Kof (A t, α t) hp := by
        have := Finset.inf'_le (fun p => if hp : p ∈ Fset then Kof p hp else 1) hp
        simpa [hp] using this
      have hi := hKof_ineq (A t, α t) hp (x t)
        (by simp [havg t ht, κ, div_mul_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]) (hdx t ht)
      simp only [one_mul] at hi
      have hV3_nn : 0 ≤ (V3 t) ^ ((1 + α₀) / 2) :=
        Real.rpow_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _
      have := mul_le_mul_of_nonneg_right hK_le hV3_nn
      dsimp only [d3, V3]; linarith)
  have hall : ∀ t : ℝ, tStar ≤ t → ∀ j : Fin n, x t j = κ := fun t ht j => by
    have hsum0 : ∑ i : Fin n, (x t i - κ) ^ 2 = 0 := by
      have hz : (1 / 2 : ℝ) * ∑ i : Fin n, (x t i - κ) ^ 2 = 0 := hzero t ht
      linarith
    have hsq0 : (x t j - κ) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 j (Finset.mem_univ j)
    have hsub0 : x t j - κ = 0 := sq_eq_zero_iff.mp hsq0
    linarith
  refine ⟨fun j k => tendsto_const_nhds.congr' ?_, tStar, htStar, hall⟩
  filter_upwards [Filter.eventually_ge_atTop tStar] with t ht
  simp [hall t ht j, hall t ht k]

end Audit.A8194
