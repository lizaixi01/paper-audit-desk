import Mathlib

set_option autoImplicit false

namespace Audit.A1671

open Classical

/-- Degree matrix D(G) of a finite simple graph on Fin n. -/
noncomputable def matDeg {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun v => (G.degree v : ℝ))

/-- Adjacency matrix A(G) of a finite simple graph on Fin n. -/
noncomputable def matAdj {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  G.adjMatrix ℝ

/-- Signless Laplacian matrix Q(G) = D(G) + A(G). -/
noncomputable def matQ {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  matDeg G + matAdj G

/-- Convex combination matrix A_alpha(G) = alpha * D(G) + (1 - alpha) * A(G). -/
noncomputable def matAα {n : ℕ} (G : SimpleGraph (Fin n)) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  α • matDeg G + (1 - α) • matAdj G

/-- Spectral radius of a real square matrix: max modulus of its complex eigenvalues. -/
noncomputable def spectralRadius {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ μ : ℂ, (M.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ ∧ r = ‖μ‖}

/-- Largest real eigenvalue of a real square matrix. -/
noncomputable def largestEig {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {μ : ℝ | M.charpoly.IsRoot μ}

/-- Unit Euclidean eigenvector relation M *ᵥ x = μ • x with sum x_i^2 = 1. -/
def IsUnitEigenvector {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) (x : Fin n → ℝ) : Prop :=
  (∑ i : Fin n, x i ^ 2 = 1) ∧ Matrix.mulVec M x = μ • x

/-- Star graph K_{1, n-1} on Fin n with center 0. -/
def starGraph (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => u.val = 0 ∧ v.val ≠ 0)

/-- Graph H obtained from G by deleting edge {u, v} and adding edge {u, w}. -/
def swapEdge {n : ℕ} (G : SimpleGraph (Fin n)) (u v w : Fin n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun a b =>
    (G.Adj a b ∧ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))) ∨ (a = u ∧ b = w))

/-- Predicate for a generalized Bethe tree B_k on k >= 2 levels with degree sequence d. -/
def IsGenBetheTree {n : ℕ} (T : SimpleGraph (Fin n)) (root : Fin n) (k : ℕ) (d : Fin k → ℕ) :
    Prop :=
  2 ≤ k ∧ T.IsTree ∧
    (∀ v : Fin n, T.dist root v < k) ∧
    (∃ v : Fin n, T.dist root v = k - 1) ∧
    (∀ v : Fin n, ∀ h : k - 1 - T.dist root v < k,
      T.degree v = d ⟨k - 1 - T.dist root v, h⟩)

/-- Number of vertices at level k - j (corresponding to n_{j+1} in 1-based indexing). -/
noncomputable def levelCount {n : ℕ} (T : SimpleGraph (Fin n)) (root : Fin n)
    (k : ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun v : Fin n => T.dist root v = k - 1 - j)).card

/-- Recurrence polynomials P_j(X) from Definition 4, indexed by j : ℕ. -/
noncomputable def polyP (k : ℕ) (d : Fin k → ℕ) (m : ℕ → ℝ) (α : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X - Polynomial.C α
  | j + 2 =>
    let dj : ℝ := if h : j + 1 < k then (d ⟨j + 1, h⟩ : ℝ) else 0
    (Polynomial.X - Polynomial.C (α * dj)) * polyP k d m α (j + 1) -
      Polynomial.C ((1 - α) ^ 2 * m j) * polyP k d m α j

/-- Symmetric tridiagonal matrix T_j (leading j x j principal submatrix of T_k) from Definition 6. -/
noncomputable def tridiagT (k : ℕ) (d : Fin k → ℕ) (α : ℝ) (j : ℕ) : Matrix (Fin j) (Fin j) ℝ :=
  Matrix.of (fun r c : Fin j =>
    if r.val = c.val then
      if hr : r.val < k then α * (d ⟨r.val, hr⟩ : ℝ) else 0
    else if r.val + 1 = c.val then
      if hr2 : r.val + 1 < k then
        if r.val + 1 = k - 1 then (1 - α) * Real.sqrt (d ⟨r.val + 1, hr2⟩ : ℝ)
        else (1 - α) * Real.sqrt ((d ⟨r.val + 1, hr2⟩ : ℝ) - 1)
      else 0
    else if c.val + 1 = r.val then
      if hc2 : c.val + 1 < k then
        if c.val + 1 = k - 1 then (1 - α) * Real.sqrt (d ⟨c.val + 1, hc2⟩ : ℝ)
        else (1 - α) * Real.sqrt ((d ⟨c.val + 1, hc2⟩ : ℝ) - 1)
      else 0
    else 0)

/-- Predicate for a Bethe tree B(d, k) on k >= 2 levels with root degree d >= 1. -/
def IsBetheTree {n : ℕ} (T : SimpleGraph (Fin n)) (root : Fin n) (d k : ℕ) : Prop :=
  2 ≤ k ∧ 1 ≤ d ∧ T.IsTree ∧
    (∀ v : Fin n, T.dist root v < k) ∧
    (∃ v : Fin n, T.dist root v = k - 1) ∧
    T.degree root = d ∧
    (∀ v : Fin n, 0 < T.dist root v → T.dist root v < k - 1 → T.degree v = d + 1) ∧
    (∀ v : Fin n, T.dist root v = k - 1 → T.degree v = 1)

/-- Symmetric tridiagonal matrix T_j for the Bethe tree B(d, k) in Corollary 9. -/
noncomputable def betheTridiag (d k : ℕ) (α : ℝ) (j : ℕ) : Matrix (Fin j) (Fin j) ℝ :=
  Matrix.of (fun r c : Fin j =>
    if r.val = c.val then
      if r.val = 0 then α
      else if r.val + 1 = k then α * (d : ℝ)
      else α * ((d : ℝ) + 1)
    else if r.val + 1 = c.val ∨ c.val + 1 = r.val then
      (1 - α) * Real.sqrt (d : ℝ)
    else 0)

/-- Theorem 1: upper bound on spectral radius of A_alpha(T_Delta) for a tree of max degree Delta. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (T : SimpleGraph (Fin n)) (α : ℝ),
    2 ≤ n → T.IsTree → 0 ≤ α → α ≤ 1 →
    let Δ := T.maxDegree
    spectralRadius (matAα T α) < α * (Δ : ℝ) + 2 * (1 - α) * Real.sqrt ((Δ : ℝ) - 1)

/-- Theorem 2: upper bound on spectral radius of A_alpha(T) for a tree of order n, and equality iff star. -/
def claim_2 : Prop :=
  ∀ (n : ℕ) (T : SimpleGraph (Fin n)) (α : ℝ),
    2 ≤ n → T.IsTree → 0 ≤ α → α ≤ 1 →
    let rhs := (α * (n : ℝ) + Real.sqrt (α ^ 2 * (n : ℝ) ^ 2 + 4 * ((n : ℝ) - 1) * (1 - 2 * α))) / 2
    spectralRadius (matAα T α) ≤ rhs ∧
    (spectralRadius (matAα T α) = rhs ↔ Nonempty (T ≃g starGraph n))

/-- Theorem 3: lower bound on spectral radius of A_alpha(G) for connected graphs of order n, and equality iff P_n. -/
def claim_3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (α : ℝ),
    1 ≤ n → G.Connected → 0 ≤ α → α ≤ 1 →
    spectralRadius (matAα (SimpleGraph.pathGraph n) α) ≤ spectralRadius (matAα G α) ∧
    (spectralRadius (matAα G α) = spectralRadius (matAα (SimpleGraph.pathGraph n) α) ↔
      Nonempty (G ≃g SimpleGraph.pathGraph n))

/-- Theorem 5: characteristic polynomial of A_alpha(B_k) for a generalized Bethe tree B_k. -/
def claim_4 : Prop :=
  ∀ (n k : ℕ) (T : SimpleGraph (Fin n)) (root : Fin n) (d : Fin k → ℕ) (α : ℝ),
    IsGenBetheTree T root k d → 0 ≤ α → α ≤ 1 →
    let m : ℕ → ℝ := fun j => (levelCount T root k j : ℝ) / (levelCount T root k (j + 1) : ℝ)
    (matAα T α).charpoly =
      polyP k d m α k * ∏ j ∈ Finset.range (k - 1),
        polyP k d m α (j + 1) ^ (levelCount T root k j - levelCount T root k (j + 1))

/-- Lemma 7: characteristic polynomial of T_j equals P_j for alpha in [0, 1). -/
def claim_5 : Prop :=
  ∀ (n k : ℕ) (T : SimpleGraph (Fin n)) (root : Fin n) (d : Fin k → ℕ) (α : ℝ),
    IsGenBetheTree T root k d → 0 ≤ α → α < 1 →
    let m : ℕ → ℝ := fun j => (levelCount T root k j : ℝ) / (levelCount T root k (j + 1) : ℝ)
    ∀ j : Fin k, (tridiagT k d α (j.val + 1)).charpoly = polyP k d m α (j.val + 1)

/-- Theorem 8: spectrum, eigenvalue multiplicities, and largest eigenvalue of A_alpha(B_k). -/
def claim_6 : Prop :=
  ∀ (n k : ℕ) (T : SimpleGraph (Fin n)) (root : Fin n) (d : Fin k → ℕ) (α : ℝ),
    1 ≤ n → IsGenBetheTree T root k d → 0 ≤ α → α < 1 →
    (matAα T α).charpoly.roots =
      (tridiagT k d α k).charpoly.roots +
        ∑ j ∈ Finset.range (k - 1),
          (levelCount T root k j - levelCount T root k (j + 1)) •
            (tridiagT k d α (j + 1)).charpoly.roots ∧
    largestEig (tridiagT k d α k) = largestEig (matAα T α)

/-- Corollary 9: spectrum, multiplicities, and largest eigenvalue of A_alpha(B(d, k)). -/
def claim_7 : Prop :=
  ∀ (n d k : ℕ) (T : SimpleGraph (Fin n)) (root : Fin n) (α : ℝ),
    1 ≤ n → IsBetheTree T root d k → 0 ≤ α → α < 1 →
    (matAα T α).charpoly.roots =
      (betheTridiag d k α k).charpoly.roots +
        ∑ j ∈ Finset.range (k - 1),
          (d ^ (k - 2 - j) * (d - 1)) • (betheTridiag d k α (j + 1)).charpoly.roots ∧
    largestEig (betheTridiag d k α k) = largestEig (matAα T α)

/-- Proposition 10: strict eigenvalue increase under edge rotation when Rayleigh quotient does not drop. -/
def claim_8 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (α : ℝ) (u v w : Fin n) (x : Fin n → ℝ),
    1 ≤ n → 0 ≤ α → α < 1 → G.Adj u v → ¬ G.Adj u w → u ≠ w →
    let Aα := matAα G α
    let H := swapEdge G u v w
    let lam0 := largestEig Aα
    IsUnitEigenvector Aα lam0 x → 0 < x u →
    dotProduct x (Matrix.mulVec Aα x) ≤ dotProduct x (Matrix.mulVec (matAα H α) x) →
    lam0 < largestEig (matAα H α)

/-- Proposition 11: bounds rho(A(G)) <= rho(A_alpha(G)) <= Delta and equality case. -/
def claim_9 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (α : ℝ),
    1 ≤ n → 0 ≤ α → α ≤ 1 →
    let Δ := G.maxDegree
    spectralRadius (matAdj G) ≤ spectralRadius (matAα G α) ∧
    spectralRadius (matAα G α) ≤ (Δ : ℝ) ∧
    (spectralRadius (matAα G α) = (Δ : ℝ) → α = 1 ∨ G.IsRegularOfDegree Δ)

/-- Proposition 12: monotonicity and symmetry of a nonnegative unit eigenvector of A_alpha(P_n). -/
def claim_10 : Prop :=
  ∀ (n : ℕ) (α : ℝ) (x : Fin n → ℝ),
    1 ≤ n → 0 ≤ α → α < 1 →
    (∀ i : Fin n, 0 ≤ x i) →
    IsUnitEigenvector (matAα (SimpleGraph.pathGraph n) α)
      (spectralRadius (matAα (SimpleGraph.pathGraph n) α)) x →
    (∀ i : ℕ, ∀ h1 : i + 1 < (n + 1) / 2, ∀ h2 : i < n, ∀ h3 : i + 1 < n,
      x ⟨i, h2⟩ < x ⟨i + 1, h3⟩) ∧
    (Even n → ∀ h1 : n / 2 - 1 < n, ∀ h2 : n / 2 < n,
      x ⟨n / 2 - 1, h1⟩ = x ⟨n / 2, h2⟩)

/-- Proposition 13: Weyl-type upper bounds on rho(A_alpha(G)) and equality conditions. -/
def claim_11 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    1 ≤ n →
    let Δ := G.maxDegree
    (∀ α : ℝ, 0 ≤ α → α ≤ 1 / 2 →
      spectralRadius (matAα G α) ≤
        α * spectralRadius (matQ G) + (1 - 2 * α) * spectralRadius (matAdj G) ∧
      (G.Connected → ¬ G.IsRegularOfDegree Δ →
        (spectralRadius (matAα G α) =
          α * spectralRadius (matQ G) + (1 - 2 * α) * spectralRadius (matAdj G) ↔
          α = 0 ∨ α = 1 / 2))) ∧
    (∀ α : ℝ, 1 / 2 ≤ α → α ≤ 1 →
      spectralRadius (matAα G α) ≤
        (1 - α) * spectralRadius (matQ G) + (2 * α - 1) * (Δ : ℝ) ∧
      (G.Connected → ¬ G.IsRegularOfDegree Δ →
        (spectralRadius (matAα G α) =
          (1 - α) * spectralRadius (matQ G) + (2 * α - 1) * (Δ : ℝ) ↔
          α = 1 / 2 ∨ α = 1)))

/-- Lemma 14: rho(A_alpha(G)) + rho(A_{1-alpha}(G)) >= rho(Q(G)) and regularity conditions. -/
def claim_12 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (α : ℝ),
    1 ≤ n → 0 ≤ α → α ≤ 1 →
    spectralRadius (matQ G) ≤
      spectralRadius (matAα G α) + spectralRadius (matAα G (1 - α)) ∧
    (G.IsRegularOfDegree G.maxDegree →
      spectralRadius (matAα G α) + spectralRadius (matAα G (1 - α)) = spectralRadius (matQ G)) ∧
    (G.Connected → α ≠ 1 / 2 →
      spectralRadius (matAα G α) + spectralRadius (matAα G (1 - α)) = spectralRadius (matQ G) →
      G.IsRegularOfDegree G.maxDegree)

/-- Proposition 15: Weyl-type lower bounds on rho(A_alpha(G)) and equality conditions. -/
def claim_13 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    1 ≤ n →
    let Δ := G.maxDegree
    (∀ α : ℝ, 0 ≤ α → α ≤ 1 / 2 →
      (1 - α) * spectralRadius (matQ G) + (2 * α - 1) * (Δ : ℝ) ≤
        spectralRadius (matAα G α) ∧
      (G.Connected → ¬ G.IsRegularOfDegree Δ →
        (spectralRadius (matAα G α) =
          (1 - α) * spectralRadius (matQ G) + (2 * α - 1) * (Δ : ℝ) ↔
          α = 1 / 2))) ∧
    (∀ α : ℝ, 1 / 2 ≤ α → α ≤ 1 →
      α * spectralRadius (matQ G) + (1 - 2 * α) * spectralRadius (matAdj G) ≤
        spectralRadius (matAα G α) ∧
      (G.Connected → ¬ G.IsRegularOfDegree Δ →
        (spectralRadius (matAα G α) =
          α * spectralRadius (matQ G) + (1 - 2 * α) * spectralRadius (matAdj G) ↔
          α = 1 / 2)))

/-- Corollary 16: tight upper bound on rho(A_alpha(P_n)) for n >= 3. -/
def claim_14 : Prop :=
  ∀ (n : ℕ) (α : ℝ),
    3 ≤ n → 0 ≤ α → α ≤ 1 →
    let bound := if α < 1 / 2
      then 2 * α + 2 * (1 - α) * Real.cos (Real.pi / ((n : ℝ) + 1))
      else 2 * α + 2 * (1 - α) * Real.cos (Real.pi / (n : ℝ))
    spectralRadius (matAα (SimpleGraph.pathGraph n) α) ≤ bound ∧
    (spectralRadius (matAα (SimpleGraph.pathGraph n) α) = bound ↔
      α = 0 ∨ α = 1 / 2 ∨ α = 1)

/-- Corollary 17: tight lower bound on rho(A_alpha(P_n)) for n >= 3. -/
def claim_15 : Prop :=
  ∀ (n : ℕ) (α : ℝ),
    3 ≤ n → 0 ≤ α → α ≤ 1 →
    let bound := if α ≤ 1 / 2
      then 2 * α + 2 * (1 - α) * Real.cos (Real.pi / (n : ℝ))
      else 2 * α + 2 * α * Real.cos (Real.pi / (n : ℝ)) -
        2 * (2 * α - 1) * Real.cos (Real.pi / ((n : ℝ) + 1))
    bound ≤ spectralRadius (matAα (SimpleGraph.pathGraph n) α) ∧
    (spectralRadius (matAα (SimpleGraph.pathGraph n) α) = bound ↔ α = 1 / 2)

/-- Proposition 18: upper and lower bounds on rho(A_alpha(B(d, k))). -/
def claim_16 : Prop :=
  ∀ (n d k : ℕ) (T : SimpleGraph (Fin n)) (root : Fin n) (α : ℝ),
    1 ≤ n → IsBetheTree T root d k → 0 ≤ α → α ≤ 1 →
    spectralRadius (matAα T α) ≤
      α * ((d : ℝ) + 1) + 2 * (1 - α) * Real.sqrt (d : ℝ) * Real.cos (Real.pi / ((k : ℝ) + 1)) ∧
    α * ((d : ℝ) + 1) + 2 * (1 - α) * Real.sqrt (d : ℝ) * Real.cos (Real.pi / (k : ℝ)) -
      20 * α * Real.sqrt (d : ℝ) / (k : ℝ) ^ 3 < spectralRadius (matAα T α)

end Audit.A1671
