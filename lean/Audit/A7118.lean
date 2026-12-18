import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7118

open scoped BigOperators

/-- The i-th largest eigenvalue of the adjacency matrix of a finite simple graph. -/
noncomputable def eigVal {V : Type} [Fintype V] (G : SimpleGraph V)
    (i : Fin (Fintype.card V)) : ℝ :=
  letI := Classical.decEq V
  letI := Classical.decRel G.Adj
  (G.isHermitian_adjMatrix (R := ℝ)).eigenvalues₀ i

/-- The eigenvalues of the adjacency matrix, in non-increasing order. -/
noncomputable def eigList {V : Type} [Fintype V] (G : SimpleGraph V) : List ℝ :=
  List.ofFn (eigVal G)

/-- The largest eigenvalue of the adjacency matrix. -/
noncomputable def lam1 {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ :=
  (eigList G).headI

/-- The second largest eigenvalue of the adjacency matrix. -/
noncomputable def lam2 {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ :=
  (eigList G).getD 1 0

/-- The number of edges of a finite simple graph. -/
noncomputable def edgeCount {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact G.edgeFinset.card

/-- The graph contains a triangle. -/
def HasTriangle {V : Type} (G : SimpleGraph V) : Prop :=
  ¬ G.CliqueFree 3

/-- G is a 5-cycle, possibly together with some isolated vertices. -/
def IsC5WithIsolates {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ S : Finset V, S.card = 5 ∧ (∀ v : V, v ∉ S → ∀ w : V, ¬ G.Adj v w) ∧
    Nonempty (G.induce (↑S : Set V) ≃g SimpleGraph.cycleGraph 5)

/-- G is a blow-up of H: vertices of G are mapped to vertices of H, and adjacency in G
is exactly adjacency of the images in H. Parts may be empty. -/
def IsBlowup {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ f : V → W, ∀ u v : V, G.Adj u v ↔ H.Adj (f u) (f v)

def baseP2K1 : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun a b : Fin 3 => a.val = 0 ∧ b.val = 1

def base2P2K1 : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun a b : Fin 5 =>
    (a.val = 0 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3)

def baseP4K1 : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun a b : Fin 5 => a.val + 1 = b.val ∧ b.val < 4

def baseP5K1 : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun a b : Fin 6 => a.val + 1 = b.val ∧ b.val < 5

/-- G is a blow-up of a member of the extremal family of the paper. -/
def IsBNExtremal {V : Type} (G : SimpleGraph V) : Prop :=
  IsBlowup G baseP2K1 ∨ IsBlowup G base2P2K1 ∨ IsBlowup G baseP4K1 ∨ IsBlowup G baseP5K1

/-- Theorem 1.1: if G is triangle-free of order at least 3 with m edges, then
lambda1 squared plus lambda2 squared is at most m, with equality exactly for the
blow-ups of the extremal family. -/
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V],
    ∀ (G : SimpleGraph V),
      G.CliqueFree 3 → 3 ≤ Fintype.card V →
        lam1 G ^ 2 + lam2 G ^ 2 ≤ (edgeCount G : ℝ) ∧
          (lam1 G ^ 2 + lam2 G ^ 2 = (edgeCount G : ℝ) ↔ IsBNExtremal G)

/-- Directed edge relation for the subdivision of one edge of the complete bipartite
graph on parts of sizes a and b. -/
def subdivRel (a b : ℕ) : Option (Fin a ⊕ Fin b) → Option (Fin a ⊕ Fin b) → Prop
  | none, some (.inl i) => i.val = 0
  | none, some (.inr j) => j.val = 0
  | some (.inl i), some (.inr j) => ¬ (i.val = 0 ∧ j.val = 0)
  | _, _ => False

/-- S(K_{a,b}): one edge of the complete bipartite graph K_{a,b} is subdivided. -/
def subdivGraph (a b : ℕ) : SimpleGraph (Option (Fin a ⊕ Fin b)) :=
  SimpleGraph.fromRel (subdivRel a b)

/-- Theorem 1.2: a non-bipartite graph of size m with lambda1 at least
sqrt(m - 1) contains a triangle, unless it is a 5-cycle plus isolated vertices. -/
def claim_2 : Prop :=
  ∀ (V : Type) [Fintype V],
    ∀ (G : SimpleGraph V),
      ¬ G.IsBipartite →
      lam1 G ≥ Real.sqrt ((edgeCount G : ℝ) - 1) →
        HasTriangle G ∨ IsC5WithIsolates G

/-- Theorem 1.3: a non-bipartite graph of order n with lambda1 at least that of the
balanced subdivided complete bipartite graph contains a triangle unless it is
isomorphic to that graph. -/
def claim_3 : Prop :=
  ∀ (V : Type) [Fintype V],
    ∀ (G : SimpleGraph V),
      ¬ G.IsBipartite →
      lam1 G ≥ lam1 (subdivGraph ((Fintype.card V - 1) / 2) (Fintype.card V / 2)) →
        HasTriangle G ∨
          Nonempty (G ≃g subdivGraph ((Fintype.card V - 1) / 2) (Fintype.card V / 2))

/-- The l_p norm of a real vector, as a finite sum over a given finite index set. -/
noncomputable def lpNormOn {ι : Type} (p : ℝ) (s : Finset ι) (x : ι → ℝ) : ℝ :=
  (∑ i ∈ s, |x i| ^ p) ^ (1 / p)

/-- Lemma 2.3 (Minkowski inequality): for nonnegative vectors and p > 1, the p-norm of
the sum is at most the sum of the p-norms; when both vectors are nonzero, equality
holds exactly when one is a positive multiple of the other. -/
def claim_4 : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : ℝ), 1 < p → ∀ x y : ι → ℝ,
    (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      lpNormOn p Finset.univ (x + y) ≤ lpNormOn p Finset.univ x + lpNormOn p Finset.univ y ∧
        (x ≠ 0 → y ≠ 0 →
          (lpNormOn p Finset.univ (x + y) =
              lpNormOn p Finset.univ x + lpNormOn p Finset.univ y ↔
            ∃ α : ℝ, 0 < α ∧ x = α • y))

/-- Lemma 2.4 (Multiple Minkowski inequality): for k at least 2 nonnegative vectors
and p > 1, the p-norm of the sum is at most the sum of the p-norms; when all vectors
are nonzero, equality holds exactly when any two of them are positive multiples of
each other. -/
def claim_5 : Prop :=
  ∀ (k : ℕ) (ι : Type) [Fintype ι] (p : ℝ), 2 ≤ k → 1 < p →
    ∀ x : Fin k → ι → ℝ,
      (∀ i j, 0 ≤ x i j) →
        lpNormOn p Finset.univ (∑ i : Fin k, x i) ≤ ∑ i : Fin k, lpNormOn p Finset.univ (x i) ∧
          ((∀ i : Fin k, x i ≠ 0) →
            (lpNormOn p Finset.univ (∑ i : Fin k, x i) =
                ∑ i : Fin k, lpNormOn p Finset.univ (x i) ↔
              ∃ α : Fin k → Fin k → ℝ,
                ∀ i j : Fin k, i ≠ j → 0 < α i j ∧ x i = α i j • x j))

/-- v is weakly majorized by w on the first n coordinates. -/
def WeaklyMajorized (n : ℕ) (v w : ℕ → ℝ) : Prop :=
  ∀ k, k ≤ n → (∑ i ∈ Finset.range k, v i) ≤ ∑ i ∈ Finset.range k, w i

/-- The first n entries are nonnegative. -/
def NonnegUpTo (n : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ i, i < n → 0 ≤ x i

/-- The first n entries are non-increasing. -/
def NonIncreasingUpTo (n : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ i, i + 1 < n → x (i + 1) ≤ x i

/-- Theorem 2.5: if two nonnegative non-increasing n-vectors satisfy y weakly
majorized by x, then the p-norm of y is at most that of x for every p > 1, with
equality exactly when x = y. -/
def claim_6 : Prop :=
  ∀ (n : ℕ) (p : ℝ), 1 < p → ∀ x y : ℕ → ℝ,
    NonnegUpTo n x → NonnegUpTo n y →
    NonIncreasingUpTo n x → NonIncreasingUpTo n y →
    WeaklyMajorized n y x →
      lpNormOn p (Finset.range n) y ≤ lpNormOn p (Finset.range n) x ∧
        (lpNormOn p (Finset.range n) x = lpNormOn p (Finset.range n) y ↔
          ∀ i, i < n → x i = y i)

/-- Proposition 3.2: for integers t at least s at least 1, the spectral radius of
S(K_{s+2,t+2}) is strictly larger than that of S(K_{s+1,t+3}). -/
def claim_7 : Prop :=
  ∀ s t : ℕ, 1 ≤ s → s ≤ t →
    lam1 (subdivGraph (s + 2) (t + 2)) > lam1 (subdivGraph (s + 1) (t + 3))

/-- The odd girth is at least L: every closed walk of odd length has length at least L. -/
def OddGirthAtLeast {V : Type} (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ (v : V) (w : G.Walk v v), Odd w.length → L ≤ w.length

/-- Theorem 4.1: a non-bipartite graph of order n and odd girth at least 2k+3 has at
most ((n-(2k-1))/2)^2 + 2k-1 edges. -/
def claim_8 : Prop :=
  ∀ (V : Type) [Fintype V], ∀ (G : SimpleGraph V), ∀ k : ℕ, 1 ≤ k →
    OddGirthAtLeast G (2 * k + 3) → ¬ G.IsBipartite →
      (edgeCount G : ℝ) ≤
        (((Fintype.card V : ℝ) - (2 * (k : ℝ) - 1)) / 2) ^ 2 + (2 * (k : ℝ) - 1)

end Audit.A7118
