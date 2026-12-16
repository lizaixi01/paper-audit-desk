import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2370s1

/-- Adjacency in the graph obtained from `G` by attaching a new path of length
`L` (with `L` new vertices) at the vertex `v`: the new vertices form the path
`v - 0 - 1 - ... - (L-1)`. -/
def attachAdj {ι : Type*} (G : SimpleGraph ι) (v : ι) (L : ℕ) :
    (ι ⊕ Fin L) → (ι ⊕ Fin L) → Prop
  | Sum.inl x, Sum.inl y => G.Adj x y
  | Sum.inl x, Sum.inr j => x = v ∧ j.val = 0
  | Sum.inr i, Sum.inl y => y = v ∧ i.val = 0
  | Sum.inr i, Sum.inr j => i.val + 1 = j.val ∨ j.val + 1 = i.val

def attachPath {ι : Type*} (G : SimpleGraph ι) (v : ι) (L : ℕ) :
    SimpleGraph (ι ⊕ Fin L) where
  Adj := attachAdj G v L
  symm := by
    refine ⟨?_⟩
    intro a b h
    obtain (x | i) := a <;> obtain (y | j) := b <;> simp only [attachAdj] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · rcases h with h | h
      · exact Or.inr h
      · exact Or.inl h
  loopless := by
    refine ⟨?_⟩
    intro a h
    obtain (x | i) := a <;> simp only [attachAdj] at h
    · exact G.irrefl h
    · rcases h with h | h <;> omega

/-- A finset of edges of `G` is a matching if every member is an edge of `G`
and its members are pairwise vertex-disjoint. -/
def IsMatchingSet {ι : Type*} (G : SimpleGraph ι) (s : Finset (Sym2 ι)) : Prop :=
  (∀ e ∈ s, ∀ x y, e = s(x, y) → G.Adj x y) ∧
  (∀ e ∈ s, ∀ f ∈ s, e ≠ f → ∀ x, x ∈ e → x ∉ f)

/-- The matching number `m(G)`: the maximum cardinality of a matching in `G`. -/
noncomputable def matchingNumber {ι : Type*} [DecidableEq ι] [Fintype ι]
    (G : SimpleGraph ι) : ℕ :=
  letI : DecidablePred (fun s : Finset (Sym2 ι) => IsMatchingSet G s) :=
    Classical.decPred _
  (Finset.univ.filter (fun s : Finset (Sym2 ι) => IsMatchingSet G s)).sup Finset.card

/-- The matrix `A_α(G) = α D(G) + (1 - α) A(G)`. -/
noncomputable def aAlphaMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (α : ℝ) : Matrix ι ι ℝ :=
  α • Matrix.diagonal (fun i => (G.degree i : ℝ)) + (1 - α) • G.adjMatrix ℝ

lemma aAlphaMatrix_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (α : ℝ) :
    (aAlphaMatrix G α).IsHermitian := by
  ext i j
  simp only [aAlphaMatrix, Matrix.conjTranspose_apply, star_trivial, Matrix.add_apply,
    Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp
  · by_cases h : G.Adj i j
    · have h' : G.Adj j i := h.symm
      simp [hij, Ne.symm hij, h, h', SimpleGraph.adjMatrix_apply]
    · have h' : ¬ G.Adj j i := fun hh => h hh.symm
      simp [hij, Ne.symm hij, h, h', SimpleGraph.adjMatrix_apply]

/-- The `A_α`-spectral radius `ρ_α(G)`: the spectral radius of `A_α(G)`, i.e.
the supremum of the absolute values of its (real) eigenvalues. -/
noncomputable def rhoAlpha {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) (α : ℝ) : ℝ :=
  letI : DecidableRel G.Adj := Classical.decRel _
  ⨆ i, |(aAlphaMatrix_isHermitian G α).eigenvalues i|

/-- Transformation A (Lin-Huang-Xue, arXiv:1805.05808): let `T₁` be a tree and
`v` a vertex of `T₁`. Let `T` be the tree obtained by attaching a pendent path
of length `p` at `v`, and `T'` the tree obtained by attaching two pendent paths
at `v`, of lengths `2` and `p - 2` respectively. Then `m(T) = m(T')` and
`ρ_α(T') > ρ_α(T)`. Here `0 ≤ α < 1` as in the paper's theorems. -/
def claim_1 : Prop :=
  ∀ α : ℝ, 0 ≤ α → α < 1 →
  ∀ (N p : ℕ), 2 ≤ p →
  ∀ (T₁ : SimpleGraph (Fin N)), T₁.IsTree →
  ∀ v : Fin N,
    matchingNumber (attachPath T₁ v p) =
      matchingNumber (attachPath (attachPath T₁ v 2) (Sum.inl v) (p - 2)) ∧
    rhoAlpha (attachPath T₁ v p) α <
      rhoAlpha (attachPath (attachPath T₁ v 2) (Sum.inl v) (p - 2)) α

end Audit.A2370s1
