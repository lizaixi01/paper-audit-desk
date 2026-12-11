import Mathlib

set_option autoImplicit false

namespace Audit.A2192s6

noncomputable def alphaMatrix (α : ℝ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  α • Matrix.diagonal (fun v => (G.degree v : ℝ)) + (1 - α) • G.adjMatrix ℝ

noncomputable def specMultiset {ι : Type*} [DecidableEq ι] [Fintype ι] (M : Matrix ι ι ℝ) : Multiset ℝ :=
  (Matrix.charpoly M).roots

noncomputable def tMatrix (α : ℝ) (dd : ℕ → ℕ) (k j : ℕ) : Matrix (Fin j) (Fin j) ℝ :=
  fun a b =>
    if a = b then
      if a.val = 0 then α else α * (dd (a.val + 1) : ℝ)
    else if b.val = a.val + 1 ∨ a.val = b.val + 1 then
      if min a.val b.val + 1 = k - 1 then
        (1 - α) * Real.sqrt (dd k : ℝ)
      else
        (1 - α) * Real.sqrt ((dd (min a.val b.val + 2) : ℝ) - 1)
    else 0

def multCoeff (nn : ℕ → ℕ) (k j : ℕ) : ℕ :=
  if j = k then 1 else nn j - nn (j + 1)

noncomputable def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (root : V) (k : ℕ) (nn dd mm : ℕ → ℕ) (α : ℝ),
    1 ≤ k →
    0 ≤ α →
    α < 1 →
    G.IsTree →
    (∀ u v : V, G.dist root u = G.dist root v → G.degree u = G.degree v) →
    (∀ j : ℕ, 1 ≤ j → j ≤ k → ∃ v : V, G.dist root v = k - j) →
    (∀ j : ℕ, 1 ≤ j → j ≤ k → nn j = Fintype.card {v : V // G.dist root v = k - j}) →
    (∀ (j : ℕ) (v : V), 1 ≤ j → j ≤ k → G.dist root v = k - j → dd j = G.degree v) →
    dd 1 = 1 →
    nn k = 1 →
    (∀ j : ℕ, 1 ≤ j → j ≤ k - 1 → mm j = nn j / nn (j + 1)) →
    (∀ j : ℕ, 1 ≤ j → j ≤ k - 1 → 0 < mm j) →
    (∀ j : ℕ, 1 ≤ j → j ≤ k - 2 → nn j = (dd (j + 1) - 1) * nn (j + 1)) →
    (2 ≤ k → nn (k - 1) = dd k ∧ dd k = mm (k - 1)) →
    (∀ j : ℕ, 1 ≤ j → j < k → nn (j + 1) ≤ nn j) →
    (∀ s : ℕ, 2 ≤ s → s ≤ k - 1 → 1 < dd s) →
    (∀ (j : ℕ) (μ : ℝ), 1 ≤ j → j ≤ k →
      Multiset.count μ (specMultiset (tMatrix α dd k j)) ≤ 1) →
    (specMultiset (alphaMatrix α G) =
      ∑ j ∈ Finset.Icc 1 k, multCoeff nn k j • specMultiset (tMatrix α dd k j)) ∧
    (∀ μ : ℝ,
      Multiset.count μ (specMultiset (alphaMatrix α G)) =
        ∑ j ∈ Finset.Icc 1 k,
          multCoeff nn k j * Multiset.count μ (specMultiset (tMatrix α dd k j))) ∧
    (∃ L : ℝ,
      L ∈ specMultiset (tMatrix α dd k k) ∧
      L ∈ specMultiset (alphaMatrix α G) ∧
      (∀ μ ∈ specMultiset (alphaMatrix α G), μ ≤ L) ∧
      (∀ μ ∈ specMultiset (tMatrix α dd k k), μ ≤ L))

end Audit.A2192s6
