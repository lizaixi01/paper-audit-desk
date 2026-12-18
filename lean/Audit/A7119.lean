import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7119

open Finset

/-- The family of all k-element subsets of the vertex set [m] = {1, ..., m}. -/
def p1806KSubsets (m k : ℕ) : Finset (Finset ℕ) := (Icc 1 m).powersetCard k

/-- The shifting order on k-sets: two distinct sets of the same size whose
increasingly ordered elements are coordinatewise comparable. -/
def p1806ShiftLt (A B : Finset ℕ) : Prop :=
  ∃ k : ℕ, ∃ hA : A.card = k, ∃ hB : B.card = k,
    A ≠ B ∧ ∀ i : Fin k, A.orderEmbOfFin hA i ≤ B.orderEmbOfFin hB i

/-- Initial (shifted) family inside binomial(m, k): a family of k-subsets of [m]
closed under predecessors in the shifting order. -/
def p1806Initial (m k : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  F ⊆ p1806KSubsets m k ∧
    ∀ G A, A ∈ F → G ∈ p1806KSubsets m k → p1806ShiftLt G A → G ∈ F

/-- A matching in F: a subfamily whose members are pairwise disjoint. -/
def p1806IsMatching (F M : Finset (Finset ℕ)) : Prop :=
  M ⊆ F ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B

/-- The matching number nu(F): the largest size of a matching inside F. -/
noncomputable def p1806MatchNum (F : Finset (Finset ℕ)) : ℕ :=
  (F.powerset.filter (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)).sup Finset.card

/-- The immediate shadow of a family: all (k-1)-subsets of its members. -/
def p1806Shadow (k : ℕ) (G : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  G.biUnion (fun A => A.powersetCard (k - 1))

/-- The slice F(S) = {F minus S : F in F, F meets [s+1] exactly in S}. -/
def p1806Slice (s : ℕ) (F : Finset (Finset ℕ)) (S : Finset ℕ) : Finset (Finset ℕ) :=
  (F.filter (fun A => A ∩ Icc 1 (s + 1) = S)).image (fun A => A \ S)

/-- Lemma 3 (Frankl): for every family of k-subsets of [m] there is an initial
family of the same size whose matching number does not increase. -/
def claim_1 : Prop :=
  ∀ m k : ℕ, ∀ F₀ : Finset (Finset ℕ), F₀ ⊆ p1806KSubsets m k →
    ∃ F : Finset (Finset ℕ),
      p1806Initial m k F ∧ F.card = F₀.card ∧ p1806MatchNum F ≤ p1806MatchNum F₀

/-- Lemma 5 (Frankl): for an initial k-uniform family F on [n] with nu(F) at most s,
the empty slice satisfies |F(empty)| ≤ s * |shadow of F(empty)|. -/
def claim_2 : Prop :=
  ∀ n k s : ℕ, 1 ≤ k → ∀ F : Finset (Finset ℕ),
    p1806Initial n k F → p1806MatchNum F ≤ s →
      (p1806Slice s F ∅).card ≤ s * (p1806Shadow k (p1806Slice s F ∅)).card

/-- Degree of a vertex in a hypergraph with edge multiplicities. -/
def p1806MultiDeg (H : Multiset (Finset ℕ)) (v : ℕ) : ℕ :=
  (H.filter (fun e => v ∈ e)).card

/-- Maximum degree over the vertex set [n]. -/
noncomputable def p1806MultiMaxDeg (n : ℕ) (H : Multiset (Finset ℕ)) : ℕ :=
  (Icc 1 n).sup (fun v => p1806MultiDeg H v)

/-- Minimum degree over the vertex set [n]. -/
noncomputable def p1806MultiMinDeg (n : ℕ) (H : Multiset (Finset ℕ)) : ℕ :=
  if h : (Icc 1 n).Nonempty then (Icc 1 n).inf' h (fun v => p1806MultiDeg H v) else 0

/-- Codegree of two vertices, counted with multiplicity. -/
def p1806MultiCodeg (H : Multiset (Finset ℕ)) (v w : ℕ) : ℕ :=
  (H.filter (fun e => v ∈ e ∧ w ∈ e)).card

/-- A matching in a hypergraph: pairwise disjoint edges. -/
def p1806Matching (M : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B

/-- Theorem 31 (Pippenger-Spencer, as printed): for any k in Nat and delta > 0
there are n0 and eps > 0 such that every n-vertex r-uniform hypergraph H with
min degree at least (1 - eps) times the max degree and codegrees at most eps times
the max degree can be partitioned into at most (1 + delta) times the max degree
matchings. -/
def claim_3 : Prop :=
  ∀ k : ℕ, ∀ δ : ℝ, 0 < δ →
    ∃ n₀ : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ (n r : ℕ) (H : Multiset (Finset ℕ)),
        n₀ ≤ n → 1 ≤ r →
        (∀ e ∈ H, e ⊆ Icc 1 n ∧ e.card = r) →
        (1 - ε) * ((p1806MultiMaxDeg n H : ℕ) : ℝ) ≤ ((p1806MultiMinDeg n H : ℕ) : ℝ) →
        (∀ v ∈ Icc 1 n, ∀ w ∈ Icc 1 n, v ≠ w →
          ((p1806MultiCodeg H v w : ℕ) : ℝ) ≤ ε * ((p1806MultiMaxDeg n H : ℕ) : ℝ)) →
        ∃ t : ℕ, ∃ M : Fin t → Finset (Finset ℕ),
          (t : ℝ) ≤ (1 + δ) * ((p1806MultiMaxDeg n H : ℕ) : ℝ) ∧
          (∀ i : Fin t, p1806Matching (M i)) ∧
          (∑ i : Fin t, (M i).val) = H

end Audit.A7119
