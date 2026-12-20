import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8661

-- Auxiliary definitions for arXiv:2103.13663, Sombor Index of Polymers.
-- All graphs are finite simple graphs. graphDegree G a counts neighbours
-- of a. somborIndex G is half the sum over ordered adjacent pairs of
-- sqrt (deg u ^ 2 + deg v ^ 2), which equals the sum over edges in the
-- paper because each edge occurs in both orders with the same summand.
-- Monomer families are indexed by natural numbers; only indices below
-- the stated bound occur. Constructions follow the paper: disjoint union
-- of monomers, extra link or circuit edges between contact vertices, and
-- pushGraph for identification of vertices (polymer, chain, bouquet,
-- spiro-chain, and the graph Q (m, n)).

noncomputable def graphDegree {V : Type} [Fintype V] (G : SimpleGraph V)
    (a : V) : ℕ :=
  (@Finset.filter V (G.Adj a) (Classical.decPred _) Finset.univ).card

noncomputable def somborIndex {V : Type} [Fintype V] (G : SimpleGraph V) :
    ℝ :=
  (1 / 2) * ∑ p ∈ @Finset.filter (V × V) (fun p => G.Adj p.1 p.2)
      (Classical.decPred _) Finset.univ,
    Real.sqrt ((graphDegree G p.1 : ℝ) ^ 2 + (graphDegree G p.2 : ℝ) ^ 2)

def pushGraph {V W : Type} (G : SimpleGraph V) (f : V → W) :
    SimpleGraph W where
  Adj x y := x ≠ y ∧ ∃ a b, f a = x ∧ f b = y ∧ G.Adj a b
  symm := by
    refine ⟨?_⟩
    intro x y h
    obtain ⟨hxy, a, b, ha, hb, hab⟩ := h
    exact ⟨fun hh => hxy hh.symm, b, a, hb, ha, G.adj_symm hab⟩
  loopless := by
    refine ⟨?_⟩
    intro x h
    exact h.1 rfl

def disjointUnionGraph (k : ℕ) (V : ℕ → Type)
    (G : ∀ i, SimpleGraph (V i)) :
    SimpleGraph (Sigma fun i : Fin k => V i.val) where
  Adj a b := ∃ i u v, a = ⟨i, u⟩ ∧ b = ⟨i, v⟩ ∧ (G i.val).Adj u v
  symm := by
    refine ⟨?_⟩
    intro a b h
    obtain ⟨i, u, v, ha, hb, huv⟩ := h
    exact ⟨i, v, u, hb, ha, (G i.val).adj_symm huv⟩
  loopless := by
    refine ⟨?_⟩
    intro a h
    obtain ⟨i, u, v, ha, hb, huv⟩ := h
    rw [ha] at hb
    have : u = v := by
      cases hb
      rfl
    rw [this] at huv
    exact (G i.val).irrefl huv

def linkGraph (k : ℕ) (V : ℕ → Type) (G : ∀ i, SimpleGraph (V i))
    (x y : ∀ i, V i) :
    SimpleGraph (Sigma fun i : Fin k => V i.val) where
  Adj a b := (disjointUnionGraph k V G).Adj a b ∨
    (a ≠ b ∧ ∃ i, ∃ h : i + 1 < k,
      (a = ⟨⟨i, by omega⟩, y i⟩ ∧ b = ⟨⟨i + 1, h⟩, x (i + 1)⟩) ∨
      (a = ⟨⟨i + 1, h⟩, x (i + 1)⟩ ∧ b = ⟨⟨i, by omega⟩, y i⟩))
  symm := by
    refine ⟨?_⟩
    intro a b h
    rcases h with h | ⟨hne, i, hi, hcase⟩
    · exact Or.inl ((disjointUnionGraph k V G).adj_symm h)
    · refine Or.inr ⟨fun hh => hne hh.symm, i, hi, ?_⟩
      rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inr ⟨hb, ha⟩
      · exact Or.inl ⟨hb, ha⟩
  loopless := by
    refine ⟨?_⟩
    intro a h
    rcases h with h | ⟨hne, -⟩
    · exact (disjointUnionGraph k V G).irrefl h
    · exact hne rfl

def circuitGraph (k : ℕ) (V : ℕ → Type) (G : ∀ i, SimpleGraph (V i))
    (x : ∀ i, V i) :
    SimpleGraph (Sigma fun i : Fin k => V i.val) where
  Adj a b := (disjointUnionGraph k V G).Adj a b ∨
    (a ≠ b ∧ ((∃ i, ∃ h : i + 1 < k,
      (a = ⟨⟨i, by omega⟩, x i⟩ ∧ b = ⟨⟨i + 1, h⟩, x (i + 1)⟩) ∨
      (a = ⟨⟨i + 1, h⟩, x (i + 1)⟩ ∧ b = ⟨⟨i, by omega⟩, x i⟩)) ∨
    (∃ h : 0 < k,
      (a = ⟨⟨k - 1, by omega⟩, x (k - 1)⟩ ∧ b = ⟨⟨0, h⟩, x 0⟩) ∨
      (a = ⟨⟨0, h⟩, x 0⟩ ∧ b = ⟨⟨k - 1, by omega⟩, x (k - 1)⟩))))
  symm := by
    refine ⟨?_⟩
    intro a b h
    rcases h with h | ⟨hne, hcase⟩
    · exact Or.inl ((disjointUnionGraph k V G).adj_symm h)
    · refine Or.inr ⟨fun hh => hne hh.symm, ?_⟩
      rcases hcase with ⟨i, hi, hc⟩ | ⟨h0, hc⟩
      · refine Or.inl ⟨i, hi, ?_⟩
        rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inr ⟨hb, ha⟩
        · exact Or.inl ⟨hb, ha⟩
      · refine Or.inr ⟨h0, ?_⟩
        rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inr ⟨hb, ha⟩
        · exact Or.inl ⟨hb, ha⟩
  loopless := by
    refine ⟨?_⟩
    intro a h
    rcases h with h | ⟨hne, -⟩
    · exact (disjointUnionGraph k V G).irrefl h
    · exact hne rfl

def chainVertexType (k : ℕ) (V : ℕ → Type) (x y : ∀ i, V i) : Type :=
  Fin (k - 1) ⊕ Sigma fun i : Fin k =>
    {v : V i.val // (i.val = 0 ∨ v ≠ x i.val) ∧ (i.val + 1 = k ∨ v ≠ y i.val)}

def chainMap (k : ℕ) (V : ℕ → Type) [∀ i, DecidableEq (V i)] (x y : ∀ i, V i) :
    (Sigma fun i : Fin k => V i.val) → chainVertexType k V x y :=
  fun a =>
    if h : a.2 = y a.1.val ∧ a.1.val + 1 < k then
      Sum.inl ⟨a.1.val, by omega⟩
    else if h2 : a.2 = x a.1.val ∧ 0 < a.1.val then
      Sum.inl ⟨a.1.val - 1, by
        have hlt := a.1.isLt
        omega⟩
    else
      Sum.inr ⟨a.1, a.2, by
        constructor
        · by_cases hi : a.1.val = 0
          · exact Or.inl hi
          · refine Or.inr (fun hv => h2 ⟨hv, by omega⟩)
        · by_cases hi : a.1.val + 1 = k
          · exact Or.inl hi
          · refine Or.inr (fun hv => h ⟨hv, by
              have hlt := a.1.isLt
              omega⟩)⟩

def chainGraph (k : ℕ) (V : ℕ → Type) [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i))
    (x y : ∀ i, V i) : SimpleGraph (chainVertexType k V x y) :=
  pushGraph (disjointUnionGraph k V G) (chainMap k V x y)

def bouquetVertexType (k : ℕ) (V : ℕ → Type) (x : ∀ i, V i) : Type :=
  Option (Sigma fun i : Fin k => {v : V i.val // v ≠ x i.val})

def bouquetMap (k : ℕ) (V : ℕ → Type) [∀ i, DecidableEq (V i)]
    (x : ∀ i, V i) :
    (Sigma fun i : Fin k => V i.val) → bouquetVertexType k V x :=
  fun a =>
    if h : a.2 = x a.1.val then
      none
    else
      some ⟨a.1, a.2, h⟩

def bouquetGraph (k : ℕ) (V : ℕ → Type) [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i))
    (x : ∀ i, V i) : SimpleGraph (bouquetVertexType k V x) :=
  pushGraph (disjointUnionGraph k V G) (bouquetMap k V x)

instance chainVertexTypeFintype (k : ℕ) (V : ℕ → Type)
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (x y : ∀ i, V i) :
    Fintype (chainVertexType k V x y) := by
  unfold chainVertexType
  infer_instance

instance chainVertexTypeDecidableEq (k : ℕ) (V : ℕ → Type)
    [∀ i, DecidableEq (V i)] (x y : ∀ i, V i) :
    DecidableEq (chainVertexType k V x y) := by
  unfold chainVertexType
  infer_instance

instance bouquetVertexTypeFintype (k : ℕ) (V : ℕ → Type)
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (x : ∀ i, V i) :
    Fintype (bouquetVertexType k V x) := by
  unfold bouquetVertexType
  infer_instance

instance bouquetVertexTypeDecidableEq (k : ℕ) (V : ℕ → Type)
    [∀ i, DecidableEq (V i)] (x : ∀ i, V i) :
    DecidableEq (bouquetVertexType k V x) := by
  unfold bouquetVertexType
  infer_instance

def cycleGraph (q : ℕ) : SimpleGraph (ZMod q) where
  Adj a b := a ≠ b ∧ (b = a + 1 ∨ b = a - 1)
  symm := by
    refine ⟨?_⟩
    intro a b h
    obtain ⟨hne, hb⟩ := h
    refine ⟨fun hh => hne hh.symm, ?_⟩
    rcases hb with rfl | rfl
    · right
      abel
    · left
      abel
  loopless := by
    refine ⟨?_⟩
    intro a h
    exact h.1 rfl

def spiroGraph (q h k : ℕ) [NeZero q] :
    SimpleGraph (chainVertexType k (fun _ => ZMod q)
      (fun _ => 0) (fun _ => (h : ZMod q))) :=
  @chainGraph k (fun _ => ZMod q) (fun _ => inferInstance)
    (fun _ => cycleGraph q) (fun _ => 0) (fun _ => (h : ZMod q))

def polyGraph (q h k : ℕ) [NeZero q] :
    SimpleGraph (Sigma fun _i : Fin k => ZMod q) :=
  linkGraph k (fun _ => ZMod q) (fun _ => cycleGraph q)
    (fun _ => 0) (fun _ => (h : ZMod q))

def qOriginalGraph (m n : ℕ) :
    SimpleGraph (Fin m ⊕ (Fin m × Fin n)) where
  Adj a b :=
    (∃ i j, a = Sum.inl i ∧ b = Sum.inl j ∧ i ≠ j) ∨
    (∃ i u v, a = Sum.inr (i, u) ∧ b = Sum.inr (i, v) ∧ u ≠ v)
  symm := by
    refine ⟨?_⟩
    intro a b h
    rcases h with ⟨i, j, ha, hb, hij⟩ | ⟨i, u, v, ha, hb, huv⟩
    · exact Or.inl ⟨j, i, hb, ha, fun hh => hij hh.symm⟩
    · exact Or.inr ⟨i, v, u, hb, ha, fun hh => huv hh.symm⟩
  loopless := by
    refine ⟨?_⟩
    intro a h
    rcases h with ⟨i, j, ha, hb, hij⟩ | ⟨i, u, v, ha, hb, huv⟩
    · rw [ha] at hb
      exact hij (Sum.inl.inj hb)
    · rw [ha] at hb
      exact huv (Prod.ext_iff.mp (Sum.inr.inj hb)).2

def qMap (m n : ℕ) : (Fin m ⊕ (Fin m × Fin n)) →
    (Fin m ⊕ (Fin m × Fin (n - 1))) :=
  fun a =>
    match a with
    | Sum.inl i => Sum.inl i
    | Sum.inr (i, u) =>
      if h : u.val = 0 then
        Sum.inl i
      else
        Sum.inr (i, ⟨u.val - 1, by
          have hlt := u.isLt
          omega⟩)

def qGraph (m n : ℕ) :
    SimpleGraph (Fin m ⊕ (Fin m × Fin (n - 1))) :=
  pushGraph (qOriginalGraph m n) (qMap m n)

def deleteVertexGraph {V : Type} (G : SimpleGraph V) (x : V) :
    SimpleGraph {v : V // v ≠ x} where
  Adj a b := G.Adj a.val b.val
  symm := by
    refine ⟨?_⟩
    intro a b h
    exact G.adj_symm h
  loopless := by
    refine ⟨?_⟩
    intro a h
    exact G.irrefl h

-- Proposition 2.1: a polymer graph has Sombor index strictly larger
-- than the sum of the Sombor indices of its monomer units. Identifications
-- only join vertices from distinct monomers and the result is connected.
def claim_1 : Prop :=
  ∀ (k : ℕ) (V : ℕ → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)),
    (∀ i, i < k → (G i).Connected) →
    ∀ (W : Type) [Fintype W] [DecidableEq W]
      (f : (Sigma fun i : Fin k => V i.val) → W),
      (∀ a b, f a = f b → a.1 = b.1 → a = b) →
      (pushGraph (disjointUnionGraph k V G) f).Connected →
      somborIndex (pushGraph (disjointUnionGraph k V G) f) >
        ∑ i ∈ Finset.range k, somborIndex (G i)

-- Theorem 2.2: exact Sombor index of Q (m, n) for n at least 2.
def claim_2 : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 2 ≤ n →
    somborIndex (qGraph m n) =
      (m : ℝ) * (((m : ℝ) + n - 2) * ((m : ℝ) - 1) / 2 +
        ((n : ℝ) - 1) ^ 2 * ((n : ℝ) / 2 - 1)) * Real.sqrt 2 +
      (m : ℝ) * ((n : ℝ) - 1) *
        Real.sqrt (((m : ℝ) + n - 2) ^ 2 + ((n : ℝ) - 1) ^ 2)

-- Theorem 2.3: deleting an edge uv lowers the Sombor index by more
-- than |d u - d v| / sqrt 2.
def claim_3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (u v : V), G.Adj u v →
    somborIndex (G.deleteEdges {Sym2.mk u v}) <
      somborIndex G -
        |(graphDegree G u : ℝ) - (graphDegree G v : ℝ)| / Real.sqrt 2

-- Theorem 2.4: link of graphs lower bound, with contact vertices
-- x i and y i in monomer i and link edges joining y i to x (i + 1).
def claim_4 : Prop :=
  ∀ (k : ℕ) (V : ℕ → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)) (x y : ∀ i, V i),
    2 ≤ k → (∀ i, i < k → (G i).Connected) →
    somborIndex (linkGraph k V G x y) >
      (∑ i ∈ Finset.range k, somborIndex (G i)) +
      ∑ i ∈ Finset.range (k - 1),
        |(graphDegree (G i) (y i) : ℝ) -
          (graphDegree (G (i + 1)) (x (i + 1)) : ℝ)| / Real.sqrt 2

-- Theorem 2.5: circuit of graphs lower bound. The printed d at x n is
-- read as d at x k, matching the circuit construction.
def claim_5 : Prop :=
  ∀ (k : ℕ) (V : ℕ → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i),
    3 ≤ k → (∀ i, i < k → (G i).Connected) →
    somborIndex (circuitGraph k V G x) >
      (∑ i ∈ Finset.range k, somborIndex (G i)) +
      (|(graphDegree (G 0) (x 0) : ℝ) -
          (graphDegree (G (k - 1)) (x (k - 1)) : ℝ)| +
        ∑ i ∈ Finset.range (k - 1),
          |(graphDegree (G i) (x i) : ℝ) -
            (graphDegree (G (i + 1)) (x (i + 1)) : ℝ)|) / Real.sqrt 2

-- Theorem 2.6: circuit bound SO at least 2 k sqrt 2 plus the monomer
-- sum, with equality exactly when every monomer is a single vertex.
def claim_6 : Prop :=
  ∀ (k : ℕ) (V : ℕ → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i),
    3 ≤ k → (∀ i, i < k → (G i).Connected) →
    2 * (k : ℝ) * Real.sqrt 2 + (∑ i ∈ Finset.range k, somborIndex (G i)) ≤
        somborIndex (circuitGraph k V G x) ∧
      (somborIndex (circuitGraph k V G x) =
          2 * (k : ℝ) * Real.sqrt 2 +
            (∑ i ∈ Finset.range k, somborIndex (G i)) ↔
        ∀ i, i < k → ∀ v w : V i, v = w)

-- Theorem 2.7: chain of graphs bounds, parts (i) and (ii). Terms
-- printed with the identified vertex y i inside monomer i + 1 are read
-- as the contact vertex x (i + 1) of that monomer, and deleting the
-- identified vertex from a monomer deletes its contact vertex there.
def claim_7 : Prop :=
  ∀ (n : ℕ) (V : ℕ → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)) (x y : ∀ i, V i),
    2 ≤ n → (∀ i, i < n → (G i).Connected) →
    (somborIndex (chainGraph n V G x y) >
        somborIndex (chainGraph (n - 1) V G x y) +
        somborIndex (deleteVertexGraph (G (n - 1)) (x (n - 1))) +
        ∑ u ∈ @Finset.filter (V (n - 1)) ((G (n - 1)).Adj (x (n - 1)))
            (Classical.decPred _) Finset.univ,
          |(graphDegree (G (n - 1)) u : ℝ) -
            (graphDegree (G (n - 1)) (x (n - 1)) : ℝ)| / Real.sqrt 2) ∧
    (somborIndex (chainGraph n V G x y) >
        somborIndex (chainGraph 1 V G x y) +
        (∑ i ∈ Finset.range (n - 1),
          somborIndex (deleteVertexGraph (G (i + 1)) (x (i + 1)))) +
        ∑ i ∈ Finset.range (n - 1),
          ∑ u ∈ @Finset.filter (V (i + 1)) ((G (i + 1)).Adj (x (i + 1)))
              (Classical.decPred _) Finset.univ,
            |(graphDegree (G (i + 1)) u : ℝ) -
              (graphDegree (G (i + 1)) (x (i + 1)) : ℝ)| / Real.sqrt 2)

-- Theorem 2.8: bouquet of graphs lower bound.
def claim_8 : Prop :=
  ∀ (n : ℕ) (V : ℕ → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i),
    2 ≤ n → (∀ i, i < n → (G i).Connected) →
    somborIndex (bouquetGraph n V G x) >
      somborIndex (G 0) +
      (∑ i ∈ Finset.range (n - 1),
        somborIndex (deleteVertexGraph (G (i + 1)) (x (i + 1)))) +
      ∑ i ∈ Finset.range (n - 1),
        ∑ u ∈ @Finset.filter (V (i + 1)) ((G (i + 1)).Adj (x (i + 1)))
            (Classical.decPred _) Finset.univ,
          |(graphDegree (G (i + 1)) u : ℝ) -
            (graphDegree (G (i + 1)) (x (i + 1)) : ℝ)| / Real.sqrt 2

-- Theorem 3.1: spiro-chain S (q, h, k) with h at least 2. The distance
-- between the two contact vertices in a cycle is h, so 2 h at most q.
def claim_9 : Prop :=
  ∀ q h k : ℕ, [NeZero q] → 2 ≤ h → 2 * h ≤ q → 1 ≤ k →
    somborIndex (spiroGraph q h k) =
      (2 * (q : ℝ) * k - 8 * k + 8) * Real.sqrt 2 +
        (8 * (k : ℝ) - 8) * Real.sqrt 5

-- Theorem 3.2: spiro-chain S (q, 1, k), a chain of at least two cycles.
def claim_10 : Prop :=
  ∀ q k : ℕ, [NeZero q] → 3 ≤ q → 2 ≤ k →
    somborIndex (spiroGraph q 1 k) =
      (2 * (q : ℝ) * k - 2 * k - 4) * Real.sqrt 2 +
        4 * (k : ℝ) * Real.sqrt 5

-- Theorem 3.4: polyphenylene L (q, h, k) with h at least 2 and contact
-- distance h in each cycle, so 2 h at most q.
def claim_11 : Prop :=
  ∀ q h k : ℕ, [NeZero q] → 2 ≤ h → 2 * h ≤ q → 1 ≤ k →
    somborIndex (polyGraph q h k) =
      (2 * (q : ℝ) * k - 5 * k + 5) * Real.sqrt 2 +
        (4 * (k : ℝ) - 4) * Real.sqrt 13

-- Theorem 3.5: polyphenylene L (q, 1, k), a link of at least two cycles.
def claim_12 : Prop :=
  ∀ q k : ℕ, [NeZero q] → 3 ≤ q → 2 ≤ k →
    somborIndex (polyGraph q 1 k) =
      (2 * (q : ℝ) * k - 5) * Real.sqrt 2 + 2 * (k : ℝ) * Real.sqrt 13

end Audit.A8661
