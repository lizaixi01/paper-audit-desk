import Mathlib
import Audit.A4041

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6325

open Audit.A4041
open Finset

-- ============================================================
-- Part 1: Aztec Diamond Cell Characterization and Cardinality
-- ============================================================

private lemma inDiamond_iff (n : ℕ) (a b : ℤ) :
    inDiamond n a b ↔ Int.natAbs (2 * a + 1) + Int.natAbs (2 * b + 1) ≤ 2 * n := by
  unfold inDiamond
  omega

private lemma mem_aztecCells_iff (n : ℕ) (a b : ℤ) :
    (a, b) ∈ aztecCells n ↔ Int.natAbs (2 * a + 1) + Int.natAbs (2 * b + 1) ≤ 2 * n := by
  unfold aztecCells
  simp only [mem_filter, Finset.product_eq_sprod, mem_product, mem_Icc, inDiamond_iff]
  omega

private lemma aztecCells_zero : aztecCells 0 = ∅ := by
  ext ⟨a, b⟩
  simp only [mem_aztecCells_iff, notMem_empty, iff_false]
  omega

private lemma aztecCells_subset_succ (n : ℕ) : aztecCells n ⊆ aztecCells (n + 1) := by
  intro ⟨a, b⟩ h
  rw [mem_aztecCells_iff] at h ⊢
  omega

private lemma card_aztecCells_sdiff (n : ℕ) :
    (aztecCells (n + 1) \ aztecCells n).card = 4 * (n + 1) := by
  let f : Fin 4 × Fin (n + 1) → ℤ × ℤ := fun p =>
    match p.1 with
    | ⟨0, _⟩ => ((p.2 : ℤ), (n : ℤ) - (p.2 : ℤ))
    | ⟨1, _⟩ => (-((p.2 : ℤ) + 1), (n : ℤ) - (p.2 : ℤ))
    | ⟨2, _⟩ => (-((p.2 : ℤ) + 1), -((n : ℤ) - (p.2 : ℤ) + 1))
    | ⟨3, _⟩ => ((p.2 : ℤ), -((n : ℤ) - (p.2 : ℤ) + 1))
  have hbij : (aztecCells (n + 1) \ aztecCells n).card =
      (Finset.univ : Finset (Fin 4 × Fin (n + 1))).card := by
    symm
    apply Finset.card_bij (fun p _ => f p)
    · intro ⟨q, k⟩ _
      rw [mem_sdiff, mem_aztecCells_iff, mem_aztecCells_iff]
      fin_cases q <;> dsimp [f] <;> omega
    · intro ⟨q1, k1⟩ _ ⟨q2, k2⟩ _ heq
      fin_cases q1 <;> fin_cases q2 <;> dsimp [f] at heq <;>
        (simp only [Prod.mk.injEq] at heq; try omega) <;>
        (congr 1; apply Fin.ext; omega)
    · intro ⟨a, b⟩ h
      rw [mem_sdiff, mem_aztecCells_iff, mem_aztecCells_iff] at h
      by_cases ha : 0 ≤ a
      · by_cases hb : 0 ≤ b
        · refine ⟨(⟨0, by omega⟩, ⟨a.toNat, by omega⟩), mem_univ _, ?_⟩
          dsimp [f]; ext <;> omega
        · refine ⟨(⟨3, by omega⟩, ⟨a.toNat, by omega⟩), mem_univ _, ?_⟩
          dsimp [f]; ext <;> omega
      · by_cases hb : 0 ≤ b
        · refine ⟨(⟨1, by omega⟩, ⟨(-a - 1).toNat, by omega⟩), mem_univ _, ?_⟩
          dsimp [f]; ext <;> omega
        · refine ⟨(⟨2, by omega⟩, ⟨(-a - 1).toNat, by omega⟩), mem_univ _, ?_⟩
          dsimp [f]; ext <;> omega
  rw [hbij, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma card_aztecCells (n : ℕ) : (aztecCells n).card = 2 * n * (n + 1) := by
  induction n with
  | zero => simp [aztecCells_zero]
  | succ n ih =>
    have hsub := aztecCells_subset_succ n
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [card_aztecCells_sdiff, ih] at h
    nlinarith

private lemma card_dominoCells (d : (ℤ × ℤ) × Bool) : (dominoCells d).card = 2 := by
  rcases d with ⟨⟨a, b⟩, h⟩
  cases h <;> simp [dominoCells]

private lemma mem_tilings_iff (n : ℕ) (T : Finset ((ℤ × ℤ) × Bool)) :
    T ∈ tilings n ↔ IsTiling n T := by
  unfold tilings
  simp only [mem_filter, mem_powerset, and_iff_right_iff_imp]
  intro hT d hd
  unfold candidateDominoes
  simp only [mem_filter, Finset.product_eq_sprod, mem_product, mem_Icc, mem_univ, and_true]
  refine ⟨?_, fun c hc => hT.1 d hd c hc⟩
  have h1 : (d.1.1, d.1.2) ∈ dominoCells d := by
    rcases d with ⟨⟨a, b⟩, h⟩; cases h <;> simp [dominoCells]
  have h2 := hT.1 d hd (d.1.1, d.1.2) h1
  rw [mem_aztecCells_iff] at h2
  omega

private lemma card_of_isTiling {n : ℕ} {T : Finset ((ℤ × ℤ) × Bool)} (hT : IsTiling n T) :
    T.card = n * (n + 1) := by
  have hunion : T.biUnion dominoCells = aztecCells n := by
    ext c
    simp only [mem_biUnion]
    exact ⟨fun ⟨d, hd, hc⟩ => hT.1 d hd c hc, hT.2.2 c⟩
  have hdisj : (T : Set ((ℤ × ℤ) × Bool)).PairwiseDisjoint dominoCells := by
    intro d hd e he hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_iff_inter_eq_empty]
    exact hT.2.1 d hd e he hne
  have hcard : (T.biUnion dominoCells).card = ∑ d ∈ T, (dominoCells d).card :=
    Finset.card_biUnion hdisj
  rw [hunion, card_aztecCells] at hcard
  have hsum : ∑ d ∈ T, (dominoCells d).card = 2 * T.card := by
    calc ∑ d ∈ T, (dominoCells d).card = ∑ _d ∈ T, 2 :=
          Finset.sum_congr rfl (fun d _ => card_dominoCells d)
      _ = 2 * T.card := by simp [mul_comm]
  linarith

-- ============================================================
-- Part 2: The (n + 1)^2 Parity-Aligned 2x2 Blocks
-- ============================================================

private def blockCells (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(p.1, p.2), (p.1 + 1, p.2), (p.1, p.2 + 1), (p.1 + 1, p.2 + 1)}

private lemma mem_blockCells_iff (p c : ℤ × ℤ) :
    c ∈ blockCells p ↔ (c.1 = p.1 ∨ c.1 = p.1 + 1) ∧ (c.2 = p.2 ∨ c.2 = p.2 + 1) := by
  rcases p with ⟨a, b⟩
  rcases c with ⟨x, y⟩
  simp only [blockCells, mem_insert, mem_singleton, Prod.mk.injEq]
  tauto

private def blocks (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(n : ℤ) - 1) (n : ℤ)).product (Finset.Icc (-(n : ℤ) - 1) (n : ℤ))).filter
    (fun p => Int.natAbs (p.1 + 1) + Int.natAbs (p.2 + 1) ≤ n ∧ (p.1 + p.2) % 2 = (n : ℤ) % 2)

private lemma mem_blocks_iff (n : ℕ) (p : ℤ × ℤ) :
    p ∈ blocks n ↔ Int.natAbs (p.1 + 1) + Int.natAbs (p.2 + 1) ≤ n ∧ (p.1 + p.2) % 2 = (n : ℤ) % 2 := by
  rcases p with ⟨a, b⟩
  unfold blocks
  simp only [mem_filter, Finset.product_eq_sprod, mem_product, mem_Icc]
  omega

private lemma blockCells_subset_aztecCells {n : ℕ} {p : ℤ × ℤ} (hp : p ∈ blocks n) :
    ∀ c ∈ blockCells p, c ∈ aztecCells (n + 1) := by
  intro ⟨x, y⟩ hc
  rw [mem_blocks_iff] at hp
  rw [mem_blockCells_iff] at hc
  rw [mem_aztecCells_iff]
  omega

private lemma card_blocks (n : ℕ) : (blocks n).card = (n + 1) ^ 2 := by
  let g : Fin (n + 1) × Fin (n + 1) → ℤ × ℤ := fun q =>
    ((q.1 : ℤ) + (q.2 : ℤ) - (n : ℤ) - 1, (q.1 : ℤ) - (q.2 : ℤ) - 1)
  have hbij : (blocks n).card = (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).card := by
    symm
    apply Finset.card_bij (fun q _ => g q)
    · intro ⟨i, j⟩ _
      rw [mem_blocks_iff]
      dsimp [g]
      omega
    · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ heq
      dsimp [g] at heq
      simp only [Prod.mk.injEq] at heq
      apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
    · intro ⟨a, b⟩ hp
      rw [mem_blocks_iff] at hp
      have hi_nonneg : 0 ≤ a + b + (n : ℤ) + 2 := by omega
      have hj_nonneg : 0 ≤ a - b + (n : ℤ) := by omega
      refine ⟨(⟨((a + b + (n : ℤ) + 2) / 2).toNat, by omega⟩,
               ⟨((a - b + (n : ℤ)) / 2).toNat, by omega⟩), mem_univ _, ?_⟩
      dsimp [g]
      ext <;> omega
  rw [hbij, card_univ, Fintype.card_prod, Fintype.card_fin]
  ring

private def blockDom (p : ℤ × ℤ) : Finset ((ℤ × ℤ) × Bool) :=
  {((p.1, p.2), true), ((p.1, p.2 + 1), true),
   ((p.1, p.2), false), ((p.1 + 1, p.2), false)}

private lemma dominoCells_subset_blockCells {p : ℤ × ℤ} {d : (ℤ × ℤ) × Bool}
    (hd : d ∈ blockDom p) : ∀ c ∈ dominoCells d, c ∈ blockCells p := by
  intro ⟨x, y⟩ hc
  simp only [blockDom, mem_insert, mem_singleton] at hd
  rw [mem_blockCells_iff]
  rcases hd with rfl | rfl | rfl | rfl <;>
    (simp only [dominoCells, ↓reduceIte, Bool.false_eq_true, mem_insert, mem_singleton,
      Prod.mk.injEq] at hc; omega)

private def domBlock (n : ℕ) (d : (ℤ × ℤ) × Bool) : ℤ × ℤ :=
  if d.2 = true then
    if (d.1.1 + d.1.2) % 2 = (n : ℤ) % 2 then (d.1.1, d.1.2) else (d.1.1, d.1.2 - 1)
  else
    if (d.1.1 + d.1.2) % 2 = (n : ℤ) % 2 then (d.1.1, d.1.2) else (d.1.1 - 1, d.1.2)

private lemma mem_blockDom_iff_domBlock {n : ℕ} {p : ℤ × ℤ} (hp : p ∈ blocks n)
    (d : (ℤ × ℤ) × Bool) : d ∈ blockDom p ↔ domBlock n d = p := by
  rw [mem_blocks_iff] at hp
  rcases p with ⟨a, b⟩
  rcases d with ⟨⟨x, y⟩, h⟩
  cases h
  · simp only [blockDom, domBlock, mem_insert, mem_singleton, Prod.mk.injEq,
      Bool.false_eq_true, and_false, false_or, and_true, ↓reduceIte]
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  · simp only [blockDom, domBlock, mem_insert, mem_singleton, Prod.mk.injEq,
      Bool.true_eq_false, and_false, or_false, and_true, ↓reduceIte]
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega

private lemma domBlock_mem_blocks_of_aztec_succ {n : ℕ} {d : (ℤ × ℤ) × Bool}
    (hd : ∀ c ∈ dominoCells d, c ∈ aztecCells (n + 1)) : domBlock n d ∈ blocks n := by
  rcases d with ⟨⟨x, y⟩, h⟩
  cases h
  · have h1 := hd (x, y) (by simp [dominoCells])
    have h2 := hd (x, y + 1) (by simp [dominoCells])
    rw [mem_aztecCells_iff] at h1 h2
    simp only [domBlock, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> rw [mem_blocks_iff] <;> omega
  · have h1 := hd (x, y) (by simp [dominoCells])
    have h2 := hd (x + 1, y) (by simp [dominoCells])
    rw [mem_aztecCells_iff] at h1 h2
    simp only [domBlock, ↓reduceIte]
    split_ifs <;> rw [mem_blocks_iff] <;> omega

private lemma domBlock_mem_blocks_of_aztec {n : ℕ} {d : (ℤ × ℤ) × Bool}
    (hd : ∀ c ∈ dominoCells d, c ∈ aztecCells n) : domBlock n d ∈ blocks n :=
  domBlock_mem_blocks_of_aztec_succ (fun c hc => aztecCells_subset_succ n (hd c hc))

-- ============================================================
-- Part 3: Cell-to-Block Incidence (At Most 2 Blocks Per Cell)
-- ============================================================

private def cellBlock1 (n : ℕ) (c : ℤ × ℤ) : ℤ × ℤ :=
  if (c.1 + c.2) % 2 = (n : ℤ) % 2 then (c.1, c.2) else (c.1 - 1, c.2)

private def cellBlock2 (n : ℕ) (c : ℤ × ℤ) : ℤ × ℤ :=
  if (c.1 + c.2) % 2 = (n : ℤ) % 2 then (c.1 - 1, c.2 - 1) else (c.1, c.2 - 1)

private lemma cellBlock1_ne_cellBlock2 (n : ℕ) (c : ℤ × ℤ) :
    cellBlock1 n c ≠ cellBlock2 n c := by
  unfold cellBlock1 cellBlock2
  split_ifs <;> intro h <;> (simp only [Prod.mk.injEq] at h; omega)

private lemma mem_blockCells_iff_cellBlocks {n : ℕ} {p : ℤ × ℤ} (hp : p ∈ blocks n) (c : ℤ × ℤ) :
    c ∈ blockCells p ↔ p = cellBlock1 n c ∨ p = cellBlock2 n c := by
  rw [mem_blocks_iff] at hp
  rcases p with ⟨a, b⟩
  rcases c with ⟨x, y⟩
  rw [mem_blockCells_iff]
  unfold cellBlock1 cellBlock2
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

private lemma cellBlocks_mem_of_aztec {n : ℕ} {c : ℤ × ℤ} (hc : c ∈ aztecCells n) :
    cellBlock1 n c ∈ blocks n ∧ cellBlock2 n c ∈ blocks n := by
  rcases c with ⟨x, y⟩
  rw [mem_aztecCells_iff] at hc
  unfold cellBlock1 cellBlock2
  split_ifs <;> (constructor <;> rw [mem_blocks_iff] <;> omega)

private lemma cellBlocks_xor_of_rim {n : ℕ} {c : ℤ × ℤ}
    (hc1 : c ∈ aztecCells (n + 1)) (hc0 : c ∉ aztecCells n) :
    (cellBlock1 n c ∈ blocks n ∧ cellBlock2 n c ∉ blocks n) ∨
    (cellBlock1 n c ∉ blocks n ∧ cellBlock2 n c ∈ blocks n) := by
  rcases c with ⟨x, y⟩
  rw [mem_aztecCells_iff] at hc1 hc0
  unfold cellBlock1 cellBlock2
  split_ifs <;> simp only [mem_blocks_iff] <;> omega

-- ============================================================
-- Part 4: Local Block Structure, Flip, Fill, and Coverage
-- ============================================================

private def restrictBlock (T : Finset ((ℤ × ℤ) × Bool)) (p : ℤ × ℤ) : Finset ((ℤ × ℤ) × Bool) :=
  T ∩ blockDom p

private def blockCovers (T : Finset ((ℤ × ℤ) × Bool)) (p c : ℤ × ℤ) : Prop :=
  ∃ d ∈ restrictBlock T p, c ∈ dominoCells d

private instance (T : Finset ((ℤ × ℤ) × Bool)) (p c : ℤ × ℤ) : Decidable (blockCovers T p c) := by
  unfold blockCovers; infer_instance

private def hPair (p : ℤ × ℤ) : Finset ((ℤ × ℤ) × Bool) :=
  {((p.1, p.2), true), ((p.1, p.2 + 1), true)}

private def vPair (p : ℤ × ℤ) : Finset ((ℤ × ℤ) × Bool) :=
  {((p.1, p.2), false), ((p.1 + 1, p.2), false)}

private def fillBlock (p : ℤ × ℤ) (horiz : Bool) : Finset ((ℤ × ℤ) × Bool) :=
  if horiz then hPair p else vPair p

private def flipDom (p : ℤ × ℤ) (d : (ℤ × ℤ) × Bool) : (ℤ × ℤ) × Bool :=
  if d.2 = true then
    if d.1.2 = p.2 then ((p.1, p.2 + 1), true) else ((p.1, p.2), true)
  else
    if d.1.1 = p.1 then ((p.1 + 1, p.2), false) else ((p.1, p.2), false)

private lemma hPair_subset_blockDom (p : ℤ × ℤ) : hPair p ⊆ blockDom p := by
  intro d hd
  simp only [hPair, blockDom, mem_insert, mem_singleton] at hd ⊢
  tauto

private lemma vPair_subset_blockDom (p : ℤ × ℤ) : vPair p ⊆ blockDom p := by
  intro d hd
  simp only [vPair, blockDom, mem_insert, mem_singleton] at hd ⊢
  tauto

private lemma fillBlock_subset_blockDom (p : ℤ × ℤ) (h : Bool) : fillBlock p h ⊆ blockDom p := by
  cases h
  · exact vPair_subset_blockDom p
  · exact hPair_subset_blockDom p

private lemma hPair_ne_vPair (p : ℤ × ℤ) : hPair p ≠ vPair p := by
  intro h
  have hmem : ((p.1, p.2), true) ∈ hPair p := by simp [hPair]
  rw [h] at hmem
  simp [vPair] at hmem

private lemma fillBlock_disjoint (p : ℤ × ℤ) (h : Bool) :
    ∀ d ∈ fillBlock p h, ∀ e ∈ fillBlock p h, d ≠ e → dominoCells d ∩ dominoCells e = ∅ := by
  intro d hd e he hne
  cases h
  · simp only [fillBlock, Bool.false_eq_true, ↓reduceIte, vPair, mem_insert, mem_singleton] at hd he
    rcases hd with rfl | rfl <;> rcases he with rfl | rfl
    · exact False.elim (hne rfl)
    · ext ⟨x, y⟩; simp only [mem_inter, dominoCells, Bool.false_eq_true, ↓reduceIte, mem_insert,
        mem_singleton, notMem_empty, Prod.mk.injEq, iff_false]; omega
    · ext ⟨x, y⟩; simp only [mem_inter, dominoCells, Bool.false_eq_true, ↓reduceIte, mem_insert,
        mem_singleton, notMem_empty, Prod.mk.injEq, iff_false]; omega
    · exact False.elim (hne rfl)
  · simp only [fillBlock, ↓reduceIte, hPair, mem_insert, mem_singleton] at hd he
    rcases hd with rfl | rfl <;> rcases he with rfl | rfl
    · exact False.elim (hne rfl)
    · ext ⟨x, y⟩; simp only [mem_inter, dominoCells, ↓reduceIte, mem_insert,
        mem_singleton, notMem_empty, Prod.mk.injEq, iff_false]; omega
    · ext ⟨x, y⟩; simp only [mem_inter, dominoCells, ↓reduceIte, mem_insert,
        mem_singleton, notMem_empty, Prod.mk.injEq, iff_false]; omega
    · exact False.elim (hne rfl)

private lemma fillBlock_covers (p : ℤ × ℤ) (h : Bool) :
    ∀ c ∈ blockCells p, ∃ d ∈ fillBlock p h, c ∈ dominoCells d := by
  intro ⟨x, y⟩ hc
  rw [mem_blockCells_iff] at hc
  cases h
  · simp only [fillBlock, Bool.false_eq_true, ↓reduceIte, vPair, mem_insert, mem_singleton]
    rcases hc.1 with hx | hx
    · exact ⟨((p.1, p.2), false), Or.inl rfl, by
        simp only [dominoCells, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton,
          Prod.mk.injEq]; omega⟩
    · exact ⟨((p.1 + 1, p.2), false), Or.inr rfl, by
        simp only [dominoCells, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton,
          Prod.mk.injEq]; omega⟩
  · simp only [fillBlock, ↓reduceIte, hPair, mem_insert, mem_singleton]
    rcases hc.2 with hy | hy
    · exact ⟨((p.1, p.2), true), Or.inl rfl, by
        simp only [dominoCells, ↓reduceIte, mem_insert, mem_singleton, Prod.mk.injEq]; omega⟩
    · exact ⟨((p.1, p.2 + 1), true), Or.inr rfl, by
        simp only [dominoCells, ↓reduceIte, mem_insert, mem_singleton, Prod.mk.injEq]; omega⟩

private lemma flipDom_mem_blockDom {p : ℤ × ℤ} {d : (ℤ × ℤ) × Bool} (hd : d ∈ blockDom p) :
    flipDom p d ∈ blockDom p := by
  simp only [blockDom, mem_insert, mem_singleton] at hd ⊢
  rcases hd with rfl | rfl | rfl | rfl <;> simp [flipDom]

private lemma flipDom_cells_iff {p : ℤ × ℤ} {d : (ℤ × ℤ) × Bool} (hd : d ∈ blockDom p)
    {c : ℤ × ℤ} (hc : c ∈ blockCells p) :
    c ∈ dominoCells (flipDom p d) ↔ c ∉ dominoCells d := by
  rcases p with ⟨a, b⟩
  rcases c with ⟨x, y⟩
  rw [mem_blockCells_iff] at hc
  simp only [blockDom, mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl <;>
    (simp only [flipDom, dominoCells, mem_insert, mem_singleton, Prod.mk.injEq,
      ↓reduceIte, Bool.false_eq_true, add_eq_left, one_ne_zero]; omega)

private lemma dominoCells_inj {d e : (ℤ × ℤ) × Bool} (h : dominoCells d = dominoCells e) :
    d = e := by
  rcases d with ⟨⟨a1, b1⟩, h1⟩
  rcases e with ⟨⟨a2, b2⟩, h2⟩
  have hm := Finset.ext_iff.mp h
  cases h1 <;> cases h2
  · have p1 := (hm (a1, b1)).mp (by simp [dominoCells])
    have p2 := (hm (a1, b1 + 1)).mp (by simp [dominoCells])
    simp only [dominoCells, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton,
      Prod.mk.injEq] at p1 p2
    have ha : a1 = a2 := by omega
    have hb : b1 = b2 := by omega
    subst ha; subst hb; rfl
  · have p1 := (hm (a1, b1)).mp (by simp [dominoCells])
    have p2 := (hm (a1, b1 + 1)).mp (by simp [dominoCells])
    simp only [dominoCells, ↓reduceIte, mem_insert, mem_singleton, Prod.mk.injEq] at p1 p2
    omega
  · have p1 := (hm (a1, b1)).mp (by simp [dominoCells])
    have p2 := (hm (a1 + 1, b1)).mp (by simp [dominoCells])
    simp only [dominoCells, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton,
      Prod.mk.injEq] at p1 p2
    omega
  · have p1 := (hm (a1, b1)).mp (by simp [dominoCells])
    have p2 := (hm (a1 + 1, b1)).mp (by simp [dominoCells])
    simp only [dominoCells, ↓reduceIte, mem_insert, mem_singleton, Prod.mk.injEq] at p1 p2
    have ha : a1 = a2 := by omega
    have hb : b1 = b2 := by omega
    subst ha; subst hb; rfl

private lemma local_disjoint_classify (p : ℤ × ℤ) (S : Finset ((ℤ × ℤ) × Bool))
    (hSsub : S ⊆ blockDom p)
    (hSdisj : ∀ d ∈ S, ∀ e ∈ S, d ≠ e → dominoCells d ∩ dominoCells e = ∅) :
    S = ∅ ∨ (∃ d ∈ blockDom p, S = {d}) ∨ S = hPair p ∨ S = vPair p := by
  set d1 : (ℤ × ℤ) × Bool := ((p.1, p.2), true)
  set d2 : (ℤ × ℤ) × Bool := ((p.1, p.2 + 1), true)
  set d3 : (ℤ × ℤ) × Bool := ((p.1, p.2), false)
  set d4 : (ℤ × ℤ) × Bool := ((p.1 + 1, p.2), false)
  have h13 : ¬ (d1 ∈ S ∧ d3 ∈ S) := by
    rintro ⟨h1, h3⟩
    have hne : d1 ≠ d3 := by simp [d1, d3]
    have hempty := hSdisj d1 h1 d3 h3 hne
    have hc : (p.1, p.2) ∈ dominoCells d1 ∩ dominoCells d3 := by
      simp [d1, d3, dominoCells]
    rw [hempty] at hc
    exact notMem_empty _ hc
  have h14 : ¬ (d1 ∈ S ∧ d4 ∈ S) := by
    rintro ⟨h1, h4⟩
    have hne : d1 ≠ d4 := by simp [d1, d4]
    have hempty := hSdisj d1 h1 d4 h4 hne
    have hc : (p.1 + 1, p.2) ∈ dominoCells d1 ∩ dominoCells d4 := by
      simp [d1, d4, dominoCells]
    rw [hempty] at hc
    exact notMem_empty _ hc
  have h23 : ¬ (d2 ∈ S ∧ d3 ∈ S) := by
    rintro ⟨h2, h3⟩
    have hne : d2 ≠ d3 := by simp [d2, d3]
    have hempty := hSdisj d2 h2 d3 h3 hne
    have hc : (p.1, p.2 + 1) ∈ dominoCells d2 ∩ dominoCells d3 := by
      simp [d2, d3, dominoCells]
    rw [hempty] at hc
    exact notMem_empty _ hc
  have h24 : ¬ (d2 ∈ S ∧ d4 ∈ S) := by
    rintro ⟨h2, h4⟩
    have hne : d2 ≠ d4 := by simp [d2, d4]
    have hempty := hSdisj d2 h2 d4 h4 hne
    have hc : (p.1 + 1, p.2 + 1) ∈ dominoCells d2 ∩ dominoCells d4 := by
      simp [d2, d4, dominoCells]
    rw [hempty] at hc
    exact notMem_empty _ hc
  have hmem : ∀ d ∈ S, d = d1 ∨ d = d2 ∨ d = d3 ∨ d = d4 := by
    intro d hd
    have h := hSsub hd
    simp only [blockDom, mem_insert, mem_singleton] at h
    exact h
  by_cases b1 : d1 ∈ S <;> by_cases b2 : d2 ∈ S <;> by_cases b3 : d3 ∈ S <;> by_cases b4 : d4 ∈ S
  · exact False.elim (h13 ⟨b1, b3⟩)
  · exact False.elim (h13 ⟨b1, b3⟩)
  · exact False.elim (h14 ⟨b1, b4⟩)
  · right; right; left
    ext d; simp only [hPair, mem_insert, mem_singleton]
    exact ⟨fun hd => by rcases hmem d hd with rfl | rfl | rfl | rfl <;> tauto,
           fun hd => by rcases hd with rfl | rfl <;> assumption⟩
  · exact False.elim (h13 ⟨b1, b3⟩)
  · exact False.elim (h13 ⟨b1, b3⟩)
  · exact False.elim (h14 ⟨b1, b4⟩)
  · right; left; refine ⟨d1, by simp [blockDom, d1], ?_⟩
    ext d; simp only [mem_singleton]
    exact ⟨fun hd => by rcases hmem d hd with rfl | rfl | rfl | rfl <;> tauto,
           fun hd => by subst hd; exact b1⟩
  · exact False.elim (h23 ⟨b2, b3⟩)
  · exact False.elim (h23 ⟨b2, b3⟩)
  · exact False.elim (h24 ⟨b2, b4⟩)
  · right; left; refine ⟨d2, by simp [blockDom, d2], ?_⟩
    ext d; simp only [mem_singleton]
    exact ⟨fun hd => by rcases hmem d hd with rfl | rfl | rfl | rfl <;> tauto,
           fun hd => by subst hd; exact b2⟩
  · right; right; right
    ext d; simp only [vPair, mem_insert, mem_singleton]
    exact ⟨fun hd => by rcases hmem d hd with rfl | rfl | rfl | rfl <;> tauto,
           fun hd => by rcases hd with rfl | rfl <;> assumption⟩
  · right; left; refine ⟨d3, by simp [blockDom, d3], ?_⟩
    ext d; simp only [mem_singleton]
    exact ⟨fun hd => by rcases hmem d hd with rfl | rfl | rfl | rfl <;> tauto,
           fun hd => by subst hd; exact b3⟩
  · right; left; refine ⟨d4, by simp [blockDom, d4], ?_⟩
    ext d; simp only [mem_singleton]
    exact ⟨fun hd => by rcases hmem d hd with rfl | rfl | rfl | rfl <;> tauto,
           fun hd => by subst hd; exact b4⟩
  · left
    ext d; simp only [notMem_empty, iff_false]
    intro hd; rcases hmem d hd with rfl | rfl | rfl | rfl <;> tauto

private lemma card_hPair (p : ℤ × ℤ) : (hPair p).card = 2 := by
  rw [hPair, card_pair]
  intro h; simp only [Prod.mk.injEq] at h; omega

private lemma card_vPair (p : ℤ × ℤ) : (vPair p).card = 2 := by
  rw [vPair, card_pair]
  intro h; simp only [Prod.mk.injEq] at h; omega

private lemma restrictBlock_classify {m : ℕ} {T : Finset ((ℤ × ℤ) × Bool)} (hT : IsTiling m T)
    (p : ℤ × ℤ) :
    restrictBlock T p = ∅ ∨ (∃ d ∈ blockDom p, restrictBlock T p = {d}) ∨
    restrictBlock T p = hPair p ∨ restrictBlock T p = vPair p :=
  local_disjoint_classify p (restrictBlock T p) inter_subset_right
    (fun d hd e he hne => hT.2.1 d (mem_of_mem_inter_left hd) e (mem_of_mem_inter_left he) hne)

-- ============================================================
-- Part 5: The Bipartite Shuffling Relation and Fiber Bijections
-- ============================================================

private def ShuffleRel (n : ℕ) (T T' : Finset ((ℤ × ℤ) × Bool)) : Prop :=
  ∀ p ∈ blocks n, ∀ c ∈ blockCells p, blockCovers T' p c ↔ ¬ blockCovers T p c

private instance (n : ℕ) (T T' : Finset ((ℤ × ℤ) × Bool)) : Decidable (ShuffleRel n T T') := by
  unfold ShuffleRel; infer_instance

private lemma rel_symm {n : ℕ} {T T' : Finset ((ℤ × ℤ) × Bool)} :
    ShuffleRel n T T' ↔ ShuffleRel n T' T := by
  unfold ShuffleRel
  constructor <;> intro h p hp c hc <;> have hpc := h p hp c hc <;> tauto

private def emptyBlocks (n : ℕ) (T : Finset ((ℤ × ℤ) × Bool)) : Finset (ℤ × ℤ) :=
  (blocks n).filter (fun p => restrictBlock T p = ∅)

private def fullBlocks (n : ℕ) (T : Finset ((ℤ × ℤ) × Bool)) : Finset (ℤ × ℤ) :=
  (blocks n).filter (fun p => (restrictBlock T p).card = 2)

private lemma sum_restrictBlock_card_of_tilings {n : ℕ} {T : Finset ((ℤ × ℤ) × Bool)}
    (hT : IsTiling n T) :
    ∑ p ∈ blocks n, (restrictBlock T p).card = T.card := by
  have hpart : T = (blocks n).biUnion (fun p => restrictBlock T p) := by
    ext d
    simp only [mem_biUnion, restrictBlock, mem_inter]
    constructor
    · intro hd
      have hp : domBlock n d ∈ blocks n := domBlock_mem_blocks_of_aztec (hT.1 d hd)
      exact ⟨domBlock n d, hp, hd, (mem_blockDom_iff_domBlock hp d).mpr rfl⟩
    · rintro ⟨_, _, hd, _⟩
      exact hd
  have hdisj : (blocks n : Set (ℤ × ℤ)).PairwiseDisjoint (fun p => restrictBlock T p) := by
    intro p hp q hq hpq
    dsimp only [Function.onFun]
    rw [Finset.disjoint_iff_inter_eq_empty]
    ext d
    simp only [mem_inter, restrictBlock, notMem_empty, iff_false]
    rintro ⟨⟨_, hdp⟩, ⟨_, hdq⟩⟩
    have h1 := (mem_blockDom_iff_domBlock hp d).mp hdp
    have h2 := (mem_blockDom_iff_domBlock hq d).mp hdq
    exact hpq (h1.symm.trans h2)
  conv_rhs => rw [hpart]
  exact (Finset.card_biUnion hdisj).symm

private lemma card_emptyBlocks_eq {n : ℕ} {T : Finset ((ℤ × ℤ) × Bool)} (hT : IsTiling n T) :
    (emptyBlocks n T).card = (fullBlocks n T).card + (n + 1) := by
  have h1 : ∑ p ∈ blocks n, ((restrictBlock T p).card +
      if restrictBlock T p = ∅ then 1 else 0) =
      ∑ p ∈ blocks n, (1 + if (restrictBlock T p).card = 2 then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro p _
    rcases restrictBlock_classify hT p with h0 | ⟨d, _, h1⟩ | hh | hv
    · simp [h0]
    · simp [h1]
    · simp [hh, card_hPair, show hPair p ≠ ∅ by simp [hPair]]
    · simp [hv, card_vPair, show vPair p ≠ ∅ by simp [vPair]]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
  rw [sum_restrictBlock_card_of_tilings hT, card_of_isTiling hT] at h1
  simp only [Finset.sum_boole, Nat.cast_id, Finset.sum_const, smul_eq_mul, mul_one,
    card_blocks] at h1
  change n * (n + 1) + (emptyBlocks n T).card = (n + 1) ^ 2 + (fullBlocks n T).card at h1
  have hsq : (n + 1) ^ 2 = n * (n + 1) + (n + 1) := by ring
  omega

private lemma blockCovers_all_iff_card_two {m : ℕ} {T : Finset ((ℤ × ℤ) × Bool)}
    (hT : IsTiling m T) (p : ℤ × ℤ) :
    (∀ c ∈ blockCells p, blockCovers T p c) ↔ (restrictBlock T p).card = 2 := by
  rcases restrictBlock_classify hT p with h0 | ⟨d, hd, h1⟩ | hh | hv
  · constructor
    · intro hall
      obtain ⟨d, hd, _⟩ := hall (p.1, p.2) (by simp [blockCells])
      rw [h0] at hd
      exact False.elim (notMem_empty _ hd)
    · intro hc; rw [h0] at hc; simp at hc
  · constructor
    · intro hall
      have hflip_sub := dominoCells_subset_blockCells (flipDom_mem_blockDom hd)
      have hc0 : ((flipDom p d).1.1, (flipDom p d).1.2) ∈ dominoCells (flipDom p d) := by
        rcases flipDom p d with ⟨⟨a, b⟩, h⟩; cases h <;> simp [dominoCells]
      have hcb : ((flipDom p d).1.1, (flipDom p d).1.2) ∈ blockCells p := hflip_sub _ hc0
      obtain ⟨e, he, hce⟩ := hall _ hcb
      rw [h1, mem_singleton] at he
      subst he
      exact False.elim (((flipDom_cells_iff hd hcb).mp hc0) hce)
    · intro hc; rw [h1] at hc; simp at hc
  · rw [hh, card_hPair]
    refine ⟨fun _ => rfl, fun _ c hc => ?_⟩
    simpa [blockCovers, hh, fillBlock] using fillBlock_covers p true c hc
  · rw [hv, card_vPair]
    refine ⟨fun _ => rfl, fun _ c hc => ?_⟩
    simpa [blockCovers, hv, fillBlock] using fillBlock_covers p false c hc

private lemma blockCovers_none_iff_empty {T : Finset ((ℤ × ℤ) × Bool)}
    (p : ℤ × ℤ) :
    (∀ c ∈ blockCells p, ¬ blockCovers T p c) ↔ restrictBlock T p = ∅ := by
  constructor
  · intro hnone
    ext d
    simp only [notMem_empty, iff_false]
    intro hd
    have hbd : d ∈ blockDom p := mem_of_mem_inter_right hd
    have hc0 : (d.1.1, d.1.2) ∈ dominoCells d := by
      rcases d with ⟨⟨a, b⟩, h⟩; cases h <;> simp [dominoCells]
    exact hnone _ (dominoCells_subset_blockCells hbd _ hc0) ⟨d, hd, hc0⟩
  · intro hemp c _ ⟨d, hd, _⟩
    rw [hemp] at hd
    exact notMem_empty _ hd

private lemma rel_full_eq_empty {n : ℕ} {T T' : Finset ((ℤ × ℤ) × Bool)}
    (hT : IsTiling n T) (hrel : ShuffleRel n T T') :
    fullBlocks n T = emptyBlocks n T' := by
  ext p
  simp only [fullBlocks, emptyBlocks, mem_filter]
  constructor
  · rintro ⟨hp, hcard⟩
    refine ⟨hp, (blockCovers_none_iff_empty (T := T') p).mp ?_⟩
    intro c hc
    rw [hrel p hp c hc, not_not]
    exact (blockCovers_all_iff_card_two hT p).mpr hcard c hc
  · rintro ⟨hp, hemp⟩
    refine ⟨hp, (blockCovers_all_iff_card_two hT p).mp ?_⟩
    intro c hc
    have hnot := (blockCovers_none_iff_empty (T := T') p).mpr hemp c hc
    rw [hrel p hp c hc, not_not] at hnot
    exact hnot

private def stepBlock (T : Finset ((ℤ × ℤ) × Bool)) (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    Finset ((ℤ × ℤ) × Bool) :=
  if restrictBlock T p = ∅ then
    fillBlock p (decide (p ∈ S))
  else if (restrictBlock T p).card = 1 then
    (restrictBlock T p).image (flipDom p)
  else
    ∅

private def stepTiling (n : ℕ) (T : Finset ((ℤ × ℤ) × Bool)) (S : Finset (ℤ × ℤ)) :
    Finset ((ℤ × ℤ) × Bool) :=
  (blocks n).biUnion (stepBlock T S)

private lemma stepBlock_subset_blockDom (T : Finset ((ℤ × ℤ) × Bool)) (S : Finset (ℤ × ℤ))
    (p : ℤ × ℤ) : stepBlock T S p ⊆ blockDom p := by
  unfold stepBlock
  split_ifs
  · exact fillBlock_subset_blockDom p _
  · intro d hd
    rw [mem_image] at hd
    rcases hd with ⟨e, he, rfl⟩
    exact flipDom_mem_blockDom (mem_of_mem_inter_right he)
  · exact empty_subset _

private lemma restrictBlock_stepTiling {n : ℕ} (T : Finset ((ℤ × ℤ) × Bool)) (S : Finset (ℤ × ℤ))
    {p : ℤ × ℤ} (hp : p ∈ blocks n) :
    restrictBlock (stepTiling n T S) p = stepBlock T S p := by
  ext d
  simp only [restrictBlock, stepTiling, mem_inter, mem_biUnion]
  constructor
  · rintro ⟨⟨q, hq, hdq⟩, hdp⟩
    have h1 := (mem_blockDom_iff_domBlock hq d).mp (stepBlock_subset_blockDom T S q hdq)
    have h2 := (mem_blockDom_iff_domBlock hp d).mp hdp
    have hqp : q = p := h1.symm.trans h2
    subst hqp
    exact hdq
  · intro hdp
    exact ⟨⟨p, hp, hdp⟩, stepBlock_subset_blockDom T S p hdp⟩

private lemma stepBlock_disjoint (T : Finset ((ℤ × ℤ) × Bool))
    (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    ∀ d ∈ stepBlock T S p, ∀ e ∈ stepBlock T S p, d ≠ e → dominoCells d ∩ dominoCells e = ∅ := by
  unfold stepBlock
  split_ifs with h0 h1
  · exact fillBlock_disjoint p _
  · intro d hd e he hne
    rw [mem_image] at hd he
    rcases hd with ⟨d0, hd0, rfl⟩
    rcases he with ⟨e0, he0, rfl⟩
    rw [Finset.card_eq_one] at h1
    rcases h1 with ⟨u, hu⟩
    rw [hu, mem_singleton] at hd0 he0
    subst hd0; subst he0
    exact False.elim (hne rfl)
  · intro d hd; exact False.elim (notMem_empty _ hd)

private lemma stepTiling_rel {m n : ℕ} {T : Finset ((ℤ × ℤ) × Bool)} (hT : IsTiling m T)
    (S : Finset (ℤ × ℤ)) :
    ShuffleRel n T (stepTiling n T S) := by
  intro p hp c hc
  unfold blockCovers
  rw [restrictBlock_stepTiling T S hp]
  rcases restrictBlock_classify hT p with h0 | ⟨d, hd, h1⟩ | hh | hv
  · simp only [stepBlock, h0, ↓reduceIte, notMem_empty, false_and, exists_false, not_false_eq_true,
      iff_true]
    exact fillBlock_covers p _ c hc
  · have hne : restrictBlock T p ≠ ∅ := by rw [h1]; simp
    have hcard : (restrictBlock T p).card = 1 := by rw [h1]; simp
    simp only [stepBlock, hne, hcard, ↓reduceIte]
    rw [h1]
    simp only [image_singleton, mem_singleton, exists_eq_left]
    exact flipDom_cells_iff hd hc
  · have hne : restrictBlock T p ≠ ∅ := by rw [hh]; simp [hPair]
    have hcard : (restrictBlock T p).card ≠ 1 := by rw [hh, card_hPair]; omega
    simp only [stepBlock, hne, hcard, ↓reduceIte, notMem_empty, false_and, exists_false,
      false_iff, not_not]
    simpa [hh, fillBlock] using fillBlock_covers p true c hc
  · have hne : restrictBlock T p ≠ ∅ := by rw [hv]; simp [vPair]
    have hcard : (restrictBlock T p).card ≠ 1 := by rw [hv, card_vPair]; omega
    simp only [stepBlock, hne, hcard, ↓reduceIte, notMem_empty, false_and, exists_false,
      false_iff, not_not]
    simpa [hv, fillBlock] using fillBlock_covers p false c hc

private lemma blockCovers_of_isTiling_unique {m n : ℕ} {T : Finset ((ℤ × ℤ) × Bool)}
    (hT : IsTiling m T) (hm : m = n ∨ m = n + 1) {c : ℤ × ℤ} (hc : c ∈ aztecCells m) :
    ∃! p, p ∈ blocks n ∧ blockCovers T p c := by
  obtain ⟨d, hd, hcd⟩ := hT.2.2 c hc
  have hsub : ∀ c' ∈ dominoCells d, c' ∈ aztecCells (n + 1) := by
    rcases hm with hmn | hmn
    · subst hmn; exact fun c' hc' => aztecCells_subset_succ m (hT.1 d hd c' hc')
    · rw [← hmn]; exact hT.1 d hd
  have hp : domBlock n d ∈ blocks n := domBlock_mem_blocks_of_aztec_succ hsub
  refine ⟨domBlock n d, ⟨hp, ⟨d, mem_inter.mpr ⟨hd, (mem_blockDom_iff_domBlock hp d).mpr rfl⟩, hcd⟩⟩, ?_⟩
  rintro q ⟨hq, ⟨e, he, hce⟩⟩
  have heT : e ∈ T := mem_of_mem_inter_left he
  have hed : e = d := by
    by_contra hne
    have hempty := hT.2.1 e heT d hd hne
    have hmem : c ∈ dominoCells e ∩ dominoCells d := mem_inter.mpr ⟨hce, hcd⟩
    rw [hempty] at hmem
    exact notMem_empty _ hmem
  subst hed
  exact ((mem_blockDom_iff_domBlock hq e).mp (mem_of_mem_inter_right he)).symm

private lemma stepTiling_disjoint_core {m n : ℕ} {T : Finset ((ℤ × ℤ) × Bool)}
    (hT : IsTiling m T) (hm : m = n ∨ m = n + 1) (S : Finset (ℤ × ℤ)) :
    ∀ d ∈ stepTiling n T S, ∀ e ∈ stepTiling n T S, d ≠ e →
      dominoCells d ∩ dominoCells e = ∅ := by
  intro d hd e he hne
  ext c
  simp only [mem_inter, notMem_empty, iff_false]
  rintro ⟨hcd, hce⟩
  have hrel := stepTiling_rel (n := n) hT S
  simp only [stepTiling, mem_biUnion] at hd he
  rcases hd with ⟨p, hp, hdp⟩
  rcases he with ⟨q, hq, heq⟩
  by_cases hpq : p = q
  · subst hpq
    have hempty := stepBlock_disjoint T S p d hdp e heq hne
    have hmem : c ∈ dominoCells d ∩ dominoCells e := mem_inter.mpr ⟨hcd, hce⟩
    rw [hempty] at hmem
    exact notMem_empty _ hmem
  · have hcp : c ∈ blockCells p := dominoCells_subset_blockCells (stepBlock_subset_blockDom T S p hdp) c hcd
    have hcq : c ∈ blockCells q := dominoCells_subset_blockCells (stepBlock_subset_blockDom T S q heq) c hce
    have hcov_p : blockCovers (stepTiling n T S) p c := by
      unfold blockCovers; rw [restrictBlock_stepTiling T S hp]; exact ⟨d, hdp, hcd⟩
    have hcov_q : blockCovers (stepTiling n T S) q c := by
      unfold blockCovers; rw [restrictBlock_stepTiling T S hq]; exact ⟨e, heq, hce⟩
    have hnot_p : ¬ blockCovers T p c := (hrel p hp c hcp).mp hcov_p
    have hnot_q : ¬ blockCovers T q c := (hrel q hq c hcq).mp hcov_q
    have hp12 := (mem_blockCells_iff_cellBlocks hp c).mp hcp
    have hq12 := (mem_blockCells_iff_cellBlocks hq c).mp hcq
    have hboth : cellBlock1 n c ∈ blocks n ∧ cellBlock2 n c ∈ blocks n := by
      rcases hp12 with rfl | rfl <;> rcases hq12 with h2 | h2
      · exact False.elim (hpq h2.symm)
      · exact ⟨hp, h2 ▸ hq⟩
      · exact ⟨h2 ▸ hq, hp⟩
      · exact False.elim (hpq h2.symm)
    have hc_in_succ : c ∈ aztecCells (n + 1) := blockCells_subset_aztecCells hp c hcp
    have hc_in_n : c ∈ aztecCells n := by
      by_contra hc0
      rcases cellBlocks_xor_of_rim hc_in_succ hc0 with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 hboth.2
      · exact h1 hboth.1
    have hc_in_m : c ∈ aztecCells m := by
      rcases hm with rfl | rfl
      · exact hc_in_n
      · exact hc_in_succ
    obtain ⟨r, ⟨hr, hrcov⟩, _⟩ := blockCovers_of_isTiling_unique hT hm hc_in_m
    have hrc : c ∈ blockCells r := by
      rcases hrcov with ⟨dr, hdr, hcdr⟩
      exact dominoCells_subset_blockCells (mem_of_mem_inter_right hdr) c hcdr
    have hr12 := (mem_blockCells_iff_cellBlocks hr c).mp hrc
    have hrpq : r = p ∨ r = q := by
      rcases hp12 with hp1 | hp2 <;> rcases hq12 with hq1 | hq2 <;>
        rcases hr12 with hr1 | hr2 <;> simp_all
    rcases hrpq with rfl | rfl
    · exact hnot_p hrcov
    · exact hnot_q hrcov

private lemma stepTiling_isTiling_succ {n : ℕ} {T : Finset ((ℤ × ℤ) × Bool)}
    (hT : IsTiling n T) (S : Finset (ℤ × ℤ)) :
    IsTiling (n + 1) (stepTiling n T S) := by
  have hrel := stepTiling_rel (n := n) hT S
  refine ⟨?_, stepTiling_disjoint_core hT (Or.inl rfl) S, ?_⟩
  · intro d hd c hc
    simp only [stepTiling, mem_biUnion] at hd
    rcases hd with ⟨p, hp, hdp⟩
    exact blockCells_subset_aztecCells hp c
      (dominoCells_subset_blockCells (stepBlock_subset_blockDom T S p hdp) c hc)
  · intro c hc1
    by_cases hc0 : c ∈ aztecCells n
    · obtain ⟨hb1, hb2⟩ := cellBlocks_mem_of_aztec hc0
      obtain ⟨r, ⟨hr, hrcov⟩, huniq⟩ := blockCovers_of_isTiling_unique hT (Or.inl rfl) hc0
      have hrc : c ∈ blockCells r := by
        rcases hrcov with ⟨dr, hdr, hcdr⟩
        exact dominoCells_subset_blockCells (mem_of_mem_inter_right hdr) c hcdr
      rcases (mem_blockCells_iff_cellBlocks hr c).mp hrc with rfl | rfl
      · have hnot2 : ¬ blockCovers T (cellBlock2 n c) c := by
          intro hcov2
          exact cellBlock1_ne_cellBlock2 n c (huniq _ ⟨hb2, hcov2⟩).symm
        have hc2 : c ∈ blockCells (cellBlock2 n c) :=
          (mem_blockCells_iff_cellBlocks hb2 c).mpr (Or.inr rfl)
        obtain ⟨d, hd, hcd⟩ := (hrel _ hb2 c hc2).mpr hnot2
        exact ⟨d, mem_of_mem_inter_left hd, hcd⟩
      · have hnot1 : ¬ blockCovers T (cellBlock1 n c) c := by
          intro hcov1
          exact cellBlock1_ne_cellBlock2 n c (huniq _ ⟨hb1, hcov1⟩)
        have hc1' : c ∈ blockCells (cellBlock1 n c) :=
          (mem_blockCells_iff_cellBlocks hb1 c).mpr (Or.inl rfl)
        obtain ⟨d, hd, hcd⟩ := (hrel _ hb1 c hc1').mpr hnot1
        exact ⟨d, mem_of_mem_inter_left hd, hcd⟩
    · rcases cellBlocks_xor_of_rim hc1 hc0 with ⟨hb1, _⟩ | ⟨_, hb2⟩
      · have hnot1 : ¬ blockCovers T (cellBlock1 n c) c := by
          rintro ⟨d, hd, hcd⟩
          exact hc0 (hT.1 d (mem_of_mem_inter_left hd) c hcd)
        have hc1' : c ∈ blockCells (cellBlock1 n c) :=
          (mem_blockCells_iff_cellBlocks hb1 c).mpr (Or.inl rfl)
        obtain ⟨d, hd, hcd⟩ := (hrel _ hb1 c hc1').mpr hnot1
        exact ⟨d, mem_of_mem_inter_left hd, hcd⟩
      · have hnot2 : ¬ blockCovers T (cellBlock2 n c) c := by
          rintro ⟨d, hd, hcd⟩
          exact hc0 (hT.1 d (mem_of_mem_inter_left hd) c hcd)
        have hc2' : c ∈ blockCells (cellBlock2 n c) :=
          (mem_blockCells_iff_cellBlocks hb2 c).mpr (Or.inr rfl)
        obtain ⟨d, hd, hcd⟩ := (hrel _ hb2 c hc2').mpr hnot2
        exact ⟨d, mem_of_mem_inter_left hd, hcd⟩

private lemma stepTiling_isTiling_pred {n : ℕ} {T' : Finset ((ℤ × ℤ) × Bool)}
    (hT' : IsTiling (n + 1) T') (S : Finset (ℤ × ℤ)) :
    IsTiling n (stepTiling n T' S) := by
  have hrel := stepTiling_rel (n := n) hT' S
  refine ⟨?_, stepTiling_disjoint_core hT' (Or.inr rfl) S, ?_⟩
  · intro d hd c hc
    simp only [stepTiling, mem_biUnion] at hd
    rcases hd with ⟨p, hp, hdp⟩
    have hcp : c ∈ blockCells p :=
      dominoCells_subset_blockCells (stepBlock_subset_blockDom T' S p hdp) c hc
    have hc1 : c ∈ aztecCells (n + 1) := blockCells_subset_aztecCells hp c hcp
    by_contra hc0
    have hcov_step : blockCovers (stepTiling n T' S) p c := by
      unfold blockCovers; rw [restrictBlock_stepTiling T' S hp]; exact ⟨d, hdp, hc⟩
    have hnot_T' : ¬ blockCovers T' p c := (hrel p hp c hcp).mp hcov_step
    obtain ⟨r, ⟨hr, hrcov⟩, _⟩ := blockCovers_of_isTiling_unique hT' (Or.inr rfl) hc1
    have hrc : c ∈ blockCells r := by
      rcases hrcov with ⟨dr, hdr, hcdr⟩
      exact dominoCells_subset_blockCells (mem_of_mem_inter_right hdr) c hcdr
    have hp12 := (mem_blockCells_iff_cellBlocks hp c).mp hcp
    have hr12 := (mem_blockCells_iff_cellBlocks hr c).mp hrc
    have hpr : p = r := by
      rcases cellBlocks_xor_of_rim hc1 hc0 with ⟨_, h2⟩ | ⟨h1, _⟩
      · rcases hp12 with rfl | hbad
        · rcases hr12 with rfl | hbad2
          · rfl
          · exact False.elim (h2 (hbad2 ▸ hr))
        · exact False.elim (h2 (hbad ▸ hp))
      · rcases hp12 with hbad | rfl
        · exact False.elim (h1 (hbad ▸ hp))
        · rcases hr12 with hbad2 | rfl
          · exact False.elim (h1 (hbad2 ▸ hr))
          · rfl
    subst hpr
    exact hnot_T' hrcov
  · intro c hc0
    have hc1 : c ∈ aztecCells (n + 1) := aztecCells_subset_succ n hc0
    obtain ⟨hb1, hb2⟩ := cellBlocks_mem_of_aztec hc0
    obtain ⟨r, ⟨hr, hrcov⟩, huniq⟩ := blockCovers_of_isTiling_unique hT' (Or.inr rfl) hc1
    have hrc : c ∈ blockCells r := by
      rcases hrcov with ⟨dr, hdr, hcdr⟩
      exact dominoCells_subset_blockCells (mem_of_mem_inter_right hdr) c hcdr
    rcases (mem_blockCells_iff_cellBlocks hr c).mp hrc with rfl | rfl
    · have hnot2 : ¬ blockCovers T' (cellBlock2 n c) c := by
        intro hcov2
        exact cellBlock1_ne_cellBlock2 n c (huniq _ ⟨hb2, hcov2⟩).symm
      have hc2 : c ∈ blockCells (cellBlock2 n c) :=
        (mem_blockCells_iff_cellBlocks hb2 c).mpr (Or.inr rfl)
      obtain ⟨d, hd, hcd⟩ := (hrel _ hb2 c hc2).mpr hnot2
      exact ⟨d, mem_of_mem_inter_left hd, hcd⟩
    · have hnot1 : ¬ blockCovers T' (cellBlock1 n c) c := by
        intro hcov1
        exact cellBlock1_ne_cellBlock2 n c (huniq _ ⟨hb1, hcov1⟩)
      have hc1' : c ∈ blockCells (cellBlock1 n c) :=
        (mem_blockCells_iff_cellBlocks hb1 c).mpr (Or.inl rfl)
      obtain ⟨d, hd, hcd⟩ := (hrel _ hb1 c hc1').mpr hnot1
      exact ⟨d, mem_of_mem_inter_left hd, hcd⟩

private lemma eq_stepTiling_of_rel {m1 m2 n : ℕ} {T1 T2 : Finset ((ℤ × ℤ) × Bool)}
    (hT1 : IsTiling m1 T1) (hT2 : IsTiling m2 T2)
    (hm2 : m2 = n ∨ m2 = n + 1) (hrel : ShuffleRel n T1 T2) :
    ∃ S ∈ (emptyBlocks n T1).powerset, T2 = stepTiling n T1 S := by
  let S : Finset (ℤ × ℤ) := (emptyBlocks n T1).filter (fun p => restrictBlock T2 p = hPair p)
  refine ⟨S, mem_powerset.mpr (filter_subset _ _), ?_⟩
  have hpart : T2 = (blocks n).biUnion (fun p => restrictBlock T2 p) := by
    ext d
    simp only [mem_biUnion, restrictBlock, mem_inter]
    constructor
    · intro hd
      have hsub : ∀ c ∈ dominoCells d, c ∈ aztecCells (n + 1) := by
        rcases hm2 with hmn | hmn
        · subst hmn; exact fun c hc => aztecCells_subset_succ m2 (hT2.1 d hd c hc)
        · rw [← hmn]; exact hT2.1 d hd
      have hp : domBlock n d ∈ blocks n := domBlock_mem_blocks_of_aztec_succ hsub
      exact ⟨domBlock n d, hp, hd, (mem_blockDom_iff_domBlock hp d).mpr rfl⟩
    · rintro ⟨_, _, hd, _⟩
      exact hd
  rw [hpart]
  unfold stepTiling
  apply Finset.biUnion_congr rfl
  intro p hp
  rcases restrictBlock_classify hT1 p with h0 | ⟨d, hd, h1⟩ | hh | hv
  · have hfull2 : (restrictBlock T2 p).card = 2 := by
      rw [← blockCovers_all_iff_card_two hT2 p]
      intro c hc
      rw [hrel p hp c hc]
      exact (blockCovers_none_iff_empty (T := T1) p).mpr h0 c hc
    have hmemE : p ∈ emptyBlocks n T1 := mem_filter.mpr ⟨hp, h0⟩
    rcases restrictBlock_classify hT2 p with h20 | ⟨e, _, h21⟩ | h2h | h2v
    · rw [h20] at hfull2; simp at hfull2
    · rw [h21] at hfull2; simp at hfull2
    · have hpS : p ∈ S := mem_filter.mpr ⟨hmemE, h2h⟩
      simp [stepBlock, h0, hpS, fillBlock, h2h]
    · have hpS : p ∉ S := by
        intro hmem
        have := (mem_filter.mp hmem).2
        rw [h2v] at this
        exact hPair_ne_vPair p this.symm
      simp [stepBlock, h0, hpS, fillBlock, h2v]
  · have hne : restrictBlock T1 p ≠ ∅ := by rw [h1]; simp
    have hcard : (restrictBlock T1 p).card = 1 := by rw [h1]; simp
    simp only [stepBlock, hne, hcard, ↓reduceIte]
    rw [h1, image_singleton]
    have hcov2 : ∀ c ∈ blockCells p, blockCovers T2 p c ↔ c ∈ dominoCells (flipDom p d) := by
      intro c hc
      rw [hrel p hp c hc, flipDom_cells_iff hd hc]
      simp [blockCovers, h1]
    rcases restrictBlock_classify hT2 p with h20 | ⟨e, he, h21⟩ | h2h | h2v
    · exfalso
      have hc0 : ((flipDom p d).1.1, (flipDom p d).1.2) ∈ dominoCells (flipDom p d) := by
        rcases flipDom p d with ⟨⟨a, b⟩, h⟩; cases h <;> simp [dominoCells]
      have hcb := dominoCells_subset_blockCells (flipDom_mem_blockDom hd) _ hc0
      obtain ⟨e, he, _⟩ := (hcov2 _ hcb).mpr hc0
      rw [h20] at he; exact notMem_empty _ he
    · rw [h21]
      congr 1
      have hsame : dominoCells e = dominoCells (flipDom p d) := by
        ext c
        by_cases hcb : c ∈ blockCells p
        · have h := hcov2 c hcb
          simpa [blockCovers, h21] using h
        · constructor <;> intro hc
          · exact False.elim (hcb (dominoCells_subset_blockCells he c hc))
          · exact False.elim (hcb (dominoCells_subset_blockCells (flipDom_mem_blockDom hd) c hc))
      exact dominoCells_inj hsame
    · exfalso
      have hc0 : (d.1.1, d.1.2) ∈ dominoCells d := by
        rcases d with ⟨⟨a, b⟩, h⟩; cases h <;> simp [dominoCells]
      have hcb := dominoCells_subset_blockCells hd _ hc0
      have hcov : blockCovers T2 p (d.1.1, d.1.2) := by
        simpa [blockCovers, h2h, fillBlock] using fillBlock_covers p true _ hcb
      exact ((flipDom_cells_iff hd hcb).mp ((hcov2 _ hcb).mp hcov)) hc0
    · exfalso
      have hc0 : (d.1.1, d.1.2) ∈ dominoCells d := by
        rcases d with ⟨⟨a, b⟩, h⟩; cases h <;> simp [dominoCells]
      have hcb := dominoCells_subset_blockCells hd _ hc0
      have hcov : blockCovers T2 p (d.1.1, d.1.2) := by
        simpa [blockCovers, h2v, fillBlock] using fillBlock_covers p false _ hcb
      exact ((flipDom_cells_iff hd hcb).mp ((hcov2 _ hcb).mp hcov)) hc0
  · have hne : restrictBlock T1 p ≠ ∅ := by rw [hh]; simp [hPair]
    have hcard : (restrictBlock T1 p).card ≠ 1 := by rw [hh, card_hPair]; omega
    simp only [stepBlock, hne, hcard, ↓reduceIte]
    rw [← blockCovers_none_iff_empty (T := T2) p]
    intro c hc
    rw [hrel p hp c hc, not_not]
    simpa [blockCovers, hh, fillBlock] using fillBlock_covers p true c hc
  · have hne : restrictBlock T1 p ≠ ∅ := by rw [hv]; simp [vPair]
    have hcard : (restrictBlock T1 p).card ≠ 1 := by rw [hv, card_vPair]; omega
    simp only [stepBlock, hne, hcard, ↓reduceIte]
    rw [← blockCovers_none_iff_empty (T := T2) p]
    intro c hc
    rw [hrel p hp c hc, not_not]
    simpa [blockCovers, hv, fillBlock] using fillBlock_covers p false c hc

private lemma stepTiling_inj {n : ℕ} (T : Finset ((ℤ × ℤ) × Bool))
    {S1 S2 : Finset (ℤ × ℤ)}
    (h1 : S1 ∈ (emptyBlocks n T).powerset) (h2 : S2 ∈ (emptyBlocks n T).powerset)
    (heq : stepTiling n T S1 = stepTiling n T S2) : S1 = S2 := by
  rw [mem_powerset] at h1 h2
  ext p
  constructor <;> intro hp
  · have hpE : p ∈ emptyBlocks n T := h1 hp
    have hpb : p ∈ blocks n := (mem_filter.mp hpE).1
    have hp0 : restrictBlock T p = ∅ := (mem_filter.mp hpE).2
    have hstep : stepBlock T S1 p = stepBlock T S2 p := by
      rw [← restrictBlock_stepTiling T S1 hpb, ← restrictBlock_stepTiling T S2 hpb, heq]
    simp only [stepBlock, hp0, ↓reduceIte, hp, decide_true, fillBlock] at hstep
    by_contra hp2
    simp only [hp2, decide_false, Bool.false_eq_true, ↓reduceIte] at hstep
    exact hPair_ne_vPair p hstep
  · have hpE : p ∈ emptyBlocks n T := h2 hp
    have hpb : p ∈ blocks n := (mem_filter.mp hpE).1
    have hp0 : restrictBlock T p = ∅ := (mem_filter.mp hpE).2
    have hstep : stepBlock T S1 p = stepBlock T S2 p := by
      rw [← restrictBlock_stepTiling T S1 hpb, ← restrictBlock_stepTiling T S2 hpb, heq]
    simp only [stepBlock, hp0, ↓reduceIte, hp, decide_true, fillBlock] at hstep
    by_contra hp1
    simp only [hp1, decide_false, Bool.false_eq_true, ↓reduceIte] at hstep
    exact hPair_ne_vPair p hstep.symm

private lemma card_fiber_succ {n : ℕ} {T : Finset ((ℤ × ℤ) × Bool)} (hT : T ∈ tilings n) :
    ((tilings (n + 1)).filter (ShuffleRel n T)).card = 2 ^ (emptyBlocks n T).card := by
  rw [mem_tilings_iff] at hT
  rw [← Finset.card_powerset]
  symm
  apply Finset.card_bij (fun S _ => stepTiling n T S)
  · intro S _
    rw [mem_filter, mem_tilings_iff]
    exact ⟨stepTiling_isTiling_succ hT S, stepTiling_rel hT S⟩
  · intro S1 h1 S2 h2 heq
    exact stepTiling_inj T h1 h2 heq
  · intro T' hT'
    rw [mem_filter, mem_tilings_iff] at hT'
    obtain ⟨S, hS, rfl⟩ := eq_stepTiling_of_rel hT hT'.1 (Or.inr rfl) hT'.2
    exact ⟨S, hS, rfl⟩

private lemma card_fiber_pred {n : ℕ} {T' : Finset ((ℤ × ℤ) × Bool)} (hT' : T' ∈ tilings (n + 1)) :
    ((tilings n).filter (fun T => ShuffleRel n T T')).card = 2 ^ (emptyBlocks n T').card := by
  rw [mem_tilings_iff] at hT'
  rw [← Finset.card_powerset]
  symm
  apply Finset.card_bij (fun S _ => stepTiling n T' S)
  · intro S _
    rw [mem_filter, mem_tilings_iff]
    exact ⟨stepTiling_isTiling_pred hT' S, rel_symm.mpr (stepTiling_rel hT' S)⟩
  · intro S1 h1 S2 h2 heq
    exact stepTiling_inj T' h1 h2 heq
  · intro T hT
    rw [mem_filter, mem_tilings_iff] at hT
    obtain ⟨S, hS, rfl⟩ := eq_stepTiling_of_rel hT' hT.1 (Or.inl rfl) (rel_symm.mp hT.2)
    exact ⟨S, hS, rfl⟩

-- ============================================================
-- Part 6: Weighted Double Counting and Final Induction
-- ============================================================

private lemma AD_succ (n : ℕ) : AD (n + 1) = 2 ^ (n + 1) * AD n := by
  set M : ℕ := (n + 1) ^ 2
  have hF_le : ∀ T, (fullBlocks n T).card ≤ M := fun T => by
    calc (fullBlocks n T).card ≤ (blocks n).card := card_le_card (filter_subset _ _)
      _ = M := card_blocks n
  have hE_le : ∀ T', (emptyBlocks n T').card ≤ M := fun T' => by
    calc (emptyBlocks n T').card ≤ (blocks n).card := card_le_card (filter_subset _ _)
      _ = M := card_blocks n
  have hsum1 : ∑ T ∈ tilings n, ∑ _T' ∈ (tilings (n + 1)).filter (ShuffleRel n T),
      2 ^ (M - (fullBlocks n T).card) = 2 ^ M * (2 ^ (n + 1) * AD n) := by
    calc ∑ T ∈ tilings n, ∑ _T' ∈ (tilings (n + 1)).filter (ShuffleRel n T),
            2 ^ (M - (fullBlocks n T).card)
        = ∑ T ∈ tilings n, 2 ^ (emptyBlocks n T).card * 2 ^ (M - (fullBlocks n T).card) := by
            apply Finset.sum_congr rfl
            intro T hT
            rw [Finset.sum_const, smul_eq_mul, card_fiber_succ hT]
      _ = ∑ _T ∈ tilings n, 2 ^ (M + (n + 1)) := by
            apply Finset.sum_congr rfl
            intro T hT
            rw [← pow_add, card_emptyBlocks_eq ((mem_tilings_iff n T).mp hT)]
            have hle := hF_le T
            congr 1
            omega
      _ = 2 ^ M * (2 ^ (n + 1) * AD n) := by
            rw [Finset.sum_const, smul_eq_mul, pow_add]
            unfold AD
            ring
  have hsum2 : ∑ T' ∈ tilings (n + 1), ∑ _T ∈ (tilings n).filter (fun T => ShuffleRel n T T'),
      2 ^ (M - (emptyBlocks n T').card) = 2 ^ M * AD (n + 1) := by
    calc ∑ T' ∈ tilings (n + 1), ∑ _T ∈ (tilings n).filter (fun T => ShuffleRel n T T'),
            2 ^ (M - (emptyBlocks n T').card)
        = ∑ T' ∈ tilings (n + 1), 2 ^ (emptyBlocks n T').card * 2 ^ (M - (emptyBlocks n T').card) := by
            apply Finset.sum_congr rfl
            intro T' hT'
            rw [Finset.sum_const, smul_eq_mul, card_fiber_pred hT']
      _ = ∑ _T' ∈ tilings (n + 1), 2 ^ M := by
            apply Finset.sum_congr rfl
            intro T' _
            rw [← pow_add, Nat.add_sub_of_le (hE_le T')]
      _ = 2 ^ M * AD (n + 1) := by
            rw [Finset.sum_const, smul_eq_mul]
            unfold AD
            ring
  have heq : ∑ T ∈ tilings n, ∑ _T' ∈ (tilings (n + 1)).filter (ShuffleRel n T),
      2 ^ (M - (fullBlocks n T).card) =
      ∑ T' ∈ tilings (n + 1), ∑ _T ∈ (tilings n).filter (fun T => ShuffleRel n T T'),
      2 ^ (M - (emptyBlocks n T').card) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T' _
    apply Finset.sum_congr rfl
    intro T hT
    split_ifs with hrel
    · rw [rel_full_eq_empty ((mem_tilings_iff n T).mp hT) hrel]
    · rfl
  rw [hsum1, hsum2] at heq
  exact Nat.mul_left_cancel (by positivity : 0 < 2 ^ M) heq.symm

private lemma AD_zero : AD 0 = 1 := by
  have h : tilings 0 = {∅} := by
    ext T
    rw [mem_tilings_iff, mem_singleton]
    constructor
    · intro hT
      ext d
      simp only [notMem_empty, iff_false]
      intro hd
      have hc0 : (d.1.1, d.1.2) ∈ dominoCells d := by
        rcases d with ⟨⟨a, b⟩, h⟩; cases h <;> simp [dominoCells]
      have hmem := hT.1 d hd _ hc0
      rw [aztecCells_zero] at hmem
      exact notMem_empty _ hmem
    · rintro rfl
      refine ⟨fun d hd => False.elim (notMem_empty _ hd),
              fun d hd => False.elim (notMem_empty _ hd),
              fun c hc => by rw [aztecCells_zero] at hc; exact False.elim (notMem_empty _ hc)⟩
  unfold AD
  rw [h, card_singleton]

theorem solution : Audit.A4041.claim_3 := by
  intro n
  induction n with
  | zero => simpa using AD_zero
  | succ n ih =>
    rw [AD_succ, ih, ← pow_add]
    congr 1
    have hmul : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
    ring

end Sub.S6325
