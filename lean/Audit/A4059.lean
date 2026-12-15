import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4059

/-! Cells are Fin m × Fin n (row i, column j; 0-indexed, the paper uses 1-indexed [m] × [n]).
A 1-edge is a cell. A 2-edge (i,j;k,l) is an unordered pair of cells s((i,j),(k,l)). -/
/-- Classical C4-cycle formed by 1-edges: two distinct rows and two distinct columns
whose four cells are all in E₁. -/
def hasC4 {m n : ℕ} (E₁ : Finset (Fin m × Fin n)) : Prop :=
  ∃ (i₁ i₂ : Fin m) (j₁ j₂ : Fin n),
    i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
    (i₁, j₁) ∈ E₁ ∧ (i₁, j₂) ∈ E₁ ∧ (i₂, j₁) ∈ E₁ ∧ (i₂, j₂) ∈ E₁

/-- Augmented bipartite graph (Section 2): E₁ is C4-free, a 2-edge never has i = k and
j = l, and the simplicity condition (S): no 2-edge overlaps with a 1-edge or another 2-edge
on a cell. -/
def isAugGraph {m n : ℕ}
    (E₁ : Finset (Fin m × Fin n)) (E₂ : Finset (Sym2 (Fin m × Fin n))) : Prop :=
  ¬ hasC4 E₁ ∧
  (∀ e ∈ E₂, ¬ e.IsDiag) ∧
  (∀ e ∈ E₂, ∀ c ∈ e, c ∉ E₁) ∧
  (∀ e₁ ∈ E₂, ∀ e₂ ∈ E₂, e₁ ≠ e₂ → ∀ c, c ∈ e₁ → c ∉ e₂)

/-- Generalized C4-cycle (Definition 2.1). A cell is occupied if it is in E₁ or is a half
of some 2-edge in E₂. Conditions 1, 2, 3 of Definition 2.1. -/
def hasGenC4 {m n : ℕ}
    (E₁ : Finset (Fin m × Fin n)) (E₂ : Finset (Sym2 (Fin m × Fin n))) : Prop :=
  let occupied : Fin m × Fin n → Prop := fun c => c ∈ E₁ ∨ ∃ e ∈ E₂, c ∈ e
  hasC4 E₁ ∨
  (∃ (i k : Fin m) (j l : Fin n),
    i ≠ k ∧ j ≠ l ∧ s((i, j), (k, l)) ∈ E₂ ∧
    occupied (i, l) ∧ occupied (k, j)) ∨
  (∃ (i p k : Fin m) (j q l : Fin n),
    s((i, j), (p, q)) ∈ E₂ ∧
    k ≠ i ∧ k ≠ p ∧ l ≠ j ∧ l ≠ q ∧
    occupied (k, l) ∧ occupied (k, j) ∧ occupied (k, q) ∧
    occupied (i, l) ∧ occupied (p, l) ∧
    (i ≠ p ∧ j ≠ q →
      ([(k, l), (k, j), (k, q), (i, l), (p, l)] : List (Fin m × Fin n)).Nodup))

/-- A 2-edge (i,j;k,l) is nondegenerate if i ≠ k and j ≠ l (Section 2). -/
def allNondeg {m n : ℕ} (E₂ : Finset (Sym2 (Fin m × Fin n))) : Prop :=
  ∀ (i k : Fin m) (j l : Fin n), s((i, j), (k, l)) ∈ E₂ → i ≠ k ∧ j ≠ l

/-- The limited augmented Zarankiewicz number with degenerate 2-edges disallowed:
the maximum of |E₁| + |E₂| over limited augmented m × n bipartite graphs (|E₁| = z(m,n))
with only nondegenerate 2-edges and no generalized C4-cycle (z_L of Definition 2.1 restricted to
nondegenerate 2-edges). z(m,n) is Mathlib's SimpleGraph.zarankiewicz m n 2 2. -/
noncomputable def zLnd (m n : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ (E₁ : Finset (Fin m × Fin n)) (E₂ : Finset (Sym2 (Fin m × Fin n))),
    isAugGraph E₁ E₂ ∧ E₁.card = SimpleGraph.zarankiewicz m n 2 2 ∧ allNondeg E₂ ∧
    ¬ hasGenC4 E₁ E₂ ∧ E₁.card + E₂.card = k }

/-- Remark after Theorem 6.1: if we do not allow degenerate 2-edges, the maximum edge number
of a limited augmented 5 × 4 bipartite graph with no generalized C4-cycle only can reach 11. -/
def claim_8 : Prop := zLnd 5 4 = 11

open Finset

lemma thm3_1_aux1 {m n : ℕ} (x : ℕ) :
    SimpleGraph.zarankiewicz m n 2 2 ≤ x ↔
      ∀ E₁ : Finset (Fin m × Fin n), ¬ hasC4 E₁ → E₁.card ≤ x := by
  classical
  rw [SimpleGraph.zarankiewicz_le_iff (Fintype.card_fin m) (Fintype.card_fin n)
    (Fintype.card_fin 2) (Fintype.card_fin 2) x]
  constructor
  · intro h E₁ hnotC4
    let G : SimpleGraph (Fin m ⊕ Fin n) :=
      { Adj := fun u v => match u, v with
          | Sum.inl i, Sum.inr j => (i, j) ∈ E₁
          | Sum.inr j, Sum.inl i => (i, j) ∈ E₁
          | _, _ => False
        symm := ⟨fun u v huv => by
          cases u <;> cases v <;> exact huv⟩
        loopless := ⟨fun u hu => by
          cases u <;> exact hu⟩ }
    have hle : G ≤ completeBipartiteGraph (Fin m) (Fin n) := by
      intro u v huv
      cases u <;> cases v
      · exact False.elim huv
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact False.elim huv
    have hfree : (completeBipartiteGraph (Fin 2) (Fin 2)).Free G := by
      rintro ⟨f⟩
      have h00 : G.Adj (f (Sum.inl 0)) (f (Sum.inr 0)) := f.toHom.map_rel (Or.inl ⟨rfl, rfl⟩)
      have h01 : G.Adj (f (Sum.inl 0)) (f (Sum.inr 1)) := f.toHom.map_rel (Or.inl ⟨rfl, rfl⟩)
      have h10 : G.Adj (f (Sum.inl 1)) (f (Sum.inr 0)) := f.toHom.map_rel (Or.inl ⟨rfl, rfl⟩)
      have h11 : G.Adj (f (Sum.inl 1)) (f (Sum.inr 1)) := f.toHom.map_rel (Or.inl ⟨rfl, rfl⟩)
      cases hf00 : f (Sum.inl 0) with
      | inl i₁ =>
        cases hfr0 : f (Sum.inr 0) with
        | inl _ => rw [hf00, hfr0] at h00; exact False.elim h00
        | inr j₁ =>
          cases hfr1 : f (Sum.inr 1) with
          | inl _ => rw [hf00, hfr1] at h01; exact False.elim h01
          | inr j₂ =>
            cases hfl1 : f (Sum.inl 1) with
            | inr _ => rw [hfl1, hfr0] at h10; exact False.elim h10
            | inl i₂ =>
              rw [hf00, hfr0] at h00
              rw [hf00, hfr1] at h01
              rw [hfl1, hfr0] at h10
              rw [hfl1, hfr1] at h11
              have hi : i₁ ≠ i₂ := by
                intro heq
                have := f.injective' (hf00.trans ((congrArg Sum.inl heq).trans hfl1.symm))
                exact absurd this (by decide)
              have hj : j₁ ≠ j₂ := by
                intro heq
                have := f.injective' (hfr0.trans ((congrArg Sum.inr heq).trans hfr1.symm))
                exact absurd this (by decide)
              exact hnotC4 ⟨i₁, i₂, j₁, j₂, hi, hj, h00, h01, h10, h11⟩
      | inr j₁ =>
        cases hfr0 : f (Sum.inr 0) with
        | inr _ => rw [hf00, hfr0] at h00; exact False.elim h00
        | inl i₁ =>
          cases hfr1 : f (Sum.inr 1) with
          | inr _ => rw [hf00, hfr1] at h01; exact False.elim h01
          | inl i₂ =>
            cases hfl1 : f (Sum.inl 1) with
            | inl _ => rw [hfl1, hfr0] at h10; exact False.elim h10
            | inr j₂ =>
              rw [hf00, hfr0] at h00
              rw [hf00, hfr1] at h01
              rw [hfl1, hfr0] at h10
              rw [hfl1, hfr1] at h11
              have hi : i₁ ≠ i₂ := by
                intro heq
                have := f.injective' (hfr0.trans ((congrArg Sum.inl heq).trans hfr1.symm))
                exact absurd this (by decide)
              have hj : j₁ ≠ j₂ := by
                intro heq
                have := f.injective' (hf00.trans ((congrArg Sum.inr heq).trans hfl1.symm))
                exact absurd this (by decide)
              exact hnotC4 ⟨i₁, i₂, j₁, j₂, hi, hj, h00, h10, h01, h11⟩
    have hcard : E₁.card = G.edgeFinset.card := by
      refine Finset.card_bij (fun p _ => s(Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_
      · intro p hp
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact hp
      · intro p₁ _ p₂ _ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
        · exact absurd h1 (by simp)
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          cases u with
          | inl i =>
            cases v with
            | inl _ => exact False.elim he
            | inr j => exact ⟨(i, j), he, rfl⟩
          | inr j =>
            cases v with
            | inl i => exact ⟨(i, j), he, Sym2.eq_swap⟩
            | inr _ => exact False.elim he
    rw [hcard]
    exact h hle hfree
  · intro h G _ hle hfree
    let E₁ : Finset (Fin m × Fin n) :=
      Finset.univ.filter (fun p => G.Adj (Sum.inl p.1) (Sum.inr p.2))
    have hnotC4 : ¬ hasC4 E₁ := by
      rintro ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22⟩
      simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and] at h11 h12 h21 h22
      let ffun : Fin 2 ⊕ Fin 2 → Fin m ⊕ Fin n :=
        Sum.map (fun a : Fin 2 => if a = 0 then i₁ else i₂)
                (fun b : Fin 2 => if b = 0 then j₁ else j₂)
      have hinj : Function.Injective ffun := by
        intro u v huv
        cases u with
        | inl a =>
          cases v with
          | inl b =>
            simp only [ffun, Sum.map_inl, Sum.inl.injEq] at huv
            fin_cases a <;> fin_cases b <;> simp_all
          | inr b => simp [ffun] at huv
        | inr a =>
          cases v with
          | inl b => simp [ffun] at huv
          | inr b =>
            simp only [ffun, Sum.map_inr, Sum.inr.injEq] at huv
            fin_cases a <;> fin_cases b <;> simp_all
      have hrel : ∀ {u v}, (completeBipartiteGraph (Fin 2) (Fin 2)).Adj u v →
          G.Adj (ffun u) (ffun v) := by
        intro u v huv
        cases u with
        | inl a =>
          cases v with
          | inl b => simp [completeBipartiteGraph] at huv
          | inr b =>
            simp only [ffun, Sum.map_inl, Sum.map_inr]
            fin_cases a <;> fin_cases b <;> simp_all
        | inr a =>
          cases v with
          | inl b =>
            simp only [ffun, Sum.map_inl, Sum.map_inr]
            fin_cases a <;> fin_cases b <;> exact G.symm.symm _ _ (by simp_all)
          | inr b => simp [completeBipartiteGraph] at huv
      exact hfree ⟨⟨⟨ffun, hrel⟩, hinj⟩⟩
    have hcard : G.edgeFinset.card = E₁.card := by
      symm
      refine Finset.card_bij (fun p _ => s(Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_
      · intro p hp
        simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact hp
      · intro p₁ _ p₂ _ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
        · exact absurd h1 (by simp)
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          have hbip := hle he
          cases u with
          | inl i =>
            cases v with
            | inl _ => simp [completeBipartiteGraph] at hbip
            | inr j =>
              refine ⟨(i, j), ?_, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
          | inr j =>
            cases v with
            | inl i =>
              refine ⟨(i, j), ?_, Sym2.eq_swap⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.symm.symm _ _ he⟩
            | inr _ => simp [completeBipartiteGraph] at hbip
    rw [hcard]
    exact h E₁ hnotC4

lemma thm3_1_aux2 {m n : ℕ} (E₁ : Finset (Fin m × Fin n))
    (h : ¬ hasC4 E₁) :
    ∑ i : Fin m, (Finset.univ.filter fun j : Fin n => (i, j) ∈ E₁).card.choose 2 ≤ n.choose 2 := by
  let row : Fin m → Finset (Fin n) := fun i => Finset.univ.filter (fun j : Fin n => (i, j) ∈ E₁)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)))
      (fun i => (row i).powersetCard 2) := by
    intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    rw [Finset.mem_powersetCard] at hs₁ hs₂
    rcases Finset.card_eq_two.mp hs₁.2 with ⟨j₁, j₂, hjne, rfl⟩
    have h11 : (i₁, j₁) ∈ E₁ := (Finset.mem_filter.mp (hs₁.1 (by simp))).2
    have h12 : (i₁, j₂) ∈ E₁ := (Finset.mem_filter.mp (hs₁.1 (by simp))).2
    have h21 : (i₂, j₁) ∈ E₁ := (Finset.mem_filter.mp (hs₂.1 (by simp))).2
    have h22 : (i₂, j₂) ∈ E₁ := (Finset.mem_filter.mp (hs₂.1 (by simp))).2
    exact h ⟨i₁, i₂, j₁, j₂, hne, hjne, h11, h12, h21, h22⟩
  calc ∑ i : Fin m, (row i).card.choose 2
      = ∑ i : Fin m, ((row i).powersetCard 2).card := by
          simp_rw [Finset.card_powersetCard]
    _ = (Finset.univ.biUnion (fun i : Fin m => (row i).powersetCard 2)).card :=
          (Finset.card_biUnion hdisj).symm
    _ ≤ ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
          apply Finset.card_le_card
          intro s hs
          rw [Finset.mem_biUnion] at hs
          rcases hs with ⟨i, _, hi⟩
          rw [Finset.mem_powersetCard] at hi ⊢
          exact ⟨Finset.subset_univ _, hi.2⟩
    _ = n.choose 2 := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma thm3_1_aux3 {m n : ℕ} (E₁ : Finset (Fin m × Fin n))
    (h : ¬ hasC4 E₁) :
    E₁.card = ∑ i : Fin m, (Finset.univ.filter fun j : Fin n => (i, j) ∈ E₁).card ∧
    E₁.card ≤ n.choose 2 + m ∧
    (E₁.card = n.choose 2 + m →
      ∀ i : Fin m,
        (Finset.univ.filter fun j : Fin n => (i, j) ∈ E₁).card = 1 ∨
        (Finset.univ.filter fun j : Fin n => (i, j) ∈ E₁).card = 2) := by
  let row : Fin m → Finset (Fin n) := fun i => Finset.univ.filter (fun j : Fin n => (i, j) ∈ E₁)
  have hcard : E₁.card = ∑ i : Fin m, (row i).card := by
    have h1 : E₁ = Finset.univ.biUnion (fun i : Fin m => (row i).image (fun j => (i, j))) := by
      ext ⟨i, j⟩
      simp [row]
    rw [h1, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ =>
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_image] at hp₁ hp₂
      rcases hp₁ with ⟨j₁, _, rfl⟩
      rcases hp₂ with ⟨j₂, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  have hterm : ∀ d : ℕ, d ≤ d.choose 2 + 1 := by
    intro d
    rcases d with _ | _ | _ | k
    · decide
    · decide
    · decide
    · have hch : (k + 3).choose 2 = (k + 3) * (k + 2) / 2 := by
        rw [Nat.choose_two_right]
        rfl
      have hmul : 2 * (k + 3) ≤ (k + 3) * (k + 2) := by nlinarith
      change k + 3 ≤ (k + 3).choose 2 + 1
      omega
  have hterm_eq : ∀ d : ℕ, d = d.choose 2 + 1 → d = 1 ∨ d = 2 := by
    intro d hd
    rcases d with _ | _ | _ | k
    · simp at hd
    · left; rfl
    · right; rfl
    · have hch : (k + 3).choose 2 = (k + 3) * (k + 2) / 2 := by
        rw [Nat.choose_two_right]
        rfl
      have hmul : 2 * (k + 3) ≤ (k + 3) * (k + 2) := by nlinarith
      change k + 3 = (k + 3).choose 2 + 1 at hd
      omega
  have hchoose : ∑ i : Fin m, (row i).card.choose 2 ≤ n.choose 2 :=
    thm3_1_aux2 E₁ h
  have hsum_le : ∑ i : Fin m, (row i).card ≤ ∑ i : Fin m, ((row i).card.choose 2 + 1) :=
    Finset.sum_le_sum (fun i _ => hterm (row i).card)
  have hsum_rhs : ∑ i : Fin m, ((row i).card.choose 2 + 1) =
      (∑ i : Fin m, (row i).card.choose 2) + m := by
    rw [Finset.sum_add_distrib]
    simp
  refine ⟨hcard, by omega, ?_⟩
  intro heq i
  have hsum_eq : ∑ j : Fin m, (row j).card = ∑ j : Fin m, ((row j).card.choose 2 + 1) := by omega
  have hall := (Finset.sum_eq_sum_iff_of_le (fun j _ => hterm (row j).card)).mp hsum_eq
  exact hterm_eq (row i).card (hall i (Finset.mem_univ i))


lemma zar_two_mul_le {m n : ℕ} (E₁ : Finset (Fin m × Fin n)) (h : ¬ hasC4 E₁) :
    2 * E₁.card ≤ n.choose 2 + 3 * m := by
  have hsum_ch := thm3_1_aux2 E₁ h
  have hcard_eq := (thm3_1_aux3 E₁ h).1
  have hterm : ∀ d : ℕ, 2 * d ≤ d.choose 2 + 3 := by
    intro d
    rcases d with _ | _ | _ | _ | k
    · decide
    · decide
    · decide
    · decide
    · change 2 * (k + 4) ≤ (k + 4).choose 2 + 3
      rw [Nat.choose_two_right]
      have hmul : 2 * (2 * k + 5) ≤ (k + 4) * (k + 3) := by nlinarith
      have hsub : k + 4 - 1 = k + 3 := by omega
      rw [hsub]
      omega
  have hle : ∑ i : Fin m, 2 * (Finset.univ.filter fun j : Fin n => (i, j) ∈ E₁).card ≤
      ∑ i : Fin m, ((Finset.univ.filter fun j : Fin n => (i, j) ∈ E₁).card.choose 2 + 3) :=
    Finset.sum_le_sum (fun i _ => hterm _)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hle
  omega

lemma zar_ge {m n : ℕ} (E₁ : Finset (Fin m × Fin n)) (h : ¬ hasC4 E₁) :
    E₁.card ≤ SimpleGraph.zarankiewicz m n 2 2 :=
  (thm3_1_aux1 _).mp le_rfl E₁ h

/-- The 5 × 4 graph without degenerate 2-edges with |E₁| = 10, |E₂| = 2. -/
lemma ex54 : ∃ (E₁ : Finset (Fin 5 × Fin 4)) (E₂ : Finset (Sym2 (Fin 5 × Fin 4))),
      isAugGraph E₁ E₂ ∧ E₁.card = SimpleGraph.zarankiewicz 5 4 2 2 ∧
      (∀ (i p : Fin 5) (j q : Fin 4), s((i, j), (p, q)) ∈ E₂ → i ≠ p ∧ j ≠ q) ∧
      ¬ hasGenC4 E₁ E₂ ∧ E₁.card + E₂.card = 12 := by
  let E₁ : Finset (Fin 5 × Fin 4) :=
    {(0, 1), (0, 3), (1, 0), (1, 3), (2, 1), (2, 2), (3, 0), (3, 2), (4, 0), (4, 1)}
  let E₂ : Finset (Sym2 (Fin 5 × Fin 4)) :=
    {s((0, 0), (1, 2)), s((2, 3), (3, 1))}
  have hcard₁ : E₁.card = 10 := by dsimp only [E₁]; decide
  have hcard₂ : E₂.card = 2 := by dsimp only [E₂]; decide
  have hnotC4 : ¬ hasC4 E₁ := by
    dsimp only [E₁, hasC4]
    decide
  have hzar : SimpleGraph.zarankiewicz 5 4 2 2 = 10 := by
    apply le_antisymm
    · rw [thm3_1_aux1]
      intro F hF
      have := zar_two_mul_le F hF
      rw [show (4 : ℕ).choose 2 = 6 by decide] at this
      omega
    · rw [← hcard₁]
      exact zar_ge E₁ hnotC4
  have haug : isAugGraph E₁ E₂ := by
    refine ⟨hnotC4, ?_, ?_, ?_⟩
    · intro e he
      dsimp only [E₂] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> decide
    · intro e he c hc
      dsimp only [E₂] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;>
      · simp only [Sym2.mem_iff] at hc
        rcases hc with rfl | rfl <;> (dsimp only [E₁]; decide)
    · intro e₁ he₁ e₂ he₂ hne c hc₁ hc₂
      dsimp only [E₂] at he₁ he₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
      · exact hne rfl
      · simp only [Sym2.mem_iff] at hc₁ hc₂
        rcases hc₁ with rfl | rfl <;> rcases hc₂ with h | h <;> exact absurd h (by decide)
      · simp only [Sym2.mem_iff] at hc₁ hc₂
        rcases hc₁ with rfl | rfl <;> rcases hc₂ with h | h <;> exact absurd h (by decide)
      · exact hne rfl
  have hnondeg : ∀ (i p : Fin 5) (j q : Fin 4), s((i, j), (p, q)) ∈ E₂ → i ≠ p ∧ j ≠ q := by
    intro i p j q h
    dsimp only [E₂] at h
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq] at h
    rcases h with (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) |
      (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) <;> decide
  have hnoGenC4 : ¬ hasGenC4 E₁ E₂ := by
    rintro (h1 | ⟨i, k, j, l, _, _, he, hil, hkj⟩ |
      ⟨i, p, k, j, q, l, he, hki, hkp, hlj, hlq, hkl, hkj, hkq, hil, hpl, _⟩)
    · exact hnotC4 h1
    · dsimp only [E₂] at he
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq] at he
      rcases he with (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) |
        (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)
      · exact absurd hil (by dsimp only [E₁, E₂]; decide)
      · exact absurd hkj (by dsimp only [E₁, E₂]; decide)
      · exact absurd hkj (by dsimp only [E₁, E₂]; decide)
      · exact absurd hil (by dsimp only [E₁, E₂]; decide)
    · dsimp only [E₂] at he
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq] at he
      rcases he with (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) |
        (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) <;>
      · fin_cases l <;> fin_cases k <;>
        · first
          | exact hki rfl
          | exact hkp rfl
          | exact hlj rfl
          | exact hlq rfl
          | exact absurd hil (by dsimp only [E₁, E₂]; decide)
          | exact absurd hpl (by dsimp only [E₁, E₂]; decide)
          | exact absurd hkl (by dsimp only [E₁, E₂]; decide)
          | exact absurd hkj (by dsimp only [E₁, E₂]; decide)
          | exact absurd hkq (by dsimp only [E₁, E₂]; decide)
  exact ⟨E₁, E₂, haug, hcard₁.trans hzar.symm, hnondeg, hnoGenC4, by omega⟩


lemma zLnd_bdd (m n : ℕ) :
    BddAbove { k : ℕ | ∃ (E₁ : Finset (Fin m × Fin n)) (E₂ : Finset (Sym2 (Fin m × Fin n))),
      isAugGraph E₁ E₂ ∧ E₁.card = SimpleGraph.zarankiewicz m n 2 2 ∧ allNondeg E₂ ∧
      ¬ hasGenC4 E₁ E₂ ∧ E₁.card + E₂.card = k } := by
  refine ⟨Fintype.card (Fin m × Fin n) + Fintype.card (Sym2 (Fin m × Fin n)), ?_⟩
  rintro k ⟨E₁, E₂, _, _, _, _, rfl⟩
  exact Nat.add_le_add (Finset.card_le_univ E₁) (Finset.card_le_univ E₂)

theorem refute_claim_8 : ¬ claim_8 := by
  intro h
  obtain ⟨E₁, E₂, haug, hc, hnd, hg, hk⟩ := ex54
  have : 12 ≤ zLnd 5 4 := le_csSup (zLnd_bdd 5 4) ⟨E₁, E₂, haug, hc, hnd, hg, hk⟩
  unfold claim_8 at h
  omega

end Audit.A4059
