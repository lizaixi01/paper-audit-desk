import Mathlib
import Audit.A8661

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9310

open Audit.A8661

noncomputable def w63_pairFinset {V : Type} [Fintype V]
    (G : SimpleGraph V) : Finset (V × V) :=
  @Finset.filter (V × V) (fun p => G.Adj p.1 p.2) (Classical.decPred _)
    Finset.univ
lemma w63_mem_pairFinset {V : Type} [Fintype V] (G : SimpleGraph V)
    (p : V × V) : p ∈ w63_pairFinset G ↔ G.Adj p.1 p.2 := by
  simp [w63_pairFinset]
noncomputable def w63_term (a b : ℕ) : ℝ :=
  Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)
lemma w63_sombor_eq {V : Type} [Fintype V] (G : SimpleGraph V) :
    somborIndex G = (1 / 2) * ∑ p ∈ w63_pairFinset G,
      w63_term (graphDegree G p.1) (graphDegree G p.2) := rfl
lemma w63_term_nonneg (a b : ℕ) : 0 ≤ w63_term a b :=
  Real.sqrt_nonneg _
lemma w63_term_mono {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    w63_term a b ≤ w63_term a' b' := by
  unfold w63_term
  apply Real.sqrt_le_sqrt
  have ha' : (a : ℝ) ≤ a' := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ b' := by exact_mod_cast hb
  have h1 : (a : ℝ) ^ 2 ≤ (a' : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) ha' 2
  have h2 : (b : ℝ) ^ 2 ≤ (b' : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hb' 2
  linarith
lemma w63_abs_div_le_term (a b : ℕ) :
    |(a : ℝ) - (b : ℝ)| / Real.sqrt 2 ≤ w63_term a b := by
  unfold w63_term
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
  have h : |(a : ℝ) - (b : ℝ)| ≤
      Real.sqrt (2 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)) := by
    rw [Real.le_sqrt (abs_nonneg _) (by positivity)]
    rw [sq_abs]
    nlinarith [sq_nonneg ((a : ℝ) + (b : ℝ))]
  calc |(a : ℝ) - (b : ℝ)|
      ≤ Real.sqrt (2 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)) := h
    _ = Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * Real.sqrt 2 := by
        rw [Real.sqrt_mul (by norm_num)]
        ring
lemma w63_abs_div_lt_term_succ (a b : ℕ) :
    |(a : ℝ) - (b : ℝ)| / Real.sqrt 2 < w63_term (a + 1) (b + 1) := by
  have h1 : |(a : ℝ) - (b : ℝ)| / Real.sqrt 2 ≤ w63_term a b :=
    w63_abs_div_le_term a b
  have h2 : w63_term a b < w63_term (a + 1) (b + 1) := by
    unfold w63_term
    apply Real.sqrt_lt_sqrt (by positivity)
    push_cast
    nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ)),
      show (0 : ℝ) ≤ (a : ℝ) by positivity,
      show (0 : ℝ) ≤ (b : ℝ) by positivity]
  linarith
lemma w63_abs_div_lt_term {a b : ℕ} (h : 0 < a + b) :
    |(a : ℝ) - (b : ℝ)| / Real.sqrt 2 < w63_term a b := by
  unfold w63_term
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
  have hab : (0 : ℝ) < (a : ℝ) + (b : ℝ) := by
    have : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    linarith
  have hlt : |(a : ℝ) - (b : ℝ)| <
      Real.sqrt (2 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)) := by
    rw [Real.lt_sqrt (abs_nonneg _)]
    rw [sq_abs]
    nlinarith [sq_pos_of_pos hab]
  calc |(a : ℝ) - (b : ℝ)|
      < Real.sqrt (2 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)) := hlt
    _ = Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * Real.sqrt 2 := by
        rw [Real.sqrt_mul (by norm_num)]
        ring
lemma w63_degree_eq_card_filter {V : Type} [Fintype V]
    (G : SimpleGraph V) (a : V) :
    graphDegree G a =
      (@Finset.filter V (G.Adj a) (Classical.decPred _) Finset.univ).card :=
  rfl
lemma w63_degree_pos_of_adj {V : Type} [Fintype V] (G : SimpleGraph V)
    {a b : V} (h : G.Adj a b) : 0 < graphDegree G a := by
  rw [w63_degree_eq_card_filter, Finset.card_pos]
  exact ⟨b, by simp [h]⟩
lemma w63_term_comm (a b : ℕ) : w63_term a b = w63_term b a := by
  unfold w63_term
  rw [add_comm]
lemma w63_degree_mono_adj {V : Type} [Fintype V] {G H : SimpleGraph V}
    (h : ∀ a b, G.Adj a b → H.Adj a b) (a : V) :
    graphDegree G a ≤ graphDegree H a := by
  rw [w63_degree_eq_card_filter, w63_degree_eq_card_filter]
  apply Finset.card_le_card
  intro b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  exact h a b hb
lemma w63_disjoint_pair_sum {k : ℕ} {V : ℕ → Type}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i))
    (F : (Sigma fun i : Fin k => V i.val) →
      (Sigma fun i : Fin k => V i.val) → ℝ) :
    ∑ p ∈ w63_pairFinset (disjointUnionGraph k V G), F p.1 p.2 =
      ∑ i : Fin k, ∑ p ∈ w63_pairFinset (G i.val),
        F ⟨i, p.1⟩ ⟨i, p.2⟩ := by
  classical
  have hpairs : w63_pairFinset (disjointUnionGraph k V G) =
      Finset.univ.biUnion (fun i : Fin k =>
        (w63_pairFinset (G i.val)).image
          (fun p => ((⟨i, p.1⟩ : Sigma fun i : Fin k => V i.val),
            (⟨i, p.2⟩ : Sigma fun i : Fin k => V i.val)))) := by
    ext p
    obtain ⟨a, b⟩ := p
    simp only [w63_mem_pairFinset, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro h
      obtain ⟨i, u, v, ha, hb, huv⟩ := h
      exact ⟨i, (u, v), huv, ha.symm, hb.symm⟩
    · intro h
      obtain ⟨i, p, hp, ha, hb⟩ := h
      exact ⟨i, p.1, p.2, ha.symm, hb.symm, hp⟩
  rw [hpairs, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_image (by
      intro p hp p' hp' hh
      have h1 : (⟨i, p.1⟩ : Sigma fun i : Fin k => V i.val) = ⟨i, p'.1⟩ :=
        (Prod.ext_iff.mp hh).1
      have h2 : (⟨i, p.2⟩ : Sigma fun i : Fin k => V i.val) = ⟨i, p'.2⟩ :=
        (Prod.ext_iff.mp hh).2
      have e1 : p.1 = p'.1 := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
      have e2 : p.2 = p'.2 := eq_of_heq (Sigma.mk.inj_iff.mp h2).2
      exact Prod.ext e1 e2)]
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr ?_
    intro p hp hp'
    simp only [Finset.mem_image, w63_mem_pairFinset, Prod.mk.injEq] at hp hp'
    have hi1 : p.1.1 = i := by
      obtain ⟨p₁, -, ha, -⟩ := hp
      rfl
    have hj1 : p.1.1 = j := by
      obtain ⟨p₂, -, ha', -⟩ := hp'
      rfl
    exact hij (hi1.symm.trans hj1)
lemma w63_contact_eq {k : ℕ} {V : ℕ → Type} (x : ∀ i, V i)
    {i j : ℕ} (h : i = j) (hi : i < k) (hj : j < k) :
    (⟨⟨i, hi⟩, x i⟩ : Sigma fun t : Fin k => V t.val) =
      ⟨⟨j, hj⟩, x j⟩ := by
  subst h
  rfl
lemma w63_eq_contact_of_heq {V : ℕ → Type} (x : ∀ i, V i)
    {i j : ℕ} (h : i = j) {v : V i} (hh : HEq v (x j)) : v = x i := by
  subst h
  exact eq_of_heq hh
lemma w63_link_adj_iff {k : ℕ} {V : ℕ → Type}
    (G : ∀ i, SimpleGraph (V i)) (x y : ∀ i, V i)
    (i : Fin k) (v : V i.val)
    (w : Sigma fun i : Fin k => V i.val) :
    (linkGraph k V G x y).Adj ⟨i, v⟩ w ↔
      (∃ u, (G i.val).Adj v u ∧ w = ⟨i, u⟩) ∨
      (∃ h : i.val + 1 < k, v = y i.val ∧
        w = ⟨⟨i.val + 1, h⟩, x (i.val + 1)⟩) ∨
      (∃ h : 0 < i.val, v = x i.val ∧
        w = ⟨⟨i.val - 1, by have := i.isLt; omega⟩, y (i.val - 1)⟩) := by
  constructor
  · intro h
    rcases h with h | ⟨hne, j, hj, hcase⟩
    · obtain ⟨i', u, v', ha, hb, huv⟩ := h
      have hi : i' = i := congrArg Sigma.fst ha.symm
      subst hi
      have hu : u = v :=
        (eq_of_heq (Sigma.mk.inj_iff.mp ha).2).symm
      subst hu
      exact Or.inl ⟨v', huv, hb⟩
    · rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hji : j = i.val := by
          have := congrArg (fun a : Sigma fun i : Fin k => V i.val => a.1.val) ha
          simpa using this.symm
        subst hji
        have hv : v = y i.val :=
          eq_of_heq (Sigma.mk.inj_iff.mp ha).2
        exact Or.inr (Or.inl ⟨hj, hv, hb⟩)
      · have hji : j + 1 = i.val := by
          have := congrArg (fun a : Sigma fun i : Fin k => V i.val => a.1.val) ha
          simpa using this.symm
        have hv : v = x i.val :=
          w63_eq_contact_of_heq x hji.symm (Sigma.mk.inj_iff.mp ha).2
        refine Or.inr (Or.inr ⟨by omega, hv, ?_⟩)
        rw [hb]
        have hjj : i.val - 1 = j := by omega
        subst hjj
        rfl
  · intro h
    rcases h with ⟨u, huv, rfl⟩ | ⟨h, hv, rfl⟩ | ⟨h, hv, rfl⟩
    · exact Or.inl ⟨i, v, u, rfl, rfl, huv⟩
    · refine Or.inr ⟨?_, i.val, h, Or.inl ⟨?_, rfl⟩⟩
      · intro hh
        have := congrArg (fun a : Sigma fun i : Fin k => V i.val => a.1.val) hh
        simp at this
      · rw [hv]
    · refine Or.inr ⟨?_, i.val - 1, by have := i.isLt; omega, Or.inr ⟨?_, rfl⟩⟩
      · intro hh
        have := congrArg (fun a : Sigma fun i : Fin k => V i.val => a.1.val) hh
        simp at this
        omega
      · have e : i.val - 1 + 1 = i.val := by omega
        rw [hv]
        exact w63_contact_eq x e.symm i.isLt _
lemma w63_link_degree {k : ℕ} {V : ℕ → Type}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)) (x y : ∀ i, V i)
    (i : Fin k) (v : V i.val) :
    graphDegree (linkGraph k V G x y) ⟨i, v⟩ =
      graphDegree (G i.val) v +
        (if v = y i.val ∧ i.val + 1 < k then 1 else 0) +
        (if v = x i.val ∧ 0 < i.val then 1 else 0) := by
  classical
  have hneigh :
      @Finset.filter (Sigma fun i : Fin k => V i.val)
          ((linkGraph k V G x y).Adj ⟨i, v⟩) (Classical.decPred _)
          Finset.univ =
        ((@Finset.filter (V i.val) ((G i.val).Adj v) (Classical.decPred _)
            Finset.univ).image (fun u => (⟨i, u⟩ :
              Sigma fun i : Fin k => V i.val)) ∪
          (if h : v = y i.val ∧ i.val + 1 < k then
            {⟨⟨i.val + 1, h.2⟩, x (i.val + 1)⟩} else ∅)) ∪
        (if h : v = x i.val ∧ 0 < i.val then
          {⟨⟨i.val - 1, by have := i.isLt; omega⟩, y (i.val - 1)⟩}
          else ∅) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
      Finset.notMem_empty, or_false]
    rw [w63_link_adj_iff]
    constructor
    · intro h
      rcases h with ⟨u, huv, rfl⟩ | ⟨h, hv, rfl⟩ | ⟨h, hv, rfl⟩
      · exact Or.inl (Or.inl ⟨u, huv, rfl⟩)
      · refine Or.inl (Or.inr ?_)
        rw [dif_pos ⟨hv, h⟩]
        exact Finset.mem_singleton_self _
      · refine Or.inr ?_
        rw [dif_pos ⟨hv, h⟩]
        exact Finset.mem_singleton_self _
    · intro h
      rcases h with (h | h) | h
      · obtain ⟨u, huv, rfl⟩ := h
        exact Or.inl ⟨u, huv, rfl⟩
      · by_cases hc : v = y i.val ∧ i.val + 1 < k
        · rw [dif_pos hc] at h
          have h' : w = ⟨⟨i.val + 1, hc.2⟩, x (i.val + 1)⟩ := by
            simpa using h
          exact Or.inr (Or.inl ⟨hc.2, hc.1, h'⟩)
        · rw [dif_neg hc] at h
          exact absurd h (Finset.notMem_empty _)
      · by_cases hc : v = x i.val ∧ 0 < i.val
        · rw [dif_pos hc] at h
          have h' : w = ⟨⟨i.val - 1, by have := i.isLt; omega⟩,
              y (i.val - 1)⟩ := by
            simpa using h
          exact Or.inr (Or.inr ⟨hc.2, hc.1, h'⟩)
        · rw [dif_neg hc] at h
          exact absurd h (Finset.notMem_empty _)
  rw [w63_degree_eq_card_filter, hneigh]
  have hdisj1 : Disjoint
      ((@Finset.filter (V i.val) ((G i.val).Adj v) (Classical.decPred _)
          Finset.univ).image (fun u => (⟨i, u⟩ :
            Sigma fun i : Fin k => V i.val)))
      (if h : v = y i.val ∧ i.val + 1 < k then
        {⟨⟨i.val + 1, h.2⟩, x (i.val + 1)⟩} else ∅) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hw
    obtain ⟨u, -, rfl⟩ := hw
    by_cases hc : v = y i.val ∧ i.val + 1 < k
    · rw [dif_pos hc] at hw'
      simp only [Finset.mem_singleton] at hw'
      have := congrArg (fun a : Sigma fun i : Fin k => V i.val => a.1.val) hw'
      simp at this
    · rw [dif_neg hc] at hw'
      exact Finset.notMem_empty _ hw'
  have hdisj2 : Disjoint
      (((@Finset.filter (V i.val) ((G i.val).Adj v) (Classical.decPred _)
            Finset.univ).image (fun u => (⟨i, u⟩ :
              Sigma fun i : Fin k => V i.val)) ∪
          (if h : v = y i.val ∧ i.val + 1 < k then
            {⟨⟨i.val + 1, h.2⟩, x (i.val + 1)⟩} else ∅)))
      (if h : v = x i.val ∧ 0 < i.val then
        {⟨⟨i.val - 1, by have := i.isLt; omega⟩, y (i.val - 1)⟩}
        else ∅) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    by_cases hc : v = x i.val ∧ 0 < i.val
    · rw [dif_pos hc] at hw'
      simp only [Finset.mem_singleton] at hw'
      subst hw'
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hw
      rcases hw with ⟨u, -, hu⟩ | hw
      · have := congrArg (fun a : Sigma fun i : Fin k => V i.val => a.1.val) hu
        simp at this
        omega
      · by_cases hc2 : v = y i.val ∧ i.val + 1 < k
        · rw [dif_pos hc2] at hw
          simp only [Finset.mem_singleton] at hw
          have := congrArg (fun a : Sigma fun i : Fin k => V i.val => a.1.val) hw
          simp at this
        · rw [dif_neg hc2] at hw
          exact Finset.notMem_empty _ hw
    · rw [dif_neg hc] at hw'
      exact Finset.notMem_empty _ hw'
  rw [Finset.card_union_of_disjoint hdisj2,
    Finset.card_union_of_disjoint hdisj1]
  have hcard_image :
      ((@Finset.filter (V i.val) ((G i.val).Adj v) (Classical.decPred _)
          Finset.univ).image (fun u => (⟨i, u⟩ :
            Sigma fun i : Fin k => V i.val))).card =
        graphDegree (G i.val) v := by
    rw [w63_degree_eq_card_filter, Finset.card_image_of_injOn]
    intro u _ u' _ hh
    exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  rw [hcard_image]
  split_ifs <;> simp_all
noncomputable def w63_linkPairs (k : ℕ) (V : ℕ → Type)
    [∀ i, DecidableEq (V i)] (x y : ∀ i, V i) :
    Finset ((Sigma fun i : Fin k => V i.val) ×
      (Sigma fun i : Fin k => V i.val)) :=
  Finset.univ.image (fun i : Fin (k - 1) =>
    ((⟨⟨i.val, by have h := i.isLt; omega⟩, y i.val⟩ :
        Sigma fun i : Fin k => V i.val),
      (⟨⟨i.val + 1, by have h := i.isLt; omega⟩, x (i.val + 1)⟩ :
        Sigma fun i : Fin k => V i.val))) ∪
  Finset.univ.image (fun i : Fin (k - 1) =>
    ((⟨⟨i.val + 1, by have h := i.isLt; omega⟩, x (i.val + 1)⟩ :
        Sigma fun i : Fin k => V i.val),
      (⟨⟨i.val, by have h := i.isLt; omega⟩, y i.val⟩ :
        Sigma fun i : Fin k => V i.val)))
lemma w63_mem_linkPairs {k : ℕ} {V : ℕ → Type}
    [∀ i, DecidableEq (V i)] (x y : ∀ i, V i)
    (p : (Sigma fun i : Fin k => V i.val) ×
      (Sigma fun i : Fin k => V i.val)) :
    p ∈ w63_linkPairs k V x y ↔
      ∃ i, ∃ h : i + 1 < k,
        p = (⟨⟨i, by omega⟩, y i⟩, ⟨⟨i + 1, h⟩, x (i + 1)⟩) ∨
        p = (⟨⟨i + 1, h⟩, x (i + 1)⟩, ⟨⟨i, by omega⟩, y i⟩) := by
  classical
  simp only [w63_linkPairs, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · intro h
    rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact ⟨i.val, by have := i.isLt; omega, Or.inl hi.symm⟩
    · exact ⟨i.val, by have := i.isLt; omega, Or.inr hi.symm⟩
  · intro h
    obtain ⟨i, hi, rfl | rfl⟩ := h
    · exact Or.inl ⟨⟨i, by omega⟩, rfl⟩
    · exact Or.inr ⟨⟨i, by omega⟩, rfl⟩
lemma w63_linkPairs_sum {k : ℕ} {V : ℕ → Type}
    [∀ i, DecidableEq (V i)] (x y : ∀ i, V i)
    (F : (Sigma fun i : Fin k => V i.val) →
      (Sigma fun i : Fin k => V i.val) → ℝ) :
    ∑ p ∈ w63_linkPairs k V x y, F p.1 p.2 =
      ∑ i : Fin (k - 1),
        (F ⟨⟨i.val, by have h := i.isLt; omega⟩, y i.val⟩
            ⟨⟨i.val + 1, by have h := i.isLt; omega⟩, x (i.val + 1)⟩ +
          F ⟨⟨i.val + 1, by have h := i.isLt; omega⟩, x (i.val + 1)⟩
            ⟨⟨i.val, by have h := i.isLt; omega⟩, y i.val⟩) := by
  classical
  unfold w63_linkPairs
  rw [Finset.sum_union, Finset.sum_image, Finset.sum_image,
    ← Finset.sum_add_distrib]
  · intro i _ j _ hh
    have h1 := congrArg (fun p => p.1.1.val) hh
    simp at h1
    exact Fin.ext h1
  · intro i _ j _ hh
    have h1 := congrArg (fun p => p.1.1.val) hh
    simp at h1
    exact Fin.ext (by omega)
  · rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp hp'
    obtain ⟨i, hi⟩ := hp
    obtain ⟨j, hj⟩ := hp'
    have h1 := congrArg (fun p => p.1.1.val) (hi.trans hj.symm)
    have h2 := congrArg (fun p => p.2.1.val) (hi.trans hj.symm)
    simp at h1 h2
    omega
lemma w63_link_sombor_decomp {k : ℕ} {V : ℕ → Type}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)) (x y : ∀ i, V i) :
    somborIndex (linkGraph k V G x y) =
      (1 / 2) * ((∑ i : Fin k, ∑ p ∈ w63_pairFinset (G i.val),
          w63_term (graphDegree (linkGraph k V G x y) ⟨i, p.1⟩)
            (graphDegree (linkGraph k V G x y) ⟨i, p.2⟩)) +
        ∑ i : Fin (k - 1),
          (w63_term
              (graphDegree (linkGraph k V G x y)
                ⟨⟨i.val, by have h := i.isLt; omega⟩, y i.val⟩)
              (graphDegree (linkGraph k V G x y)
                ⟨⟨i.val + 1, by have h := i.isLt; omega⟩,
                  x (i.val + 1)⟩) +
            w63_term
              (graphDegree (linkGraph k V G x y)
                ⟨⟨i.val + 1, by have h := i.isLt; omega⟩,
                  x (i.val + 1)⟩)
              (graphDegree (linkGraph k V G x y)
                ⟨⟨i.val, by have h := i.isLt; omega⟩, y i.val⟩))) := by
  classical
  rw [w63_sombor_eq]
  congr 1
  have hpairs : w63_pairFinset (linkGraph k V G x y) =
      w63_pairFinset (disjointUnionGraph k V G) ∪ w63_linkPairs k V x y := by
    ext p
    obtain ⟨a, b⟩ := p
    simp only [w63_mem_pairFinset, Finset.mem_union, w63_mem_linkPairs]
    constructor
    · intro h
      rcases h with h | ⟨hne, i, hi, hcase⟩
      · exact Or.inl h
      · refine Or.inr ⟨i, hi, ?_⟩
        rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl (Prod.ext ha hb)
        · exact Or.inr (Prod.ext ha hb)
    · intro h
      rcases h with h | ⟨i, hi, hcase | hcase⟩
      · exact Or.inl h
      · have ha : a = ⟨⟨i, by omega⟩, y i⟩ := congrArg Prod.fst hcase
        have hb : b = ⟨⟨i + 1, hi⟩, x (i + 1)⟩ := congrArg Prod.snd hcase
        subst ha
        subst hb
        refine Or.inr ⟨?_, i, hi, Or.inl ⟨rfl, rfl⟩⟩
        intro hh
        have := congrArg (fun a : Sigma fun i : Fin k => V i.val => a.1.val) hh
        simp at this
      · have ha : a = ⟨⟨i + 1, hi⟩, x (i + 1)⟩ := congrArg Prod.fst hcase
        have hb : b = ⟨⟨i, by omega⟩, y i⟩ := congrArg Prod.snd hcase
        subst ha
        subst hb
        refine Or.inr ⟨?_, i, hi, Or.inr ⟨rfl, rfl⟩⟩
        intro hh
        have := congrArg (fun a : Sigma fun i : Fin k => V i.val => a.1.val) hh
        simp at this
  have hdisj : Disjoint (w63_pairFinset (disjointUnionGraph k V G))
      (w63_linkPairs k V x y) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    rw [w63_mem_pairFinset] at hp
    obtain ⟨i, u, v, ha, hb, -⟩ := hp
    rw [w63_mem_linkPairs] at hp'
    obtain ⟨j, hj, hcase⟩ := hp'
    have hcomp : p.1.1.val = p.2.1.val := by rw [ha, hb]
    rcases hcase with hcase | hcase
    · rw [hcase] at hcomp
      simp at hcomp
    · rw [hcase] at hcomp
      simp at hcomp
  rw [hpairs, Finset.sum_union hdisj,
    w63_disjoint_pair_sum G
      (fun a b => w63_term (graphDegree (linkGraph k V G x y) a)
        (graphDegree (linkGraph k V G x y) b)),
    w63_linkPairs_sum x y
      (fun a b => w63_term (graphDegree (linkGraph k V G x y) a)
        (graphDegree (linkGraph k V G x y) b))]
def w63_circuitPred (k : ℕ) (V : ℕ → Type) (x : ∀ i, V i) (i : Fin k) :
    Sigma fun i : Fin k => V i.val :=
  if h : i.val = 0 then
    ⟨⟨k - 1, by have hlt := i.isLt; omega⟩, x (k - 1)⟩
  else
    ⟨⟨i.val - 1, by have hlt := i.isLt; omega⟩, x (i.val - 1)⟩
def w63_circuitSucc (k : ℕ) (V : ℕ → Type) (x : ∀ i, V i) (i : Fin k) :
    Sigma fun i : Fin k => V i.val :=
  if h : i.val + 1 = k then
    ⟨⟨0, by have hlt := i.isLt; omega⟩, x 0⟩
  else
    ⟨⟨i.val + 1, by have hlt := i.isLt; omega⟩, x (i.val + 1)⟩
lemma w63_circuitPred_val {k : ℕ} {V : ℕ → Type} (x : ∀ i, V i)
    (i : Fin k) :
    (w63_circuitPred k V x i).1.val =
      if i.val = 0 then k - 1 else i.val - 1 := by
  unfold w63_circuitPred
  split_ifs <;> rfl
lemma w63_circuitSucc_val {k : ℕ} {V : ℕ → Type} (x : ∀ i, V i)
    (i : Fin k) :
    (w63_circuitSucc k V x i).1.val =
      if i.val + 1 = k then 0 else i.val + 1 := by
  unfold w63_circuitSucc
  split_ifs <;> rfl
lemma w63_circuit_adj_iff {k : ℕ} (hk : 3 ≤ k) {V : ℕ → Type}
    (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i)
    (i : Fin k) (v : V i.val)
    (w : Sigma fun i : Fin k => V i.val) :
    (circuitGraph k V G x).Adj ⟨i, v⟩ w ↔
      (∃ u, (G i.val).Adj v u ∧ w = ⟨i, u⟩) ∨
      (v = x i.val ∧ (w = w63_circuitPred k V x i ∨
        w = w63_circuitSucc k V x i)) := by
  constructor
  · intro h
    rcases h with h | ⟨hne, hcase⟩
    · obtain ⟨i', u, v', ha, hb, huv⟩ := h
      have hi : i' = i := congrArg Sigma.fst ha.symm
      subst hi
      have hu : u = v :=
        (eq_of_heq (Sigma.mk.inj_iff.mp ha).2).symm
      subst hu
      exact Or.inl ⟨v', huv, hb⟩
    · rcases hcase with ⟨j, hj, hcase⟩ | ⟨h0, hcase⟩
      · rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hji : j = i.val := by
            have := congrArg (fun a : Sigma fun i : Fin k => V i.val =>
              a.1.val) ha
            simpa using this.symm
          have hv : v = x i.val :=
            w63_eq_contact_of_heq x hji.symm (Sigma.mk.inj_iff.mp ha).2
          refine Or.inr ⟨hv, Or.inr ?_⟩
          rw [hb]
          unfold w63_circuitSucc
          rw [dif_neg (by omega)]
          exact w63_contact_eq x (by omega : j + 1 = i.val + 1) hj (by omega)
        · have hji : j + 1 = i.val := by
            have := congrArg (fun a : Sigma fun i : Fin k => V i.val =>
              a.1.val) ha
            simpa using this.symm
          have hv : v = x i.val :=
            w63_eq_contact_of_heq x hji.symm (Sigma.mk.inj_iff.mp ha).2
          refine Or.inr ⟨hv, Or.inl ?_⟩
          rw [hb]
          unfold w63_circuitPred
          rw [dif_neg (by omega)]
          exact w63_contact_eq x (by omega : j = i.val - 1)
            (by omega) (by have hlt := i.isLt; omega)
      · rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hji : k - 1 = i.val := by
            have := congrArg (fun a : Sigma fun i : Fin k => V i.val =>
              a.1.val) ha
            simpa using this.symm
          have hv : v = x i.val :=
            w63_eq_contact_of_heq x hji.symm (Sigma.mk.inj_iff.mp ha).2
          refine Or.inr ⟨hv, Or.inr ?_⟩
          rw [hb]
          unfold w63_circuitSucc
          rw [dif_pos (by omega)]
        · have hji : 0 = i.val := by
            have := congrArg (fun a : Sigma fun i : Fin k => V i.val =>
              a.1.val) ha
            simpa using this.symm
          have hv : v = x i.val :=
            w63_eq_contact_of_heq x hji.symm (Sigma.mk.inj_iff.mp ha).2
          refine Or.inr ⟨hv, Or.inl ?_⟩
          rw [hb]
          unfold w63_circuitPred
          rw [dif_pos hji.symm]
  · intro h
    rcases h with ⟨u, huv, rfl⟩ | ⟨hv, rfl | rfl⟩
    · exact Or.inl ⟨i, v, u, rfl, rfl, huv⟩
    · by_cases hi : i.val = 0
      · have hpre : w63_circuitPred k V x i =
            ⟨⟨k - 1, by omega⟩, x (k - 1)⟩ := by
          unfold w63_circuitPred
          rw [dif_pos hi]
        rw [hpre]
        refine Or.inr ⟨?_, Or.inr ⟨by omega, Or.inr ⟨?_, rfl⟩⟩⟩
        · intro hh
          have := congrArg (fun a : Sigma fun i : Fin k => V i.val =>
            a.1.val) hh
          simp [hi] at this
          omega
        · rw [hv]
          exact w63_contact_eq x hi i.isLt _
      · have hpre : w63_circuitPred k V x i =
            ⟨⟨i.val - 1, by have hlt := i.isLt; omega⟩, x (i.val - 1)⟩ := by
          unfold w63_circuitPred
          rw [dif_neg hi]
        rw [hpre]
        refine Or.inr ⟨?_, Or.inl ⟨i.val - 1, by have hlt := i.isLt; omega,
          Or.inr ⟨?_, rfl⟩⟩⟩
        · intro hh
          have := congrArg (fun a : Sigma fun i : Fin k => V i.val =>
            a.1.val) hh
          simp at this
          omega
        · rw [hv]
          exact w63_contact_eq x (by omega : i.val = i.val - 1 + 1)
            i.isLt _
    · by_cases hi : i.val + 1 = k
      · have hsuc : w63_circuitSucc k V x i =
            ⟨⟨0, by omega⟩, x 0⟩ := by
          unfold w63_circuitSucc
          rw [dif_pos hi]
        rw [hsuc]
        refine Or.inr ⟨?_, Or.inr ⟨by omega, Or.inl ⟨?_, rfl⟩⟩⟩
        · intro hh
          have := congrArg (fun a : Sigma fun i : Fin k => V i.val =>
            a.1.val) hh
          simp at this
          omega
        · rw [hv]
          exact w63_contact_eq x (by omega : i.val = k - 1) i.isLt _
      · have hsuc : w63_circuitSucc k V x i =
            ⟨⟨i.val + 1, by have hlt := i.isLt; omega⟩, x (i.val + 1)⟩ := by
          unfold w63_circuitSucc
          rw [dif_neg hi]
        rw [hsuc]
        refine Or.inr ⟨?_, Or.inl ⟨i.val, by have hlt := i.isLt; omega,
          Or.inl ⟨?_, rfl⟩⟩⟩
        · intro hh
          have := congrArg (fun a : Sigma fun i : Fin k => V i.val =>
            a.1.val) hh
          simp at this
        · rw [hv]
lemma w63_circuit_degree {k : ℕ} (hk : 3 ≤ k) {V : ℕ → Type}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i)
    (i : Fin k) (v : V i.val) :
    graphDegree (circuitGraph k V G x) ⟨i, v⟩ =
      graphDegree (G i.val) v + (if v = x i.val then 2 else 0) := by
  classical
  have hpre_ne : (w63_circuitPred k V x i).1.val ≠ i.val := by
    rw [w63_circuitPred_val]
    split_ifs with h <;> omega
  have hsuc_ne : (w63_circuitSucc k V x i).1.val ≠ i.val := by
    rw [w63_circuitSucc_val]
    split_ifs with h <;> omega
  have hpre_suc : w63_circuitPred k V x i ≠ w63_circuitSucc k V x i := by
    intro hh
    have h1 := congrArg (fun a : Sigma fun i : Fin k => V i.val =>
      a.1.val) hh
    rw [w63_circuitPred_val, w63_circuitSucc_val] at h1
    split_ifs at h1 <;> omega
  have hneigh :
      @Finset.filter (Sigma fun i : Fin k => V i.val)
          ((circuitGraph k V G x).Adj ⟨i, v⟩) (Classical.decPred _)
          Finset.univ =
        ((@Finset.filter (V i.val) ((G i.val).Adj v) (Classical.decPred _)
            Finset.univ).image (fun u => (⟨i, u⟩ :
              Sigma fun i : Fin k => V i.val))) ∪
        (if v = x i.val then
          {w63_circuitPred k V x i, w63_circuitSucc k V x i} else ∅) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false]
    rw [w63_circuit_adj_iff hk]
    constructor
    · intro h
      rcases h with ⟨u, huv, rfl⟩ | ⟨hv, hw | hw⟩
      · exact Or.inl ⟨u, huv, rfl⟩
      · exact Or.inr (by rw [if_pos hv]; simp [hw])
      · exact Or.inr (by rw [if_pos hv]; simp [hw])
    · intro h
      rcases h with ⟨u, huv, rfl⟩ | h
      · exact Or.inl ⟨u, huv, rfl⟩
      · by_cases hv : v = x i.val
        · rw [if_pos hv] at h
          have h' : w = w63_circuitPred k V x i ∨
              w = w63_circuitSucc k V x i := by
            simpa using h
          exact Or.inr ⟨hv, h'⟩
        · rw [if_neg hv] at h
          exact absurd h (Finset.notMem_empty _)
  rw [w63_degree_eq_card_filter, hneigh]
  have hdisj : Disjoint
      ((@Finset.filter (V i.val) ((G i.val).Adj v) (Classical.decPred _)
          Finset.univ).image (fun u => (⟨i, u⟩ :
            Sigma fun i : Fin k => V i.val)))
      (if v = x i.val then
        {w63_circuitPred k V x i, w63_circuitSucc k V x i} else ∅) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hw
    obtain ⟨u, -, rfl⟩ := hw
    by_cases hv : v = x i.val
    · rw [if_pos hv] at hw'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
      rcases hw' with hw' | hw'
      · have := congrArg (fun a : Sigma fun i : Fin k => V i.val =>
          a.1.val) hw'
        simp at this
        exact hpre_ne this.symm
      · have := congrArg (fun a : Sigma fun i : Fin k => V i.val =>
          a.1.val) hw'
        simp at this
        exact hsuc_ne this.symm
    · rw [if_neg hv] at hw'
      exact Finset.notMem_empty _ hw'
  rw [Finset.card_union_of_disjoint hdisj]
  have hcard_image :
      ((@Finset.filter (V i.val) ((G i.val).Adj v) (Classical.decPred _)
          Finset.univ).image (fun u => (⟨i, u⟩ :
            Sigma fun i : Fin k => V i.val))).card =
        graphDegree (G i.val) v := by
    rw [w63_degree_eq_card_filter, Finset.card_image_of_injOn]
    intro u _ u' _ hh
    exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  rw [hcard_image]
  by_cases hv : v = x i.val <;> simp [hv, hpre_suc]
noncomputable def w63_circuitPairs (k : ℕ) (V : ℕ → Type)
    [∀ i, DecidableEq (V i)] (x : ∀ i, V i) (hk : 0 < k) :
    Finset ((Sigma fun i : Fin k => V i.val) ×
      (Sigma fun i : Fin k => V i.val)) :=
  (Finset.univ.image (fun i : Fin (k - 1) =>
    ((⟨⟨i.val, by have h := i.isLt; omega⟩, x i.val⟩ :
        Sigma fun i : Fin k => V i.val),
      (⟨⟨i.val + 1, by have h := i.isLt; omega⟩, x (i.val + 1)⟩ :
        Sigma fun i : Fin k => V i.val))) ∪
  Finset.univ.image (fun i : Fin (k - 1) =>
    ((⟨⟨i.val + 1, by have h := i.isLt; omega⟩, x (i.val + 1)⟩ :
        Sigma fun i : Fin k => V i.val),
      (⟨⟨i.val, by have h := i.isLt; omega⟩, x i.val⟩ :
        Sigma fun i : Fin k => V i.val)))) ∪
  {((⟨⟨k - 1, by omega⟩, x (k - 1)⟩ :
        Sigma fun i : Fin k => V i.val),
      (⟨⟨0, hk⟩, x 0⟩ : Sigma fun i : Fin k => V i.val)),
    ((⟨⟨0, hk⟩, x 0⟩ : Sigma fun i : Fin k => V i.val),
      (⟨⟨k - 1, by omega⟩, x (k - 1)⟩ :
        Sigma fun i : Fin k => V i.val))}
lemma w63_mem_circuitPairs {k : ℕ} {V : ℕ → Type}
    [∀ i, DecidableEq (V i)] (x : ∀ i, V i) (hk : 0 < k)
    (p : (Sigma fun i : Fin k => V i.val) ×
      (Sigma fun i : Fin k => V i.val)) :
    p ∈ w63_circuitPairs k V x hk ↔
      (∃ i, ∃ h : i + 1 < k,
        p = (⟨⟨i, by omega⟩, x i⟩, ⟨⟨i + 1, h⟩, x (i + 1)⟩) ∨
        p = (⟨⟨i + 1, h⟩, x (i + 1)⟩, ⟨⟨i, by omega⟩, x i⟩)) ∨
      p = (⟨⟨k - 1, by omega⟩, x (k - 1)⟩, ⟨⟨0, hk⟩, x 0⟩) ∨
      p = (⟨⟨0, hk⟩, x 0⟩, ⟨⟨k - 1, by omega⟩, x (k - 1)⟩) := by
  classical
  simp only [w63_circuitPairs, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    rcases h with (⟨i, hi⟩ | ⟨i, hi⟩) | h | h
    · exact Or.inl ⟨i.val, by have := i.isLt; omega, Or.inl hi.symm⟩
    · exact Or.inl ⟨i.val, by have := i.isLt; omega, Or.inr hi.symm⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro h
    rcases h with ⟨i, hi, rfl | rfl⟩ | rfl | rfl
    · exact Or.inl (Or.inl ⟨⟨i, by omega⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨⟨i, by omega⟩, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
lemma w63_circuitPairs_sum {k : ℕ} (hk : 3 ≤ k) {V : ℕ → Type}
    [∀ i, DecidableEq (V i)] (x : ∀ i, V i)
    (F : (Sigma fun i : Fin k => V i.val) →
      (Sigma fun i : Fin k => V i.val) → ℝ) :
    ∑ p ∈ w63_circuitPairs k V x (by omega), F p.1 p.2 =
      (∑ i : Fin (k - 1),
        (F ⟨⟨i.val, by have h := i.isLt; omega⟩, x i.val⟩
            ⟨⟨i.val + 1, by have h := i.isLt; omega⟩, x (i.val + 1)⟩ +
          F ⟨⟨i.val + 1, by have h := i.isLt; omega⟩, x (i.val + 1)⟩
            ⟨⟨i.val, by have h := i.isLt; omega⟩, x i.val⟩)) +
      (F ⟨⟨k - 1, by omega⟩, x (k - 1)⟩ ⟨⟨0, by omega⟩, x 0⟩ +
        F ⟨⟨0, by omega⟩, x 0⟩ ⟨⟨k - 1, by omega⟩, x (k - 1)⟩) := by
  classical
  unfold w63_circuitPairs
  have hdisj_close : Disjoint
      (Finset.univ.image (fun i : Fin (k - 1) =>
        ((⟨⟨i.val, by have h := i.isLt; omega⟩, x i.val⟩ :
            Sigma fun i : Fin k => V i.val),
          (⟨⟨i.val + 1, by have h := i.isLt; omega⟩, x (i.val + 1)⟩ :
            Sigma fun i : Fin k => V i.val))) ∪
      Finset.univ.image (fun i : Fin (k - 1) =>
        ((⟨⟨i.val + 1, by have h := i.isLt; omega⟩, x (i.val + 1)⟩ :
            Sigma fun i : Fin k => V i.val),
          (⟨⟨i.val, by have h := i.isLt; omega⟩, x i.val⟩ :
            Sigma fun i : Fin k => V i.val))))
      ({((⟨⟨k - 1, by omega⟩, x (k - 1)⟩ :
            Sigma fun i : Fin k => V i.val),
          (⟨⟨0, by omega⟩, x 0⟩ : Sigma fun i : Fin k => V i.val)),
        ((⟨⟨0, by omega⟩, x 0⟩ : Sigma fun i : Fin k => V i.val),
          (⟨⟨k - 1, by omega⟩, x (k - 1)⟩ :
            Sigma fun i : Fin k => V i.val))} :
        Finset ((Sigma fun i : Fin k => V i.val) ×
          (Sigma fun i : Fin k => V i.val))) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton] at hp hp'
    have hcomp : ∀ a b : ℕ, p.1.1.val = a → p.2.1.val = b →
        (a + 1 = b ∧ a < k - 1) ∨ (b + 1 = a ∧ b < k - 1) := by
      intro a b ha hb
      rcases hp with ⟨i, hi⟩ | ⟨i, hi⟩
      · left
        have h1 := congrArg (fun p => p.1.1.val) hi
        have h2 := congrArg (fun p => p.2.1.val) hi
        simp at h1 h2
        omega
      · right
        have h1 := congrArg (fun p => p.1.1.val) hi
        have h2 := congrArg (fun p => p.2.1.val) hi
        simp at h1 h2
        omega
    rcases hp' with hp' | hp'
    · have h1 : p.1.1.val = k - 1 := by rw [hp']
      have h2 : p.2.1.val = 0 := by rw [hp']
      rcases hcomp _ _ h1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
    · have h1 : p.1.1.val = 0 := by rw [hp']
      have h2 : p.2.1.val = k - 1 := by rw [hp']
      rcases hcomp _ _ h1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  rw [Finset.sum_union hdisj_close, Finset.sum_union, Finset.sum_image,
    Finset.sum_image, ← Finset.sum_add_distrib]
  · have hne : ((⟨⟨k - 1, by omega⟩, x (k - 1)⟩ :
          Sigma fun i : Fin k => V i.val),
        (⟨⟨0, by omega⟩, x 0⟩ : Sigma fun i : Fin k => V i.val)) ≠
        ((⟨⟨0, by omega⟩, x 0⟩ : Sigma fun i : Fin k => V i.val),
          (⟨⟨k - 1, by omega⟩, x (k - 1)⟩ :
            Sigma fun i : Fin k => V i.val)) := by
      intro hh
      have := congrArg (fun p => p.1.1.val) hh
      simp at this
      omega
    rw [Finset.sum_pair hne]
  · intro i _ j _ hh
    have h1 := congrArg (fun p => p.1.1.val) hh
    simp at h1
    exact Fin.ext (by omega)
  · intro i _ j _ hh
    have h1 := congrArg (fun p => p.1.1.val) hh
    simp at h1
    exact Fin.ext h1
  · rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp hp'
    obtain ⟨i, hi⟩ := hp
    obtain ⟨j, hj⟩ := hp'
    have h1 := congrArg (fun p => p.1.1.val) (hi.trans hj.symm)
    have h2 := congrArg (fun p => p.2.1.val) (hi.trans hj.symm)
    simp at h1 h2
    omega
lemma w63_circuit_sombor_decomp {k : ℕ} (hk : 3 ≤ k) {V : ℕ → Type}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i) :
    somborIndex (circuitGraph k V G x) =
      (1 / 2) * ((∑ i : Fin k, ∑ p ∈ w63_pairFinset (G i.val),
          w63_term (graphDegree (circuitGraph k V G x) ⟨i, p.1⟩)
            (graphDegree (circuitGraph k V G x) ⟨i, p.2⟩)) +
        ((∑ i : Fin (k - 1),
          (w63_term
              (graphDegree (circuitGraph k V G x)
                ⟨⟨i.val, by have h := i.isLt; omega⟩, x i.val⟩)
              (graphDegree (circuitGraph k V G x)
                ⟨⟨i.val + 1, by have h := i.isLt; omega⟩,
                  x (i.val + 1)⟩) +
            w63_term
              (graphDegree (circuitGraph k V G x)
                ⟨⟨i.val + 1, by have h := i.isLt; omega⟩,
                  x (i.val + 1)⟩)
              (graphDegree (circuitGraph k V G x)
                ⟨⟨i.val, by have h := i.isLt; omega⟩, x i.val⟩))) +
        (w63_term
            (graphDegree (circuitGraph k V G x)
              ⟨⟨k - 1, by omega⟩, x (k - 1)⟩)
            (graphDegree (circuitGraph k V G x) ⟨⟨0, by omega⟩, x 0⟩) +
          w63_term
            (graphDegree (circuitGraph k V G x) ⟨⟨0, by omega⟩, x 0⟩)
            (graphDegree (circuitGraph k V G x)
              ⟨⟨k - 1, by omega⟩, x (k - 1)⟩)))) := by
  classical
  rw [w63_sombor_eq]
  congr 1
  have hpairs : w63_pairFinset (circuitGraph k V G x) =
      w63_pairFinset (disjointUnionGraph k V G) ∪
        w63_circuitPairs k V x (by omega) := by
    ext p
    obtain ⟨a, b⟩ := p
    simp only [w63_mem_pairFinset, Finset.mem_union, w63_mem_circuitPairs]
    constructor
    · intro h
      rcases h with h | ⟨hne, hcase⟩
      · exact Or.inl h
      · rcases hcase with ⟨i, hi, hcase⟩ | ⟨h0, hcase⟩
        · refine Or.inr (Or.inl ⟨i, hi, ?_⟩)
          rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl (Prod.ext ha hb)
          · exact Or.inr (Prod.ext ha hb)
        · rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inr (Or.inr (Or.inl (Prod.ext ha hb)))
          · exact Or.inr (Or.inr (Or.inr (Prod.ext ha hb)))
    · intro h
      rcases h with h | ⟨i, hi, hcase | hcase⟩ | hcase | hcase
      · exact Or.inl h
      · have ha : a = ⟨⟨i, by omega⟩, x i⟩ := congrArg Prod.fst hcase
        have hb : b = ⟨⟨i + 1, hi⟩, x (i + 1)⟩ := congrArg Prod.snd hcase
        subst ha
        subst hb
        refine Or.inr ⟨?_, Or.inl ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩⟩
        intro hh
        have := congrArg (fun a : Sigma fun i : Fin k => V i.val =>
          a.1.val) hh
        simp at this
      · have ha : a = ⟨⟨i + 1, hi⟩, x (i + 1)⟩ := congrArg Prod.fst hcase
        have hb : b = ⟨⟨i, by omega⟩, x i⟩ := congrArg Prod.snd hcase
        subst ha
        subst hb
        refine Or.inr ⟨?_, Or.inl ⟨i, hi, Or.inr ⟨rfl, rfl⟩⟩⟩
        intro hh
        have := congrArg (fun a : Sigma fun i : Fin k => V i.val =>
          a.1.val) hh
        simp at this
      · have ha : a = ⟨⟨k - 1, by omega⟩, x (k - 1)⟩ :=
          congrArg Prod.fst hcase
        have hb : b = ⟨⟨0, by omega⟩, x 0⟩ := congrArg Prod.snd hcase
        subst ha
        subst hb
        refine Or.inr ⟨?_, Or.inr ⟨by omega, Or.inl ⟨rfl, rfl⟩⟩⟩
        intro hh
        have := congrArg (fun a : Sigma fun i : Fin k => V i.val =>
          a.1.val) hh
        simp at this
        omega
      · have ha : a = ⟨⟨0, by omega⟩, x 0⟩ := congrArg Prod.fst hcase
        have hb : b = ⟨⟨k - 1, by omega⟩, x (k - 1)⟩ :=
          congrArg Prod.snd hcase
        subst ha
        subst hb
        refine Or.inr ⟨?_, Or.inr ⟨by omega, Or.inr ⟨rfl, rfl⟩⟩⟩
        intro hh
        have := congrArg (fun a : Sigma fun i : Fin k => V i.val =>
          a.1.val) hh
        simp at this
        omega
  have hdisj : Disjoint (w63_pairFinset (disjointUnionGraph k V G))
      (w63_circuitPairs k V x (by omega)) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    rw [w63_mem_pairFinset] at hp
    obtain ⟨i, u, v, ha, hb, -⟩ := hp
    rw [w63_mem_circuitPairs] at hp'
    have hcomp : p.1.1.val = p.2.1.val := by rw [ha, hb]
    rcases hp' with ⟨j, hj, hcase | hcase⟩ | hcase | hcase <;>
      rw [hcase] at hcomp <;> simp at hcomp <;> omega
  rw [hpairs, Finset.sum_union hdisj,
    w63_disjoint_pair_sum G
      (fun a b => w63_term (graphDegree (circuitGraph k V G x) a)
        (graphDegree (circuitGraph k V G x) b)),
    w63_circuitPairs_sum hk x
      (fun a b => w63_term (graphDegree (circuitGraph k V G x) a)
        (graphDegree (circuitGraph k V G x) b))]
lemma w63_disjoint_degree {k : ℕ} {V : ℕ → Type}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)) (i : Fin k) (u : V i.val) :
    graphDegree (disjointUnionGraph k V G) ⟨i, u⟩ =
      graphDegree (G i.val) u := by
  classical
  rw [w63_degree_eq_card_filter, w63_degree_eq_card_filter]
  symm
  apply Finset.card_bij (fun v _ => (⟨i, v⟩ :
    Sigma fun i : Fin k => V i.val))
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨i, u, v, rfl, rfl, hv⟩
  · intro v _ v' _ hh
    exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨i', u', v', ha, hb, huv⟩ := hw
    have hi : i' = i := congrArg Sigma.fst ha.symm
    subst hi
    have hu : u' = u :=
      (eq_of_heq (Sigma.mk.inj_iff.mp ha).2).symm
    subst hu
    exact ⟨v', by simp [huv], hb.symm⟩
lemma w63_orig_pair_sum_ge {k : ℕ} {V : ℕ → Type}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i))
    (H : SimpleGraph (Sigma fun i : Fin k => V i.val))
    (hH : ∀ a b, (disjointUnionGraph k V G).Adj a b → H.Adj a b) :
    (∑ i ∈ Finset.range k, somborIndex (G i)) ≤
      (1 / 2) * ∑ i : Fin k, ∑ p ∈ w63_pairFinset (G i.val),
        w63_term (graphDegree H ⟨i, p.1⟩) (graphDegree H ⟨i, p.2⟩) := by
  have hdeg : ∀ (i : Fin k) (u : V i.val),
      graphDegree (G i.val) u ≤ graphDegree H ⟨i, u⟩ := by
    intro i u
    rw [← w63_disjoint_degree G i u]
    exact w63_degree_mono_adj hH ⟨i, u⟩
  rw [← Fin.sum_univ_eq_sum_range (fun i => somborIndex (G i)) k,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [w63_sombor_eq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro p _
  exact w63_term_mono (hdeg i p.1) (hdeg i p.2)
theorem prove_claim_3 : claim_3 := by
  intro V _ _ G u v huv
  classical
  have hdeg_le : ∀ a, graphDegree (G.deleteEdges {Sym2.mk u v}) a ≤
      graphDegree G a := by
    intro a
    apply w63_degree_mono_adj
    intro a b h
    exact (SimpleGraph.deleteEdges_adj.mp h).1
  have hsubset : w63_pairFinset (G.deleteEdges {Sym2.mk u v}) ⊆
      w63_pairFinset G \ {(u, v), (v, u)} := by
    intro p hp
    rw [w63_mem_pairFinset] at hp
    obtain ⟨hadj, hnot⟩ := SimpleGraph.deleteEdges_adj.mp hp
    simp only [Finset.mem_sdiff, w63_mem_pairFinset, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, not_or]
    refine ⟨hadj, ?_, ?_⟩
    · intro h
      obtain ⟨h1, h2⟩ := h
      apply hnot
      simp
    · intro h
      obtain ⟨h1, h2⟩ := h
      apply hnot
      simp [Sym2.eq_swap]
  have hsum : ∑ p ∈ w63_pairFinset (G.deleteEdges {Sym2.mk u v}),
        w63_term (graphDegree (G.deleteEdges {Sym2.mk u v}) p.1)
          (graphDegree (G.deleteEdges {Sym2.mk u v}) p.2) ≤
      ∑ p ∈ w63_pairFinset G,
          w63_term (graphDegree G p.1) (graphDegree G p.2) -
        2 * w63_term (graphDegree G u) (graphDegree G v) := by
    calc ∑ p ∈ w63_pairFinset (G.deleteEdges {Sym2.mk u v}),
          w63_term (graphDegree (G.deleteEdges {Sym2.mk u v}) p.1)
            (graphDegree (G.deleteEdges {Sym2.mk u v}) p.2)
        ≤ ∑ p ∈ w63_pairFinset (G.deleteEdges {Sym2.mk u v}),
            w63_term (graphDegree G p.1) (graphDegree G p.2) :=
          Finset.sum_le_sum (fun p _ =>
            w63_term_mono (hdeg_le p.1) (hdeg_le p.2))
      _ ≤ ∑ p ∈ w63_pairFinset G \ {(u, v), (v, u)},
            w63_term (graphDegree G p.1) (graphDegree G p.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubset
            (fun p _ _ => w63_term_nonneg _ _)
      _ = ∑ p ∈ w63_pairFinset G,
            w63_term (graphDegree G p.1) (graphDegree G p.2) -
          2 * w63_term (graphDegree G u) (graphDegree G v) := by
          have hpair_sub : ({(u, v), (v, u)} :
              Finset (V × V)) ⊆ w63_pairFinset G := by
            intro p hp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rw [w63_mem_pairFinset]
            rcases hp with rfl | rfl
            · exact huv
            · exact G.adj_symm huv
          have hne : (u, v) ≠ (v, u) := by
            intro hh
            have h1 : u = v := (Prod.ext_iff.mp hh).1
            subst h1
            exact G.irrefl huv
          rw [← Finset.sum_sdiff hpair_sub, Finset.sum_pair hne,
            w63_term_comm (graphDegree G v) (graphDegree G u)]
          ring
  have hterm : |(graphDegree G u : ℝ) - (graphDegree G v : ℝ)| /
        Real.sqrt 2 <
      w63_term (graphDegree G u) (graphDegree G v) :=
    w63_abs_div_lt_term (by
      have := w63_degree_pos_of_adj G huv
      omega)
  rw [w63_sombor_eq, w63_sombor_eq]
  linarith [hsum, hterm]
theorem prove_claim_4 : claim_4 := by
  intro k V _ _ G x y hk _
  classical
  have horig := w63_orig_pair_sum_ge G (linkGraph k V G x y)
    (fun a b h => Or.inl h)
  have hlink : (∑ i ∈ Finset.range (k - 1),
        |(graphDegree (G i) (y i) : ℝ) -
          (graphDegree (G (i + 1)) (x (i + 1)) : ℝ)| / Real.sqrt 2) <
      (1 / 2) * ∑ i : Fin (k - 1),
        (w63_term
            (graphDegree (linkGraph k V G x y)
              ⟨⟨i.val, by have h := i.isLt; omega⟩, y i.val⟩)
            (graphDegree (linkGraph k V G x y)
              ⟨⟨i.val + 1, by have h := i.isLt; omega⟩, x (i.val + 1)⟩) +
          w63_term
            (graphDegree (linkGraph k V G x y)
              ⟨⟨i.val + 1, by have h := i.isLt; omega⟩, x (i.val + 1)⟩)
            (graphDegree (linkGraph k V G x y)
              ⟨⟨i.val, by have h := i.isLt; omega⟩, y i.val⟩)) := by
    have hterm : ∀ i : Fin (k - 1),
        2 * (|(graphDegree (G i.val) (y i.val) : ℝ) -
            (graphDegree (G (i.val + 1)) (x (i.val + 1)) : ℝ)| /
          Real.sqrt 2) <
        w63_term
            (graphDegree (linkGraph k V G x y)
              ⟨⟨i.val, by have h := i.isLt; omega⟩, y i.val⟩)
            (graphDegree (linkGraph k V G x y)
              ⟨⟨i.val + 1, by have h := i.isLt; omega⟩, x (i.val + 1)⟩) +
          w63_term
            (graphDegree (linkGraph k V G x y)
              ⟨⟨i.val + 1, by have h := i.isLt; omega⟩, x (i.val + 1)⟩)
            (graphDegree (linkGraph k V G x y)
              ⟨⟨i.val, by have h := i.isLt; omega⟩, y i.val⟩) := by
      intro i
      have hi1 : i.val + 1 < k := by have := i.isLt; omega
      have hdy : graphDegree (G i.val) (y i.val) + 1 ≤
          graphDegree (linkGraph k V G x y)
            ⟨⟨i.val, by omega⟩, y i.val⟩ := by
        rw [w63_link_degree]
        simp [hi1]
      have hdx : graphDegree (G (i.val + 1)) (x (i.val + 1)) + 1 ≤
          graphDegree (linkGraph k V G x y)
            ⟨⟨i.val + 1, hi1⟩, x (i.val + 1)⟩ := by
        rw [w63_link_degree]
        simp
      have h1 : |(graphDegree (G i.val) (y i.val) : ℝ) -
            (graphDegree (G (i.val + 1)) (x (i.val + 1)) : ℝ)| /
          Real.sqrt 2 <
          w63_term (graphDegree (G i.val) (y i.val) + 1)
            (graphDegree (G (i.val + 1)) (x (i.val + 1)) + 1) :=
        w63_abs_div_lt_term_succ _ _
      have h2 := w63_term_mono hdy hdx
      have h3 := w63_term_mono hdx hdy
      rw [w63_term_comm] at h3
      linarith
    have hsum := Finset.sum_lt_sum
      (s := (Finset.univ : Finset (Fin (k - 1))))
      (f := fun i : Fin (k - 1) => 2 *
        (|(graphDegree (G i.val) (y i.val) : ℝ) -
            (graphDegree (G (i.val + 1)) (x (i.val + 1)) : ℝ)| /
          Real.sqrt 2))
      (g := fun i : Fin (k - 1) =>
        w63_term
            (graphDegree (linkGraph k V G x y)
              ⟨⟨i.val, by have h := i.isLt; omega⟩, y i.val⟩)
            (graphDegree (linkGraph k V G x y)
              ⟨⟨i.val + 1, by have h := i.isLt; omega⟩, x (i.val + 1)⟩) +
          w63_term
            (graphDegree (linkGraph k V G x y)
              ⟨⟨i.val + 1, by have h := i.isLt; omega⟩, x (i.val + 1)⟩)
            (graphDegree (linkGraph k V G x y)
              ⟨⟨i.val, by have h := i.isLt; omega⟩, y i.val⟩))
      (fun i _ => (hterm i).le)
      ⟨⟨0, by omega⟩, Finset.mem_univ _, hterm ⟨0, by omega⟩⟩
    rw [Fin.sum_univ_eq_sum_range
      (fun i => 2 * (|(graphDegree (G i) (y i) : ℝ) -
          (graphDegree (G (i + 1)) (x (i + 1)) : ℝ)| / Real.sqrt 2))
      (k - 1), ← Finset.mul_sum] at hsum
    linarith
  rw [w63_link_sombor_decomp]
  linarith [horig, hlink]

end Sub.S9310
