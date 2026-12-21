import Mathlib
import Audit.A8661

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9298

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
lemma w63_term_self (a : ℕ) : w63_term a a = (a : ℝ) * Real.sqrt 2 := by
  unfold w63_term
  have h : (a : ℝ) ^ 2 + (a : ℝ) ^ 2 = ((a : ℝ) * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [h, Real.sqrt_sq (by positivity)]
lemma w63_degree_eq_card_filter {V : Type} [Fintype V]
    (G : SimpleGraph V) (a : V) :
    graphDegree G a =
      (@Finset.filter V (G.Adj a) (Classical.decPred _) Finset.univ).card :=
  rfl
lemma w63_sum_degree_eq_card_pairs {V : Type} [Fintype V]
    (G : SimpleGraph V) :
    ∑ a, graphDegree G a = (w63_pairFinset G).card := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (w63_pairFinset G) (Finset.univ : Finset V) (fun p => p.1)
  rw [Finset.filter_true_of_mem (fun p _ => Finset.mem_univ p.1)] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro a _
  rw [w63_degree_eq_card_filter]
  apply Finset.card_bij (fun b _ => (a, b))
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    simp [w63_mem_pairFinset, hb]
  · intro b₁ _ b₂ _ hb
    exact Prod.ext_iff.mp hb |>.2
  · intro p hp
    simp only [Finset.mem_filter, w63_mem_pairFinset] at hp
    obtain ⟨hadj, rfl⟩ := hp
    exact ⟨p.2, by simp [hadj], rfl⟩
lemma w63_card_pairs_swap {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D : V → ℕ) (r s : ℕ) :
    ((w63_pairFinset G).filter (fun p => D p.1 = r ∧ D p.2 = s)).card =
      ((w63_pairFinset G).filter (fun p => D p.1 = s ∧ D p.2 = r)).card := by
  classical
  apply Finset.card_bij (fun p _ => (p.2, p.1))
  · intro p hp
    simp only [Finset.mem_filter, w63_mem_pairFinset] at hp ⊢
    exact ⟨G.adj_symm hp.1, hp.2.2, hp.2.1⟩
  · intro p _ p' _ hh
    exact Prod.ext (Prod.ext_iff.mp hh).2 (Prod.ext_iff.mp hh).1
  · intro q hq
    simp only [Finset.mem_filter, w63_mem_pairFinset] at hq
    exact ⟨(q.2, q.1),
      by simp [w63_mem_pairFinset, G.adj_symm hq.1, hq.2.2, hq.2.1], rfl⟩
lemma w63_card_pairs_fst_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D : V → ℕ) (r : ℕ) :
    ((w63_pairFinset G).filter (fun p => D p.1 = r)).card =
      ∑ a ∈ Finset.univ.filter (fun a => D a = r), graphDegree G a := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (w63_pairFinset G) (Finset.univ.filter (fun a => D a = r))
    (fun p => p.1)
  have hR : {p ∈ w63_pairFinset G | p.1 ∈
        Finset.univ.filter (fun a => D a = r)} =
      (w63_pairFinset G).filter (fun p => D p.1 = r) := by
    ext p
    simp
  rw [hR] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro a _
  rw [w63_degree_eq_card_filter]
  apply Finset.card_bij (fun p _ => p.2)
  · intro p hp
    simp only [Finset.mem_filter, w63_mem_pairFinset] at hp
    simp [hp.2 ▸ hp.1]
  · intro p hp p' hp' hh
    simp only [Finset.mem_filter, w63_mem_pairFinset] at hp hp'
    exact Prod.ext (hp.2.trans hp'.2.symm) hh
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨(a, b), by simp [w63_mem_pairFinset, hb], rfl⟩
lemma w63_card_fst_split {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D : V → ℕ) {r s : ℕ} (hrs : r ≠ s)
    (hD : ∀ a, D a = r ∨ D a = s) :
    ((w63_pairFinset G).filter (fun p => D p.1 = r)).card =
      ((w63_pairFinset G).filter (fun p => D p.1 = r ∧ D p.2 = r)).card +
      ((w63_pairFinset G).filter (fun p => D p.1 = r ∧ D p.2 = s)).card := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := (w63_pairFinset G).filter (fun p => D p.1 = r))
    (p := fun p => D p.2 = r)
  have e1 : ((w63_pairFinset G).filter (fun p => D p.1 = r)).filter
        (fun p => D p.2 = r) =
      (w63_pairFinset G).filter (fun p => D p.1 = r ∧ D p.2 = r) := by
    ext p
    simp [and_assoc]
  have e2 : ((w63_pairFinset G).filter (fun p => D p.1 = r)).filter
        (fun p => ¬ D p.2 = r) =
      (w63_pairFinset G).filter (fun p => D p.1 = r ∧ D p.2 = s) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · intro hp
      obtain ⟨⟨hmem, h1⟩, h2⟩ := hp
      refine ⟨hmem, h1, ?_⟩
      rcases hD p.2 with hh | hh
      · exact absurd hh h2
      · exact hh
    · intro hp
      obtain ⟨hmem, h1, h2⟩ := hp
      refine ⟨⟨hmem, h1⟩, fun hh => hrs (hh.symm.trans h2)⟩
  rw [e1, e2] at h
  exact h.symm
lemma w63_weighted_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D : V → ℕ) {r s : ℕ} (hrs : r ≠ s)
    (hD : ∀ a, D a = r ∨ D a = s) :
    ∑ p ∈ w63_pairFinset G, w63_term (D p.1) (D p.2) =
      ((w63_pairFinset G).filter (fun p => D p.1 = r ∧ D p.2 = r)).card *
          w63_term r r +
        ((w63_pairFinset G).filter (fun p => D p.1 = r ∧ D p.2 = s)).card *
          w63_term r s +
        ((w63_pairFinset G).filter (fun p => D p.1 = s ∧ D p.2 = r)).card *
          w63_term s r +
        ((w63_pairFinset G).filter (fun p => D p.1 = s ∧ D p.2 = s)).card *
          w63_term s s := by
  classical
  have h := Finset.sum_fiberwise_of_maps_to
    (s := w63_pairFinset G)
    (t := ({(r, r), (r, s), (s, r), (s, s)} : Finset (ℕ × ℕ)))
    (g := fun p => (D p.1, D p.2))
    (by
      intro p _
      rcases hD p.1 with h1 | h1 <;> rcases hD p.2 with h2 | h2 <;>
        simp [h1, h2])
    (fun p => w63_term (D p.1) (D p.2))
  rw [← h]
  rw [Finset.sum_insert (by simp [hrs, Ne.symm hrs]),
    Finset.sum_insert (by simp [hrs, Ne.symm hrs]),
    Finset.sum_insert (by simp [hrs, Ne.symm hrs]),
    Finset.sum_singleton]
  have hfiber : ∀ a b : ℕ,
      (∑ p ∈ (w63_pairFinset G).filter (fun p => (D p.1, D p.2) = (a, b)),
        w63_term (D p.1) (D p.2)) =
      ((w63_pairFinset G).filter (fun p => D p.1 = a ∧ D p.2 = b)).card *
        w63_term a b := by
    intro a b
    have e : (w63_pairFinset G).filter (fun p => (D p.1, D p.2) = (a, b)) =
        (w63_pairFinset G).filter (fun p => D p.1 = a ∧ D p.2 = b) := by
      ext p
      simp [Prod.ext_iff]
    rw [e, Finset.sum_congr rfl (g := fun _ => w63_term a b)
      (by intro p hp
          simp only [Finset.mem_filter] at hp
          rw [hp.2.1, hp.2.2]), Finset.sum_const, nsmul_eq_mul]
  rw [hfiber r r, hfiber r s, hfiber s r, hfiber s s]
  ring
lemma w63_term_comm (a b : ℕ) : w63_term a b = w63_term b a := by
  unfold w63_term
  rw [add_comm]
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
lemma w63_zmod_natCast_eq_zero_iff {q n : ℕ} :
    (n : ZMod q) = 0 ↔ q ∣ n := by
  have h := ZMod.natCast_eq_natCast_iff n 0 q
  simp only [Nat.cast_zero] at h
  rw [h]
  constructor
  · intro hm
    exact Nat.dvd_of_mod_eq_zero hm
  · intro hd
    exact Nat.mod_eq_zero_of_dvd hd
lemma w63_cycle_degree {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (a : ZMod q) : graphDegree (cycleGraph q) a = 2 := by
  classical
  have h1 : (1 : ZMod q) ≠ 0 := by
    intro hh
    have hd : q ∣ 1 := by
      have : ((1 : ℕ) : ZMod q) = 0 := by exact_mod_cast hh
      exact w63_zmod_natCast_eq_zero_iff.mp this
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro hh
    have hd : q ∣ 2 := by
      have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast hh
      exact w63_zmod_natCast_eq_zero_iff.mp this
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  rw [w63_degree_eq_card_filter]
  have hneigh : @Finset.filter (ZMod q) ((cycleGraph q).Adj a)
        (Classical.decPred _) Finset.univ = {a + 1, a - 1} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      exact h.2
    · intro h
      refine ⟨?_, h⟩
      rcases h with rfl | rfl
      · intro hh
        apply h1
        have : a + 1 - a = 0 := by rw [← hh]; ring
        simpa using this
      · intro hh
        apply h1
        have e1 : a - (a - 1) = 1 := by ring
        rw [← hh] at e1
        simpa using e1.symm
  rw [hneigh, Finset.card_pair]
  intro hh
  apply h2
  have : (a + 1) - (a - 1) = 0 := by rw [hh]; ring
  have e : (a + 1) - (a - 1) = 2 := by ring
  rw [e] at this
  exact this
lemma w63_contact_card {q k h : ℕ} [NeZero q]
    (hh : (h : ZMod q) ≠ 0) :
    (Finset.univ.filter (fun a : Sigma fun _i : Fin k => ZMod q =>
      (a.2 = (h : ZMod q) ∧ a.1.val + 1 < k) ∨
      (a.2 = 0 ∧ 0 < a.1.val))).card = 2 * (k - 1) := by
  classical
  have hset : Finset.univ.filter
        (fun a : Sigma fun _i : Fin k => ZMod q =>
          (a.2 = (h : ZMod q) ∧ a.1.val + 1 < k) ∨
          (a.2 = 0 ∧ 0 < a.1.val)) =
      (Finset.univ.image (fun i : Fin (k - 1) =>
        (⟨⟨i.val + 1, by have hlt := i.isLt; omega⟩, (0 : ZMod q)⟩ :
          Sigma fun _i : Fin k => ZMod q))) ∪
      (Finset.univ.image (fun i : Fin (k - 1) =>
        (⟨⟨i.val, by have hlt := i.isLt; omega⟩, (h : ZMod q)⟩ :
          Sigma fun _i : Fin k => ZMod q))) := by
    ext a
    obtain ⟨i, u⟩ := a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image]
    constructor
    · intro hcase
      rcases hcase with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
      · exact Or.inr ⟨⟨i.val, by omega⟩, rfl⟩
      · refine Or.inl ⟨⟨i.val - 1, by have hlt := i.isLt; omega⟩, ?_⟩
        congr 1
        apply Fin.ext
        simp
        omega
    · intro hcase
      rcases hcase with ⟨j, hj⟩ | ⟨j, hj⟩
      · have h1 : i.val = j.val + 1 := by
          have := congrArg (fun a : Sigma fun _i : Fin k => ZMod q =>
            a.1.val) hj.symm
          simpa using this
        have h2 : u = 0 := by
          have := congrArg (fun a : Sigma fun _i : Fin k => ZMod q =>
            a.2) hj.symm
          simpa using this
        exact Or.inr ⟨h2, by omega⟩
      · have h1 : i.val = j.val := by
          have := congrArg (fun a : Sigma fun _i : Fin k => ZMod q =>
            a.1.val) hj.symm
          simpa using this
        have h2 : u = (h : ZMod q) := by
          have := congrArg (fun a : Sigma fun _i : Fin k => ZMod q =>
            a.2) hj.symm
          simpa using this
        exact Or.inl ⟨h2, by have := j.isLt; omega⟩
  rw [hset, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injOn, Finset.card_image_of_injOn,
      Finset.card_univ, Fintype.card_fin]
    omega
    · intro i _ j _ hij
      have := congrArg (fun a : Sigma fun _i : Fin k => ZMod q =>
        a.1.val) hij
      simp at this
      exact Fin.ext this
    · intro i _ j _ hij
      have := congrArg (fun a : Sigma fun _i : Fin k => ZMod q =>
        a.1.val) hij
      simp at this
      exact Fin.ext (by omega)
  · rw [Finset.disjoint_left]
    intro a ha ha'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha ha'
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, hj⟩ := ha'
    have h2 := congrArg (fun a : Sigma fun _i : Fin k => ZMod q =>
      a.2) hj
    simp at h2
    exact hh h2
lemma w63_term_three_three : w63_term 3 3 = 3 * Real.sqrt 2 := by
  rw [w63_term_self]
  norm_num
lemma w63_term_three_two : w63_term 3 2 = Real.sqrt 13 := by
  unfold w63_term
  norm_num
lemma w63_term_two_two : w63_term 2 2 = 2 * Real.sqrt 2 := by
  rw [w63_term_self]
  norm_num
lemma w63_poly_degree {q h k : ℕ} [NeZero q] (hq : 3 ≤ q)
    (hh : (h : ZMod q) ≠ 0)
    (a : Sigma fun _i : Fin k => ZMod q) :
    graphDegree (polyGraph q h k) a =
      if (a.2 = (h : ZMod q) ∧ a.1.val + 1 < k) ∨
          (a.2 = 0 ∧ 0 < a.1.val) then 3 else 2 := by
  obtain ⟨i, u⟩ := a
  show graphDegree (linkGraph k (fun _ => ZMod q)
      (fun _ => cycleGraph q) (fun _ => 0)
      (fun _ => (h : ZMod q))) ⟨i, u⟩ = _
  rw [w63_link_degree (fun _ => cycleGraph q) (fun _ => 0)
    (fun _ => (h : ZMod q)) i u]
  rw [w63_cycle_degree hq]
  by_cases h1 : u = (h : ZMod q) ∧ i.val + 1 < k
  · simp [h1, hh]
  · by_cases h2 : u = 0 ∧ 0 < i.val
    · simp [h1, h2, hh, Ne.symm hh]
    · simp [h1, h2, hh, Ne.symm hh]
lemma w63_poly_so_of_n33 {q h k : ℕ} [NeZero q] (hq : 3 ≤ q)
    (hh : (h : ZMod q) ≠ 0) (hk : 1 ≤ k) (N33 : ℕ)
    (hN33 : ((w63_pairFinset (polyGraph q h k)).filter
      (fun p => graphDegree (polyGraph q h k) p.1 = 3 ∧
        graphDegree (polyGraph q h k) p.2 = 3)).card = N33) :
    somborIndex (polyGraph q h k) =
      (1 / 2) * ((N33 : ℝ) * (3 * Real.sqrt 2) +
        (6 * (k : ℝ) - 6 - N33) * Real.sqrt 13 +
        (6 * (k : ℝ) - 6 - N33) * Real.sqrt 13 +
        (2 * (q : ℝ) * k + 2 * k - 2 - N33 -
          2 * (6 * (k : ℝ) - 6 - N33)) * (2 * Real.sqrt 2)) := by
  classical
  set D := graphDegree (polyGraph q h k) with hDdef
  have hD : ∀ a, D a = 3 ∨ D a = 2 := by
    intro a
    rw [hDdef, w63_poly_degree hq hh]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcontact_card : (Finset.univ.filter (fun a => D a = 3)).card =
      2 * (k - 1) := by
    have e : Finset.univ.filter (fun a => D a = 3) =
        Finset.univ.filter (fun a : Sigma fun _i : Fin k => ZMod q =>
          (a.2 = (h : ZMod q) ∧ a.1.val + 1 < k) ∨
          (a.2 = 0 ∧ 0 < a.1.val)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hDdef, w63_poly_degree hq hh]
      split_ifs with hc
      · simp [hc]
      · simp [hc]
    rw [e]
    exact w63_contact_card hh
  have hrow3 : ((w63_pairFinset (polyGraph q h k)).filter
        (fun p => D p.1 = 3)).card = 6 * (k - 1) := by
    rw [w63_card_pairs_fst_eq]
    rw [Finset.sum_congr rfl (g := fun _ => 3)
      (by intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          exact ha), Finset.sum_const, hcontact_card, smul_eq_mul]
    ring
  have htotal : (w63_pairFinset (polyGraph q h k)).card =
      2 * q * k + 2 * (k - 1) := by
    rw [← w63_sum_degree_eq_card_pairs]
    have hsum := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun a => D a = 3) D
    have hsum3 : ∑ a ∈ Finset.univ.filter (fun a => D a = 3), D a =
        3 * (2 * (k - 1)) := by
      rw [Finset.sum_congr rfl (g := fun _ => 3)
        (by intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            exact ha), Finset.sum_const, hcontact_card, smul_eq_mul,
        mul_comm]
    have hcard_not : (Finset.univ.filter (fun a => ¬ D a = 3)).card =
        q * k - 2 * (k - 1) := by
      have hcard_univ : (Finset.univ :
          Finset (Sigma fun _i : Fin k => ZMod q)).card = q * k := by
        rw [Finset.card_univ, Fintype.card_sigma]
        simp [ZMod.card q, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_comm]
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Sigma fun _i : Fin k => ZMod q)))
        (p := fun a => D a = 3)
      rw [hcontact_card, hcard_univ] at h
      omega
    have hsum2 : ∑ a ∈ Finset.univ.filter (fun a => ¬ D a = 3), D a =
        2 * (q * k - 2 * (k - 1)) := by
      rw [Finset.sum_congr rfl (g := fun _ => 2)
        (by intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            rcases hD a with h3 | h2
            · exact absurd h3 ha
            · exact h2), Finset.sum_const, hcard_not, smul_eq_mul,
        mul_comm]
    rw [← hsum, hsum3, hsum2]
    have hqk : 2 * (k - 1) ≤ q * k := by
      calc 2 * (k - 1) ≤ 2 * k := by
            apply Nat.mul_le_mul_left
            omega
        _ ≤ q * k := by
            apply Nat.mul_le_mul_right
            omega
    have h2qk : 2 * q * k = 2 * (q * k) := by ring
    omega
  have hsplit3 := w63_card_fst_split (polyGraph q h k) D
    (r := 3) (s := 2) (by norm_num) hD
  rw [hrow3, hN33] at hsplit3
  have hN32 : ((w63_pairFinset (polyGraph q h k)).filter
        (fun p => D p.1 = 3 ∧ D p.2 = 2)).card =
      6 * (k - 1) - N33 := by omega
  have hN23 : ((w63_pairFinset (polyGraph q h k)).filter
        (fun p => D p.1 = 2 ∧ D p.2 = 3)).card =
      6 * (k - 1) - N33 := by
    rw [← w63_card_pairs_swap (polyGraph q h k) D 3 2]
    exact hN32
  have hsplit2 := w63_card_fst_split (polyGraph q h k) D
    (r := 2) (s := 3) (by norm_num)
    (fun a => (hD a).symm)
  have hrow2 : ((w63_pairFinset (polyGraph q h k)).filter
        (fun p => D p.1 = 2)).card =
      (2 * q * k + 2 * (k - 1)) - 6 * (k - 1) := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := w63_pairFinset (polyGraph q h k))
      (p := fun p => D p.1 = 3)
    have e : (w63_pairFinset (polyGraph q h k)).filter
          (fun p => ¬ D p.1 = 3) =
        (w63_pairFinset (polyGraph q h k)).filter
          (fun p => D p.1 = 2) := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · intro hp
        refine ⟨hp.1, ?_⟩
        rcases hD p.1 with h3 | h2
        · exact absurd h3 hp.2
        · exact h2
      · intro hp
        refine ⟨hp.1, fun h3 => by omega⟩
    rw [e, hrow3, htotal] at hpart
    omega
  rw [hrow2, hN23] at hsplit2
  have hN22 : ((w63_pairFinset (polyGraph q h k)).filter
        (fun p => D p.1 = 2 ∧ D p.2 = 2)).card =
      (2 * q * k + 2 * (k - 1)) - 6 * (k - 1) -
        (6 * (k - 1) - N33) := by omega
  rw [w63_sombor_eq, w63_weighted_two (polyGraph q h k) D
    (by norm_num) hD, hN33, hN32, hN23, hN22,
    w63_term_three_three, w63_term_three_two, w63_term_two_two]
  have hterm23 : w63_term 2 3 = Real.sqrt 13 := by
    rw [w63_term_comm]
    exact w63_term_three_two
  rw [hterm23]
  have hk' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk]
    norm_num
  have hN33_le : N33 ≤ 6 * (k - 1) := by omega
  have hle1 : 6 * (k - 1) ≤ 2 * q * k + 2 * (k - 1) := by
    have hqk : 3 * k ≤ q * k := by
      apply Nat.mul_le_mul_right
      exact hq
    have h2qk : 2 * q * k = 2 * (q * k) := by ring
    omega
  have hle2 : 6 * (k - 1) - N33 ≤
      2 * q * k + 2 * (k - 1) - 6 * (k - 1) := by omega
  have hcast : ((2 * q * k + 2 * (k - 1) - 6 * (k - 1) -
        (6 * (k - 1) - N33) : ℕ) : ℝ) =
      2 * (q : ℝ) * k + 2 * ((k - 1 : ℕ) : ℝ) -
        6 * ((k - 1 : ℕ) : ℝ) -
        (6 * ((k - 1 : ℕ) : ℝ) - N33) := by
    rw [Nat.cast_sub hle2, Nat.cast_sub hle1, Nat.cast_sub hN33_le]
    push_cast
    ring
  rw [hcast, hk']
  push_cast [Nat.cast_sub hN33_le, hk']
  ring
lemma w63_card_linkPairs {k : ℕ} {V : ℕ → Type}
    [∀ i, DecidableEq (V i)] (x y : ∀ i, V i) :
    (w63_linkPairs k V x y).card = 2 * (k - 1) := by
  classical
  unfold w63_linkPairs
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn,
    Finset.card_image_of_injOn, Finset.card_univ, Fintype.card_fin]
  · omega
  · intro i _ j _ hij
    have h1 := congrArg (fun p => p.1.1.val) hij
    simp at h1
    exact Fin.ext (by omega)
  · intro i _ j _ hij
    have h1 := congrArg (fun p => p.1.1.val) hij
    simp at h1
    exact Fin.ext h1
  · refine Finset.disjoint_left.mpr ?_
    intro p hp hp'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp hp'
    obtain ⟨i, hi⟩ := hp
    obtain ⟨j, hj⟩ := hp'
    have h1 := congrArg (fun p => p.1.1.val) (hi.trans hj.symm)
    have h2 := congrArg (fun p => p.2.1.val) (hi.trans hj.symm)
    simp at h1 h2
    omega
lemma w63_h_cast_ne_zero {q h : ℕ} (hh1 : 1 ≤ h) (hhq : h < q) :
    (h : ZMod q) ≠ 0 := by
  intro hh
  have hd : q ∣ h := w63_zmod_natCast_eq_zero_iff.mp hh
  have := Nat.le_of_dvd (by omega) hd
  omega
lemma w63_h_cast_ne_one {q h : ℕ} (hh2 : 2 ≤ h) (h2h : 2 * h ≤ q) :
    (h : ZMod q) ≠ 1 := by
  intro hh
  have hlt : h < q := by omega
  have hv := congrArg ZMod.val hh
  rw [ZMod.val_natCast_of_lt hlt] at hv
  have h1v : (1 : ZMod q).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]
  rw [h1v] at hv
  omega
lemma w63_h_cast_add_one_ne_zero {q h : ℕ} (hh2 : 2 ≤ h)
    (h2h : 2 * h ≤ q) : (h : ZMod q) + 1 ≠ 0 := by
  intro hh
  have e : ((h + 1 : ℕ) : ZMod q) = 0 := by
    push_cast
    exact hh
  have hd : q ∣ h + 1 := w63_zmod_natCast_eq_zero_iff.mp e
  have := Nat.le_of_dvd (by omega) hd
  omega
lemma w63_poly_n33_of_h_ge_two {q h k : ℕ} [NeZero q]
    (hh2 : 2 ≤ h) (h2h : 2 * h ≤ q) :
    ((w63_pairFinset (polyGraph q h k)).filter
      (fun p => graphDegree (polyGraph q h k) p.1 = 3 ∧
        graphDegree (polyGraph q h k) p.2 = 3)).card =
      2 * (k - 1) := by
  classical
  have hq : 3 ≤ q := by omega
  have hh0 : (h : ZMod q) ≠ 0 :=
    w63_h_cast_ne_zero (by omega) (by omega)
  have hcontact : ∀ a : Sigma fun _i : Fin k => ZMod q,
      graphDegree (polyGraph q h k) a = 3 ↔
        (a.2 = (h : ZMod q) ∧ a.1.val + 1 < k) ∨
        (a.2 = 0 ∧ 0 < a.1.val) := by
    intro a
    rw [w63_poly_degree hq hh0]
    split_ifs with hc
    · simp [hc]
    · simp [hc]
  have hset : (w63_pairFinset (polyGraph q h k)).filter
        (fun p => graphDegree (polyGraph q h k) p.1 = 3 ∧
          graphDegree (polyGraph q h k) p.2 = 3) =
      w63_linkPairs k (fun _ => ZMod q) (fun _ => 0)
        (fun _ => (h : ZMod q)) := by
    ext p
    obtain ⟨a, b⟩ := p
    simp only [Finset.mem_filter, w63_mem_pairFinset, w63_mem_linkPairs]
    constructor
    · intro hp
      obtain ⟨hadj, ha3, hb3⟩ := hp
      rw [hcontact] at ha3 hb3
      rcases hadj with hadj | ⟨hne, i, hi, hcase⟩
      · exfalso
        obtain ⟨i, u, v, ha, hb, huv⟩ := hadj
        subst ha
        subst hb
        simp only [] at ha3 hb3
        have hu : u = (h : ZMod q) ∨ u = 0 := by
          rcases ha3 with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact Or.inl h1
          · exact Or.inr h1
        have hv : v = (h : ZMod q) ∨ v = 0 := by
          rcases hb3 with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact Or.inl h1
          · exact Or.inr h1
        obtain ⟨hne_uv, hadj_uv⟩ := huv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact hne_uv rfl
        · rcases hadj_uv with hcase | hcase
          · exact w63_h_cast_add_one_ne_zero hh2 h2h hcase.symm
          · have hone : (h : ZMod q) = 1 := by
              have e : (h : ZMod q) = ((h : ZMod q) - 1) + 1 := by ring
              rw [← hcase] at e
              simpa using e
            exact w63_h_cast_ne_one hh2 h2h hone
        · rcases hadj_uv with hcase | hcase
          · have hone : (h : ZMod q) = 1 := by
              simpa using hcase
            exact w63_h_cast_ne_one hh2 h2h hone
          · have hzero : (h : ZMod q) + 1 = 0 := by
              rw [hcase]
              ring
            exact w63_h_cast_add_one_ne_zero hh2 h2h hzero
        · exact hne_uv rfl
      · refine ⟨i, hi, ?_⟩
        rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl (Prod.ext ha hb)
        · exact Or.inr (Prod.ext ha hb)
    · intro hp
      obtain ⟨i, hi, hcase | hcase⟩ := hp
      · have ha : a = ⟨⟨i, by omega⟩, (h : ZMod q)⟩ :=
          congrArg Prod.fst hcase
        have hb : b = ⟨⟨i + 1, hi⟩, (0 : ZMod q)⟩ :=
          congrArg Prod.snd hcase
        subst ha
        subst hb
        refine ⟨Or.inr ⟨?_, i, hi, Or.inl ⟨rfl, rfl⟩⟩, ?_, ?_⟩
        · intro hh
          have := congrArg (fun a : Sigma fun _i : Fin k => ZMod q =>
            a.1.val) hh
          simp at this
        · rw [hcontact]
          exact Or.inl ⟨rfl, hi⟩
        · rw [hcontact]
          exact Or.inr ⟨rfl, Nat.succ_pos i⟩
      · have ha : a = ⟨⟨i + 1, hi⟩, (0 : ZMod q)⟩ :=
          congrArg Prod.fst hcase
        have hb : b = ⟨⟨i, by omega⟩, (h : ZMod q)⟩ :=
          congrArg Prod.snd hcase
        subst ha
        subst hb
        refine ⟨Or.inr ⟨?_, i, hi, Or.inr ⟨rfl, rfl⟩⟩, ?_, ?_⟩
        · intro hh
          have := congrArg (fun a : Sigma fun _i : Fin k => ZMod q =>
            a.1.val) hh
          simp at this
        · rw [hcontact]
          exact Or.inr ⟨rfl, Nat.succ_pos _⟩
        · rw [hcontact]
          exact Or.inl ⟨rfl, hi⟩
  rw [hset, w63_card_linkPairs]
theorem prove_claim_11 : claim_11 := by
  intro q h k hne hh2 h2h hk
  haveI := hne
  have hq : 3 ≤ q := by omega
  have hh0 : (h : ZMod q) ≠ 0 :=
    w63_h_cast_ne_zero (by omega) (by omega)
  rw [w63_poly_so_of_n33 hq hh0 hk (2 * (k - 1))
    (w63_poly_n33_of_h_ge_two hh2 h2h)]
  have hk' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk]
    norm_num
  push_cast [hk']
  ring
lemma w63_poly_n33_of_h_eq_one {q k : ℕ} [NeZero q] (hq : 3 ≤ q)
    (hk : 2 ≤ k) :
    ((w63_pairFinset (polyGraph q 1 k)).filter
      (fun p => graphDegree (polyGraph q 1 k) p.1 = 3 ∧
        graphDegree (polyGraph q 1 k) p.2 = 3)).card =
      2 * (k - 1) + 2 * (k - 2) := by
  classical
  have hh0 : ((1 : ℕ) : ZMod q) ≠ 0 :=
    w63_h_cast_ne_zero (by norm_num) (by omega)
  have h1cast : ((1 : ℕ) : ZMod q) = 1 := by norm_num
  have hcontact : ∀ a : Sigma fun _i : Fin k => ZMod q,
      graphDegree (polyGraph q 1 k) a = 3 ↔
        (a.2 = 1 ∧ a.1.val + 1 < k) ∨
        (a.2 = 0 ∧ 0 < a.1.val) := by
    intro a
    rw [w63_poly_degree hq hh0]
    split_ifs with hc
    · simp only [h1cast] at hc
      simp [hc]
    · simp only [h1cast] at hc
      simp [hc]
  set interior : Finset ((Sigma fun _i : Fin k => ZMod q) ×
      (Sigma fun _i : Fin k => ZMod q)) :=
    (Finset.univ.image (fun j : Fin (k - 2) =>
      ((⟨⟨j.val + 1, by have hlt := j.isLt; omega⟩, (0 : ZMod q)⟩ :
          Sigma fun _i : Fin k => ZMod q),
        (⟨⟨j.val + 1, by have hlt := j.isLt; omega⟩, (1 : ZMod q)⟩ :
          Sigma fun _i : Fin k => ZMod q)))) ∪
    (Finset.univ.image (fun j : Fin (k - 2) =>
      ((⟨⟨j.val + 1, by have hlt := j.isLt; omega⟩, (1 : ZMod q)⟩ :
          Sigma fun _i : Fin k => ZMod q),
        (⟨⟨j.val + 1, by have hlt := j.isLt; omega⟩, (0 : ZMod q)⟩ :
          Sigma fun _i : Fin k => ZMod q)))) with hinterior
  have hcard_interior : interior.card = 2 * (k - 2) := by
    rw [hinterior, Finset.card_union_of_disjoint,
      Finset.card_image_of_injOn, Finset.card_image_of_injOn,
      Finset.card_univ, Fintype.card_fin]
    · omega
    · intro i _ j _ hij
      have h1 := congrArg (fun p => p.1.1.val) hij
      simp at h1
      exact Fin.ext (by omega)
    · intro i _ j _ hij
      have h1 := congrArg (fun p => p.1.1.val) hij
      simp at h1
      exact Fin.ext (by omega)
    · refine Finset.disjoint_left.mpr ?_
      intro p hp hp'
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp hp'
      obtain ⟨i, hi⟩ := hp
      obtain ⟨j, hj⟩ := hp'
      have h2 := congrArg (fun p => p.1.2) (hi.trans hj.symm)
      simp at h2
      have h10 : (1 : ZMod q) ≠ 0 := by
        have := hh0
        rwa [h1cast] at this
      exact h10 h2.symm
  have hset : (w63_pairFinset (polyGraph q 1 k)).filter
        (fun p => graphDegree (polyGraph q 1 k) p.1 = 3 ∧
          graphDegree (polyGraph q 1 k) p.2 = 3) =
      w63_linkPairs k (fun _ => ZMod q) (fun _ => 0)
        (fun _ => ((1 : ℕ) : ZMod q)) ∪ interior := by
    ext p
    obtain ⟨a, b⟩ := p
    simp only [Finset.mem_filter, w63_mem_pairFinset, Finset.mem_union,
      w63_mem_linkPairs, hinterior, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · intro hp
      obtain ⟨hadj, ha3, hb3⟩ := hp
      rw [hcontact] at ha3 hb3
      rcases hadj with hadj | ⟨hne, i, hi, hcase⟩
      · obtain ⟨i, u, v, ha, hb, huv⟩ := hadj
        subst ha
        subst hb
        simp only [] at ha3 hb3
        have hu : u = 1 ∨ u = 0 := by
          rcases ha3 with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact Or.inl h1
          · exact Or.inr h1
        have hv : v = 1 ∨ v = 0 := by
          rcases hb3 with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact Or.inl h1
          · exact Or.inr h1
        have hi_pos : 0 < i.val := by
          rcases ha3 with ⟨h1, -⟩ | ⟨h1, h2⟩
          · rcases hb3 with ⟨h3, -⟩ | ⟨h3, h4⟩
            · exfalso
              exact huv.1 (by rw [h1, h3])
            · exact h4
          · exact h2
        have hi_lt : i.val + 1 < k := by
          rcases ha3 with ⟨h1, h2⟩ | ⟨h1, -⟩
          · exact h2
          · rcases hb3 with ⟨h3, h4⟩ | ⟨h3, -⟩
            · exact h4
            · exfalso
              exact huv.1 (by rw [h1, h3])
        right
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl huv.1
        · right
          refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
          congr 1 <;> congr 1 <;> apply Fin.ext <;> simp <;> omega
        · left
          refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
          congr 1 <;> congr 1 <;> apply Fin.ext <;> simp <;> omega
        · exact absurd rfl huv.1
      · left
        refine ⟨i, hi, ?_⟩
        rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl (Prod.ext ha hb)
        · exact Or.inr (Prod.ext ha hb)
    · intro hp
      rcases hp with ⟨i, hi, hcase | hcase⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
      · have ha : a = ⟨⟨i, by omega⟩, ((1 : ℕ) : ZMod q)⟩ :=
          congrArg Prod.fst hcase
        have hb : b = ⟨⟨i + 1, hi⟩, (0 : ZMod q)⟩ :=
          congrArg Prod.snd hcase
        subst ha
        subst hb
        refine ⟨Or.inr ⟨?_, i, hi, Or.inl ⟨rfl, rfl⟩⟩, ?_, ?_⟩
        · intro hh
          have := congrArg (fun a : Sigma fun _i : Fin k => ZMod q =>
            a.1.val) hh
          simp at this
        · rw [hcontact]
          exact Or.inl ⟨h1cast, hi⟩
        · rw [hcontact]
          exact Or.inr ⟨rfl, Nat.succ_pos i⟩
      · have ha : a = ⟨⟨i + 1, hi⟩, (0 : ZMod q)⟩ :=
          congrArg Prod.fst hcase
        have hb : b = ⟨⟨i, by omega⟩, ((1 : ℕ) : ZMod q)⟩ :=
          congrArg Prod.snd hcase
        subst ha
        subst hb
        refine ⟨Or.inr ⟨?_, i, hi, Or.inr ⟨rfl, rfl⟩⟩, ?_, ?_⟩
        · intro hh
          have := congrArg (fun a : Sigma fun _i : Fin k => ZMod q =>
            a.1.val) hh
          simp at this
        · rw [hcontact]
          exact Or.inr ⟨rfl, Nat.succ_pos _⟩
        · rw [hcontact]
          exact Or.inl ⟨h1cast, hi⟩
      · have ha : a = ⟨⟨j.val + 1, by have hlt := j.isLt; omega⟩,
            (0 : ZMod q)⟩ := congrArg Prod.fst hj.symm
        have hb : b = ⟨⟨j.val + 1, by have hlt := j.isLt; omega⟩,
            (1 : ZMod q)⟩ := congrArg Prod.snd hj.symm
        subst ha
        subst hb
        have h10 : (1 : ZMod q) ≠ 0 := by
          have := hh0
          rwa [h1cast] at this
        refine ⟨Or.inl ⟨⟨j.val + 1, by have hlt := j.isLt; omega⟩,
          (0 : ZMod q), (1 : ZMod q), rfl, rfl, ?_⟩, ?_, ?_⟩
        · refine ⟨fun hh => h10 hh.symm, Or.inl ?_⟩
          simp
        · rw [hcontact]
          exact Or.inr ⟨rfl, Nat.succ_pos _⟩
        · rw [hcontact]
          refine Or.inl ⟨rfl, ?_⟩
          show j.val + 1 + 1 < k
          have := j.isLt
          omega
      · have ha : a = ⟨⟨j.val + 1, by have hlt := j.isLt; omega⟩,
            (1 : ZMod q)⟩ := congrArg Prod.fst hj.symm
        have hb : b = ⟨⟨j.val + 1, by have hlt := j.isLt; omega⟩,
            (0 : ZMod q)⟩ := congrArg Prod.snd hj.symm
        subst ha
        subst hb
        have h10 : (1 : ZMod q) ≠ 0 := by
          have := hh0
          rwa [h1cast] at this
        refine ⟨Or.inl ⟨⟨j.val + 1, by have hlt := j.isLt; omega⟩,
          (1 : ZMod q), (0 : ZMod q), rfl, rfl, ?_⟩, ?_, ?_⟩
        · refine ⟨h10, Or.inr ?_⟩
          simp
        · rw [hcontact]
          refine Or.inl ⟨rfl, ?_⟩
          show j.val + 1 + 1 < k
          have := j.isLt
          omega
        · rw [hcontact]
          exact Or.inr ⟨rfl, Nat.succ_pos _⟩
  rw [hset, Finset.card_union_of_disjoint, w63_card_linkPairs,
    hcard_interior]
  rw [Finset.disjoint_left]
  intro p hp hp'
  rw [w63_mem_linkPairs] at hp
  obtain ⟨i, hi, hcase | hcase⟩ := hp
  · have hcomp : p.1.1.val ≠ p.2.1.val := by
      rw [hcase]
      simp
    rw [hinterior] at hp'
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hp'
    rcases hp' with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
      apply hcomp <;> rw [← hj]
  · have hcomp : p.1.1.val ≠ p.2.1.val := by
      rw [hcase]
      simp
    rw [hinterior] at hp'
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hp'
    rcases hp' with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
      apply hcomp <;> rw [← hj]
theorem prove_claim_12 : claim_12 := by
  intro q k hne hq hk
  haveI := hne
  have hh0 : ((1 : ℕ) : ZMod q) ≠ 0 :=
    w63_h_cast_ne_zero (by norm_num) (by omega)
  rw [w63_poly_so_of_n33 hq hh0 (by omega)
    (2 * (k - 1) + 2 * (k - 2)) (w63_poly_n33_of_h_eq_one hq hk)]
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub hk]
    norm_num
  push_cast [hk1, hk2]
  ring

end Sub.S9298
