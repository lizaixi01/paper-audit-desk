import Mathlib
import Audit.A8661

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9311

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
lemma w63_degree_eq_zero_iff {V : Type} [Fintype V] (G : SimpleGraph V)
    (a : V) : graphDegree G a = 0 ↔ ∀ b, ¬ G.Adj a b := by
  rw [w63_degree_eq_card_filter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h b hb
    exact h b (by simp [hb])
  · intro h b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact h b hb
lemma w63_sombor_eq_zero_of_no_adj {V : Type} [Fintype V]
    (G : SimpleGraph V) (h : ∀ a b, ¬ G.Adj a b) :
    somborIndex G = 0 := by
  rw [w63_sombor_eq]
  have : w63_pairFinset G = ∅ := by
    ext p
    simp [w63_mem_pairFinset, h p.1 p.2]
  rw [this]
  simp
lemma w63_degree_complete {V : Type} [Fintype V] [DecidableEq V]
    (a : V) :
    graphDegree (SimpleGraph.completeGraph V) a = Fintype.card V - 1 := by
  rw [w63_degree_eq_card_filter]
  have h : @Finset.filter V ((SimpleGraph.completeGraph V).Adj a)
        (Classical.decPred _) Finset.univ = Finset.univ \ {a} := by
    ext b
    simp [SimpleGraph.completeGraph]
    tauto
  rw [h, Finset.card_sdiff_of_subset (by simp), Finset.card_univ, Finset.card_singleton]
lemma w63_sombor_complete_two :
    somborIndex (SimpleGraph.completeGraph (Fin 2)) = Real.sqrt 2 := by
  rw [w63_sombor_eq]
  have hdeg : ∀ a : Fin 2,
      graphDegree (SimpleGraph.completeGraph (Fin 2)) a = 1 := by
    intro a
    rw [w63_degree_complete]
    simp
  have hpairs : w63_pairFinset (SimpleGraph.completeGraph (Fin 2)) =
      {(0, 1), (1, 0)} := by
    ext p
    obtain ⟨a, b⟩ := p
    simp only [w63_mem_pairFinset, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · intro h
      have hne : a ≠ b := h
      fin_cases a <;> fin_cases b <;> simp_all
    · intro h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  rw [hpairs]
  simp [hdeg, w63_term_self]
lemma w63_sombor_complete_one :
    somborIndex (SimpleGraph.completeGraph (Fin 1)) = 0 := by
  apply w63_sombor_eq_zero_of_no_adj
  intro a b h
  exact h (Subsingleton.elim a b)
lemma w63_connected_complete {V : Type} [Nonempty V] :
    (SimpleGraph.completeGraph V).Connected := by
  constructor
  · intro a b
    by_cases h : a = b
    · subst h
      exact SimpleGraph.Reachable.refl a
    · exact SimpleGraph.Adj.reachable h
lemma w63_sombor_two_vertices {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {a b : V} (hab : a ≠ b)
    (hall : ∀ v, v = a ∨ v = b) (hadj : G.Adj a b) :
    somborIndex G = Real.sqrt 2 := by
  have hdeg_a : graphDegree G a = 1 := by
    rw [w63_degree_eq_card_filter]
    have h : @Finset.filter V (G.Adj a) (Classical.decPred _) Finset.univ =
        {b} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro hv
        rcases hall v with rfl | rfl
        · exact absurd hv (G.irrefl)
        · rfl
      · intro rfl
        exact hadj
    rw [h, Finset.card_singleton]
  have hdeg_b : graphDegree G b = 1 := by
    rw [w63_degree_eq_card_filter]
    have h : @Finset.filter V (G.Adj b) (Classical.decPred _) Finset.univ =
        {a} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro hv
        rcases hall v with rfl | rfl
        · rfl
        · exact absurd hv (G.irrefl)
      · intro rfl
        exact G.adj_symm hadj
    rw [h, Finset.card_singleton]
  rw [w63_sombor_eq]
  have hpairs : w63_pairFinset G = {(a, b), (b, a)} := by
    ext p
    simp only [w63_mem_pairFinset, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · intro h
      rcases hall p.1 with h1 | h1 <;> rcases hall p.2 with h2 | h2
      · rw [h1, h2] at h
        exact absurd h (G.irrefl)
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Prod.ext h1 h2)
      · rw [h1, h2] at h
        exact absurd h (G.irrefl)
    · intro h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact G.adj_symm hadj
  rw [hpairs]
  have hne : (a, b) ≠ (b, a) := by
    intro hh
    exact hab (Prod.ext_iff.mp hh).1
  rw [Finset.sum_pair hne, hdeg_a, hdeg_b, w63_term_self]
  simp
  ring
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
lemma w63_term_eq_two_sqrt_two {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : w63_term a b = 2 * Real.sqrt 2) : a = 2 ∧ b = 2 := by
  have h2 : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = 8 := by
    have hh : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = (2 * Real.sqrt 2) ^ 2 := by
      rw [← h]
      unfold w63_term
      rw [Real.sq_sqrt (by positivity)]
    rw [hh]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have h3 : (0 : ℝ) ≤ ((a : ℝ) - 2) ^ 2 := sq_nonneg _
  have h4 : (0 : ℝ) ≤ ((b : ℝ) - 2) ^ 2 := sq_nonneg _
  have ha2 : (a : ℝ) = 2 := by nlinarith
  have hb2 : (b : ℝ) = 2 := by nlinarith
  exact ⟨by exact_mod_cast ha2, by exact_mod_cast hb2⟩
lemma w63_eq_of_reachable_degree_zero {V : Type} [Fintype V]
    (G : SimpleGraph V) {a b : V} (hreach : G.Reachable a b)
    (hdeg : graphDegree G a = 0) : b = a := by
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => rfl
  | cons hadj _ =>
      exact absurd hadj ((w63_degree_eq_zero_iff G a).mp hdeg _)
theorem prove_claim_6 : claim_6 := by
  intro k V _ _ G x hk hconn
  classical
  have horig := w63_orig_pair_sum_ge G (circuitGraph k V G x)
    (fun a b h => Or.inl h)
  have hdeg_contact : ∀ i : ℕ, ∀ hi : i < k,
      graphDegree (circuitGraph k V G x) ⟨⟨i, hi⟩, x i⟩ =
        graphDegree (G i) (x i) + 2 := by
    intro i hi
    rw [w63_circuit_degree hk]
    simp
  have hterm_ge : ∀ a b : ℕ, 2 * Real.sqrt 2 ≤ w63_term (a + 2) (b + 2) := by
    intro a b
    have h := w63_term_mono (a := 2) (a' := a + 2) (b := 2)
      (b' := b + 2) (by omega) (by omega)
    simpa [w63_term_self] using h
  set origSum := ∑ i : Fin k, ∑ p ∈ w63_pairFinset (G i.val),
    w63_term (graphDegree (circuitGraph k V G x) ⟨i, p.1⟩)
      (graphDegree (circuitGraph k V G x) ⟨i, p.2⟩) with horigSum
  set cycleSum := (∑ i : Fin (k - 1),
      (w63_term
          (graphDegree (circuitGraph k V G x)
            ⟨⟨i.val, by have h := i.isLt; omega⟩, x i.val⟩)
          (graphDegree (circuitGraph k V G x)
            ⟨⟨i.val + 1, by have h := i.isLt; omega⟩, x (i.val + 1)⟩) +
        w63_term
          (graphDegree (circuitGraph k V G x)
            ⟨⟨i.val + 1, by have h := i.isLt; omega⟩, x (i.val + 1)⟩)
          (graphDegree (circuitGraph k V G x)
            ⟨⟨i.val, by have h := i.isLt; omega⟩, x i.val⟩))) +
    (w63_term
        (graphDegree (circuitGraph k V G x)
          ⟨⟨k - 1, by omega⟩, x (k - 1)⟩)
        (graphDegree (circuitGraph k V G x) ⟨⟨0, by omega⟩, x 0⟩) +
      w63_term
        (graphDegree (circuitGraph k V G x) ⟨⟨0, by omega⟩, x 0⟩)
        (graphDegree (circuitGraph k V G x)
          ⟨⟨k - 1, by omega⟩, x (k - 1)⟩)) with hcycleSum
  have hdecomp : somborIndex (circuitGraph k V G x) =
      (1 / 2) * (origSum + cycleSum) := by
    rw [w63_circuit_sombor_decomp hk]
  have hcycle_ge : 4 * (k : ℝ) * Real.sqrt 2 ≤ cycleSum := by
    rw [hcycleSum]
    have hsum_ge : (k - 1 : ℕ) • (4 * Real.sqrt 2) ≤
        ∑ i : Fin (k - 1),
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
                ⟨⟨i.val, by have h := i.isLt; omega⟩, x i.val⟩)) := by
      have hconst : (k - 1) • (4 * Real.sqrt 2) =
          ∑ _i : Fin (k - 1), (4 * Real.sqrt 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [hconst]
      apply Finset.sum_le_sum
      intro i _
      rw [hdeg_contact i.val (by have := i.isLt; omega),
        hdeg_contact (i.val + 1) (by have := i.isLt; omega)]
      have h1 := hterm_ge (graphDegree (G i.val) (x i.val))
        (graphDegree (G (i.val + 1)) (x (i.val + 1)))
      have h2 := hterm_ge (graphDegree (G (i.val + 1)) (x (i.val + 1)))
        (graphDegree (G i.val) (x i.val))
      linarith
    have hclose_ge : 4 * Real.sqrt 2 ≤
        w63_term
            (graphDegree (circuitGraph k V G x)
              ⟨⟨k - 1, by omega⟩, x (k - 1)⟩)
            (graphDegree (circuitGraph k V G x) ⟨⟨0, by omega⟩, x 0⟩) +
          w63_term
            (graphDegree (circuitGraph k V G x) ⟨⟨0, by omega⟩, x 0⟩)
            (graphDegree (circuitGraph k V G x)
              ⟨⟨k - 1, by omega⟩, x (k - 1)⟩) := by
      rw [hdeg_contact (k - 1) (by omega), hdeg_contact 0 (by omega)]
      have h1 := hterm_ge (graphDegree (G (k - 1)) (x (k - 1)))
        (graphDegree (G 0) (x 0))
      have h2 := hterm_ge (graphDegree (G 0) (x 0))
        (graphDegree (G (k - 1)) (x (k - 1)))
      linarith
    have hk' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [nsmul_eq_mul, hk'] at hsum_ge
    have hsqrt : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith [hsum_ge, hclose_ge, hsqrt,
      show (1 : ℝ) ≤ k by exact_mod_cast (by omega : 1 ≤ k)]
  have hmain : 2 * (k : ℝ) * Real.sqrt 2 +
        (∑ i ∈ Finset.range k, somborIndex (G i)) ≤
      somborIndex (circuitGraph k V G x) := by
    rw [hdecomp]
    linarith [horig, hcycle_ge]
  refine ⟨hmain, ?_⟩
  constructor
  · intro heq i hi v w
    rw [hdecomp] at heq
    have hcycle_eq : cycleSum = 4 * (k : ℝ) * Real.sqrt 2 := by
      linarith [horig, hcycle_ge, heq]
    have hdeg_zero : graphDegree (G i) (x i) = 0 := by
      rw [hcycleSum] at hcycle_eq
      have hsum_ge : ((k - 1 : ℕ) : ℝ) * (4 * Real.sqrt 2) ≤
          ∑ j : Fin (k - 1),
            (w63_term
                (graphDegree (circuitGraph k V G x)
                  ⟨⟨j.val, by have h := j.isLt; omega⟩, x j.val⟩)
                (graphDegree (circuitGraph k V G x)
                  ⟨⟨j.val + 1, by have h := j.isLt; omega⟩,
                    x (j.val + 1)⟩) +
              w63_term
                (graphDegree (circuitGraph k V G x)
                  ⟨⟨j.val + 1, by have h := j.isLt; omega⟩,
                    x (j.val + 1)⟩)
                (graphDegree (circuitGraph k V G x)
                  ⟨⟨j.val, by have h := j.isLt; omega⟩, x j.val⟩)) := by
        have hconst : ((k - 1 : ℕ) : ℝ) * (4 * Real.sqrt 2) =
            ∑ _j : Fin (k - 1), (4 * Real.sqrt 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        rw [hconst]
        apply Finset.sum_le_sum
        intro j _
        rw [hdeg_contact j.val (by have := j.isLt; omega),
          hdeg_contact (j.val + 1) (by have := j.isLt; omega)]
        have h1 := hterm_ge (graphDegree (G j.val) (x j.val))
          (graphDegree (G (j.val + 1)) (x (j.val + 1)))
        have h2 := hterm_ge (graphDegree (G (j.val + 1)) (x (j.val + 1)))
          (graphDegree (G j.val) (x j.val))
        linarith
      have hclose_ge : 4 * Real.sqrt 2 ≤
          w63_term
              (graphDegree (circuitGraph k V G x)
                ⟨⟨k - 1, by omega⟩, x (k - 1)⟩)
              (graphDegree (circuitGraph k V G x) ⟨⟨0, by omega⟩, x 0⟩) +
            w63_term
              (graphDegree (circuitGraph k V G x) ⟨⟨0, by omega⟩, x 0⟩)
              (graphDegree (circuitGraph k V G x)
                ⟨⟨k - 1, by omega⟩, x (k - 1)⟩) := by
        rw [hdeg_contact (k - 1) (by omega), hdeg_contact 0 (by omega)]
        have h1 := hterm_ge (graphDegree (G (k - 1)) (x (k - 1)))
          (graphDegree (G 0) (x 0))
        have h2 := hterm_ge (graphDegree (G 0) (x 0))
          (graphDegree (G (k - 1)) (x (k - 1)))
        linarith
      have hk' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      by_cases hik : i < k - 1
      · have hsum_eq : ∑ j : Fin (k - 1),
              (w63_term
                  (graphDegree (circuitGraph k V G x)
                    ⟨⟨j.val, by have h := j.isLt; omega⟩, x j.val⟩)
                  (graphDegree (circuitGraph k V G x)
                    ⟨⟨j.val + 1, by have h := j.isLt; omega⟩,
                      x (j.val + 1)⟩) +
                w63_term
                  (graphDegree (circuitGraph k V G x)
                    ⟨⟨j.val + 1, by have h := j.isLt; omega⟩,
                      x (j.val + 1)⟩)
                  (graphDegree (circuitGraph k V G x)
                    ⟨⟨j.val, by have h := j.isLt; omega⟩, x j.val⟩)) =
            ∑ _j : Fin (k - 1), (4 * Real.sqrt 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, hk']
          rw [hk'] at hsum_ge
          linarith [hcycle_eq, hsum_ge, hclose_ge]
        have hterm_eq := (Finset.sum_eq_sum_iff_of_le
          (s := (Finset.univ : Finset (Fin (k - 1))))
          (f := fun _ => 4 * Real.sqrt 2)
          (g := fun j : Fin (k - 1) =>
            w63_term
                (graphDegree (circuitGraph k V G x)
                  ⟨⟨j.val, by have h := j.isLt; omega⟩, x j.val⟩)
                (graphDegree (circuitGraph k V G x)
                  ⟨⟨j.val + 1, by have h := j.isLt; omega⟩,
                    x (j.val + 1)⟩) +
              w63_term
                (graphDegree (circuitGraph k V G x)
                  ⟨⟨j.val + 1, by have h := j.isLt; omega⟩,
                    x (j.val + 1)⟩)
                (graphDegree (circuitGraph k V G x)
                  ⟨⟨j.val, by have h := j.isLt; omega⟩, x j.val⟩))
          (by
            intro j _
            rw [hdeg_contact j.val (by have := j.isLt; omega),
              hdeg_contact (j.val + 1) (by have := j.isLt; omega)]
            have h1 := hterm_ge (graphDegree (G j.val) (x j.val))
              (graphDegree (G (j.val + 1)) (x (j.val + 1)))
            have h2 := hterm_ge
              (graphDegree (G (j.val + 1)) (x (j.val + 1)))
              (graphDegree (G j.val) (x j.val))
            linarith)).mp hsum_eq.symm ⟨i, hik⟩ (Finset.mem_univ _)
        rw [hdeg_contact i (by omega),
          hdeg_contact (i + 1) (by omega)] at hterm_eq
        have h1 := hterm_ge (graphDegree (G i) (x i))
          (graphDegree (G (i + 1)) (x (i + 1)))
        have h2 := hterm_ge (graphDegree (G (i + 1)) (x (i + 1)))
          (graphDegree (G i) (x i))
        have hterm1 : w63_term (graphDegree (G i) (x i) + 2)
            (graphDegree (G (i + 1)) (x (i + 1)) + 2) =
            2 * Real.sqrt 2 := by linarith
        have := (w63_term_eq_two_sqrt_two (by omega) (by omega)
          hterm1).1
        omega
      · have hik2 : i = k - 1 := by omega
        subst hik2
        have hclose_eq : w63_term
                (graphDegree (circuitGraph k V G x)
                  ⟨⟨k - 1, by omega⟩, x (k - 1)⟩)
                (graphDegree (circuitGraph k V G x)
                  ⟨⟨0, by omega⟩, x 0⟩) +
              w63_term
                (graphDegree (circuitGraph k V G x)
                  ⟨⟨0, by omega⟩, x 0⟩)
                (graphDegree (circuitGraph k V G x)
                  ⟨⟨k - 1, by omega⟩, x (k - 1)⟩) =
            4 * Real.sqrt 2 := by
          rw [hk'] at hsum_ge
          linarith [hcycle_eq, hsum_ge, hclose_ge]
        rw [hdeg_contact (k - 1) (by omega),
          hdeg_contact 0 (by omega)] at hclose_eq
        have h1 := hterm_ge (graphDegree (G (k - 1)) (x (k - 1)))
          (graphDegree (G 0) (x 0))
        have h2 := hterm_ge (graphDegree (G 0) (x 0))
          (graphDegree (G (k - 1)) (x (k - 1)))
        have hterm1 : w63_term (graphDegree (G (k - 1)) (x (k - 1)) + 2)
            (graphDegree (G 0) (x 0) + 2) =
            2 * Real.sqrt 2 := by linarith
        have := (w63_term_eq_two_sqrt_two (by omega) (by omega)
          hterm1).1
        omega
    have hv : v = x i :=
      w63_eq_of_reachable_degree_zero (G i)
        ((hconn i hi).preconnected (x i) v) hdeg_zero
    have hw : w = x i :=
      w63_eq_of_reachable_degree_zero (G i)
        ((hconn i hi).preconnected (x i) w) hdeg_zero
    rw [hv, hw]
  · intro hsub
    have hso_zero : ∀ i, i < k → somborIndex (G i) = 0 := by
      intro i hi
      apply w63_sombor_eq_zero_of_no_adj
      intro a b hab
      have : a = b := hsub i hi a b
      subst this
      exact (G i).irrefl hab
    have hdeg_zero : ∀ i, i < k → graphDegree (G i) (x i) = 0 := by
      intro i hi
      rw [w63_degree_eq_zero_iff]
      intro b hab
      have : x i = b := hsub i hi (x i) b
      subst this
      exact (G i).irrefl hab
    have horig_zero : origSum = 0 := by
      rw [horigSum]
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro p hp
      rw [w63_mem_pairFinset] at hp
      have hpp : p.1 = p.2 := hsub i.val i.isLt p.1 p.2
      rw [hpp] at hp
      exact absurd hp ((G i.val).irrefl)
    have hcycle_val : cycleSum = 4 * (k : ℝ) * Real.sqrt 2 := by
      rw [hcycleSum]
      have hsum_val : ∑ i : Fin (k - 1),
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
                  ⟨⟨i.val, by have h := i.isLt; omega⟩, x i.val⟩)) =
          ((k - 1 : ℕ) : ℝ) * (4 * Real.sqrt 2) := by
        conv_rhs => rw [← nsmul_eq_mul, ← Fintype.card_fin (k - 1),
          ← Finset.card_univ, ← Finset.sum_const]
        apply Finset.sum_congr rfl
        intro i _
        rw [hdeg_contact i.val (by have := i.isLt; omega),
          hdeg_contact (i.val + 1) (by have := i.isLt; omega),
          hdeg_zero i.val (by have := i.isLt; omega),
          hdeg_zero (i.val + 1) (by have := i.isLt; omega)]
        simp [w63_term_self]
        ring
      have hclose_val : w63_term
              (graphDegree (circuitGraph k V G x)
                ⟨⟨k - 1, by omega⟩, x (k - 1)⟩)
              (graphDegree (circuitGraph k V G x) ⟨⟨0, by omega⟩, x 0⟩) +
            w63_term
              (graphDegree (circuitGraph k V G x) ⟨⟨0, by omega⟩, x 0⟩)
              (graphDegree (circuitGraph k V G x)
                ⟨⟨k - 1, by omega⟩, x (k - 1)⟩) =
          4 * Real.sqrt 2 := by
        rw [hdeg_contact (k - 1) (by omega), hdeg_contact 0 (by omega),
          hdeg_zero (k - 1) (by omega), hdeg_zero 0 (by omega)]
        simp [w63_term_self]
        ring
      rw [hsum_val, hclose_val]
      have hk' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      rw [hk']
      ring
    rw [hdecomp, horig_zero, hcycle_val]
    have hsum_zero : (∑ i ∈ Finset.range k, somborIndex (G i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact hso_zero i (Finset.mem_range.mp hi)
    rw [hsum_zero]
    ring
def w63_counterV (i : ℕ) : Type :=
  Fin (if i = 0 then 2 else 1)

instance (i : ℕ) : Fintype (w63_counterV i) := by
  unfold w63_counterV
  infer_instance

instance (i : ℕ) : DecidableEq (w63_counterV i) := by
  unfold w63_counterV
  infer_instance
def w63_counterG (i : ℕ) : SimpleGraph (w63_counterV i) :=
  SimpleGraph.completeGraph (w63_counterV i)
def w63_counterX (i : ℕ) : w63_counterV i :=
  ⟨0, by
    by_cases h : i = 0 <;> simp [h]⟩

instance (i : ℕ) : Nonempty (w63_counterV i) :=
  ⟨w63_counterX i⟩
def w63_counterY (i : ℕ) : w63_counterV i :=
  if h : i = 0 then
    ⟨1, by
      rw [if_pos h]
      norm_num⟩
  else
    ⟨0, by
      rw [if_neg h]
      norm_num⟩
lemma w63_counter_connected (i : ℕ) : (w63_counterG i).Connected :=
  w63_connected_complete
lemma w63_counter_so_zero : somborIndex (w63_counterG 0) = Real.sqrt 2 :=
  w63_sombor_complete_two
lemma w63_counter_so_one : somborIndex (w63_counterG 1) = 0 :=
  w63_sombor_complete_one
def w63_counterF :
    (Sigma fun i : Fin 2 => w63_counterV i.val) → Fin 2 :=
  fun a => ⟨a.2.1, by
    have hlt := a.2.2
    by_cases h : a.1.1 = 0 <;> simp [h] at hlt <;> omega⟩
lemma w63_counter_push_adj :
    (pushGraph (disjointUnionGraph 2 w63_counterV w63_counterG)
      w63_counterF).Adj 0 1 := by
  refine ⟨by decide, ⟨⟨0, by norm_num⟩, w63_counterX 0⟩,
    ⟨⟨0, by norm_num⟩, w63_counterY 0⟩, rfl, rfl, ?_⟩
  exact ⟨⟨0, by norm_num⟩, w63_counterX 0, w63_counterY 0,
    rfl, rfl, by
      intro hh
      have hv := congrArg Fin.val hh
      simp [w63_counterX, w63_counterY] at hv⟩
lemma w63_sombor_delete_counter :
    somborIndex (deleteVertexGraph (w63_counterG 1)
      (w63_counterX 1)) = 0 := by
  apply w63_sombor_eq_zero_of_no_adj
  intro a b _
  apply a.2
  apply Fin.ext
  have h1 : a.1.val < 1 := a.1.isLt
  show a.1.val = 0
  omega
lemma w63_neighbor_sum_counter :
    ∑ u ∈ @Finset.filter (w63_counterV 1)
        ((w63_counterG 1).Adj (w63_counterX 1)) (Classical.decPred _)
        Finset.univ,
      |(graphDegree (w63_counterG 1) u : ℝ) -
        (graphDegree (w63_counterG 1) (w63_counterX 1) : ℝ)| /
        Real.sqrt 2 = 0 := by
  apply Finset.sum_eq_zero
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  have hu_eq : u = w63_counterX 1 := by
    apply Fin.ext
    have h1 : u.val < 1 := u.isLt
    show u.val = 0
    omega
  subst hu_eq
  exact absurd hu ((w63_counterG 1).irrefl)
lemma w63_counter_x_ne_y : w63_counterX 0 ≠ w63_counterY 0 := by
  intro hh
  have hv := congrArg Fin.val hh
  simp [w63_counterX, w63_counterY] at hv
lemma w63_counter_chain_two_so :
    somborIndex (chainGraph 2 w63_counterV w63_counterG
      w63_counterX w63_counterY) = Real.sqrt 2 := by
  classical
  apply w63_sombor_two_vertices _
    (a := Sum.inl ⟨0, by norm_num⟩)
    (b := Sum.inr ⟨⟨0, by norm_num⟩,
      ⟨w63_counterX 0, Or.inl rfl, Or.inr w63_counter_x_ne_y⟩⟩)
  · intro hh
    cases hh
  · intro v
    cases v with
    | inl j =>
        left
        congr 1
        apply Fin.ext
        have := j.isLt
        simp
    | inr w =>
        obtain ⟨i, u, hu⟩ := w
        fin_cases i
        · right
          have hu_ne : u ≠ w63_counterY 0 := by
            rcases hu.2 with h | h
            · norm_num at h
            · exact h
          have hu_eq : u = w63_counterX 0 := by
            apply Fin.ext
            have hlt : u.val < 2 := u.isLt
            have hne : u.val ≠ 1 := by
              intro hv
              apply hu_ne
              apply Fin.ext
              show u.val = 1
              exact hv
            show u.val = 0
            omega
          subst hu_eq
          rfl
        · exfalso
          rcases hu.1 with h | h
          · norm_num at h
          · apply h
            apply Fin.ext
            have hlt : u.val < 1 := u.isLt
            show u.val = 0
            omega
  · refine ⟨(by intro hh; cases hh),
      ⟨⟨0, by norm_num⟩, w63_counterY 0⟩,
      ⟨⟨0, by norm_num⟩, w63_counterX 0⟩, ?_, ?_, ?_⟩
    · unfold chainMap
      simp
      rfl
    · unfold chainMap
      simp [w63_counter_x_ne_y]
      rfl
    · exact ⟨⟨0, by norm_num⟩, w63_counterY 0, w63_counterX 0,
        rfl, rfl, Ne.symm w63_counter_x_ne_y⟩
lemma w63_counter_chain_one_so :
    somborIndex (chainGraph 1 w63_counterV w63_counterG
      w63_counterX w63_counterY) = Real.sqrt 2 := by
  classical
  apply w63_sombor_two_vertices _
    (a := Sum.inr ⟨⟨0, by norm_num⟩,
      ⟨w63_counterX 0, Or.inl rfl, Or.inl rfl⟩⟩)
    (b := Sum.inr ⟨⟨0, by norm_num⟩,
      ⟨w63_counterY 0, Or.inl rfl, Or.inl rfl⟩⟩)
  · intro hh
    have hv := congrArg (fun v => v) hh
    simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at hh
    exact w63_counter_x_ne_y (congrArg Subtype.val (eq_of_heq hh.2))
  · intro v
    cases v with
    | inl j =>
        exfalso
        have := j.isLt
        simp at this
    | inr w =>
        obtain ⟨i, u, hu⟩ := w
        fin_cases i
        have hlt : u.val < 2 := u.isLt
        by_cases hv : u.val = 0
        · left
          have hu_eq : u = w63_counterX 0 := by
            apply Fin.ext
            show u.val = 0
            exact hv
          subst hu_eq
          rfl
        · right
          have hu_eq : u = w63_counterY 0 := by
            apply Fin.ext
            show u.val = 1
            omega
          subst hu_eq
          rfl
  · refine ⟨?_,
      ⟨⟨0, by norm_num⟩, w63_counterX 0⟩,
      ⟨⟨0, by norm_num⟩, w63_counterY 0⟩, ?_, ?_, ?_⟩
    · intro hh
      injection hh with hh1
      have hh2 := Sigma.mk.inj_iff.mp hh1
      exact w63_counter_x_ne_y (congrArg Subtype.val (eq_of_heq hh2.2))
    · unfold chainMap
      simp only [dif_neg]
      rfl
    · unfold chainMap
      simp only [dif_neg]
      rfl
    · exact ⟨⟨0, by norm_num⟩, w63_counterX 0, w63_counterY 0,
        rfl, rfl, w63_counter_x_ne_y⟩
lemma w63_counter_bouquet_two_so :
    somborIndex (bouquetGraph 2 w63_counterV w63_counterG
      w63_counterX) = Real.sqrt 2 := by
  classical
  apply w63_sombor_two_vertices _
    (a := none)
    (b := some ⟨⟨0, by norm_num⟩,
      ⟨w63_counterY 0, Ne.symm w63_counter_x_ne_y⟩⟩)
  · intro hh
    cases hh
  · intro v
    cases v with
    | none => exact Or.inl rfl
    | some w =>
        obtain ⟨i, u, hu⟩ := w
        fin_cases i
        · right
          have hu_eq : u = w63_counterY 0 := by
            apply Fin.ext
            have hlt : u.val < 2 := u.isLt
            have hne : u.val ≠ 0 := by
              intro hv
              apply hu
              apply Fin.ext
              show u.val = 0
              exact hv
            show u.val = 1
            omega
          subst hu_eq
          rfl
        · exfalso
          apply hu
          apply Fin.ext
          have hlt : u.val < 1 := u.isLt
          show u.val = 0
          omega
  · refine ⟨(by intro hh; cases hh),
      ⟨⟨0, by norm_num⟩, w63_counterX 0⟩,
      ⟨⟨0, by norm_num⟩, w63_counterY 0⟩, ?_, ?_, ?_⟩
    · unfold bouquetMap
      simp
      rfl
    · unfold bouquetMap
      simp [Ne.symm w63_counter_x_ne_y]
      rfl
    · exact ⟨⟨0, by norm_num⟩, w63_counterX 0, w63_counterY 0,
        rfl, rfl, w63_counter_x_ne_y⟩
theorem refute_claim_8 : ¬ claim_8 := by
  intro h
  have hspec := h 2 w63_counterV w63_counterG w63_counterX
    (by norm_num) (fun i _ => w63_counter_connected i)
  have hspec' : somborIndex (bouquetGraph 2 w63_counterV
        w63_counterG w63_counterX) >
      somborIndex (w63_counterG 0) +
      somborIndex (deleteVertexGraph (w63_counterG 1)
        (w63_counterX 1)) +
      ∑ u ∈ @Finset.filter (w63_counterV 1)
          ((w63_counterG 1).Adj (w63_counterX 1)) (Classical.decPred _)
          Finset.univ,
        |(graphDegree (w63_counterG 1) u : ℝ) -
          (graphDegree (w63_counterG 1) (w63_counterX 1) : ℝ)| /
          Real.sqrt 2 := by
    simpa [Finset.sum_range_one] using hspec
  rw [w63_counter_bouquet_two_so, w63_counter_so_zero,
    w63_sombor_delete_counter, w63_neighbor_sum_counter] at hspec'
  norm_num at hspec'

end Sub.S9311
