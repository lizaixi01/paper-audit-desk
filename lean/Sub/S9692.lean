import Mathlib
import Audit.A8977

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9692

def aux644G : SimpleGraph (Fin 18) :=
  SimpleGraph.fromRel (fun x y : Fin 18 =>
    x.val < 3 ∨ y.val < 3 ∨ (x.val < 5 ∧ y.val < 5))

lemma aux644_adj {x y : Fin 18} :
    aux644G.Adj x y ↔ x ≠ y ∧
      (x.val < 3 ∨ y.val < 3 ∨ (x.val < 5 ∧ y.val < 5)) := by
  unfold aux644G
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · refine ⟨hne, ?_⟩
      rcases h with h | h | ⟨h1, h2⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

instance aux644_decidableAdj : DecidableRel aux644G.Adj :=
  fun x y => decidable_of_iff _ aux644_adj.symm

lemma aux644_seq {x0 x1 x2 x3 x4 : Fin 18}
    (hne : x0.val ≠ x1.val ∧ x0.val ≠ x2.val ∧ x0.val ≠ x3.val ∧
      x0.val ≠ x4.val ∧ x1.val ≠ x2.val ∧ x1.val ≠ x3.val ∧
      x1.val ≠ x4.val ∧ x2.val ≠ x3.val ∧ x2.val ≠ x4.val ∧
      x3.val ≠ x4.val)
    (h01 : aux644G.Adj x0 x1) (h12 : aux644G.Adj x1 x2)
    (h23 : aux644G.Adj x2 x3) (h34 : aux644G.Adj x3 x4) :
    (x0.val < 3 ∧ x1.val < 3) ∨ (x0.val < 3 ∧ x2.val < 3) ∨
    (x0.val < 3 ∧ x3.val < 3) ∨ (x0.val < 3 ∧ x4.val < 3) ∨
    (x1.val < 3 ∧ x2.val < 3) ∨ (x1.val < 3 ∧ x3.val < 3) ∨
    (x1.val < 3 ∧ x4.val < 3) ∨ (x2.val < 3 ∧ x3.val < 3) ∨
    (x2.val < 3 ∧ x4.val < 3) ∨ (x3.val < 3 ∧ x4.val < 3) := by
  have a01 := (aux644_adj.mp h01).2
  have a12 := (aux644_adj.mp h12).2
  have a23 := (aux644_adj.mp h23).2
  have a34 := (aux644_adj.mp h34).2
  obtain ⟨n01, n02, n03, n04, n12, n13, n14, n23, n24, n34⟩ := hne
  -- adjacent non-core vertices both lie in {3,4}
  have key : ∀ {u v : Fin 18},
      (u.val < 3 ∨ v.val < 3 ∨ (u.val < 5 ∧ v.val < 5)) →
      3 ≤ u.val → 3 ≤ v.val → u.val < 5 ∧ v.val < 5 := by
    intro u v h hu hv
    rcases h with h | h | h
    · omega
    · omega
    · exact h
  by_cases h2 : x2.val < 3
  · have hother : x0.val < 3 ∨ x1.val < 3 ∨ x3.val < 3 ∨ x4.val < 3 := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨g0, g1, g3, g4⟩ := hcon
      have f01 := key a01 g0 g1
      have f34 := key a34 g3 g4
      clear a01 a12 a23 a34
      omega
    rcases hother with h | h | h | h
    · exact Or.inr (Or.inl ⟨h, h2⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨h2, h⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨h2, h⟩))))))))
  · have hx13 : x1.val < 3 ∨ x3.val < 3 := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨g1, g3⟩ := hcon
      have f12 := key a12 g1 (by omega)
      have f23 := key a23 (by omega) g3
      clear a01 a12 a23 a34
      omega
    rcases hx13 with h1 | h3
    · by_cases h3 : x3.val < 3
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h3⟩)))))
      · have h4 : x4.val < 3 := by
          by_contra g4
          have f23 := key a23 (by omega) (by omega)
          have f34 := key a34 (by omega) (by omega)
          clear a01 a12 a23 a34
          omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨h1, h4⟩))))))
    · by_cases h1 : x1.val < 3
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h3⟩)))))
      · have h0 : x0.val < 3 := by
          by_contra g0
          have f01 := key a01 (by omega) (by omega)
          have f12 := key a12 (by omega) (by omega)
          clear a01 a12 a23 a34
          omega
        exact Or.inr (Or.inr (Or.inl ⟨h0, h3⟩))

lemma aux644_four_core {p q r s : Fin 18}
    (hp : p.val < 3) (hq : q.val < 3) (hr : r.val < 3) (hs : s.val < 3)
    (d1 : p.val ≠ q.val) (d2 : p.val ≠ r.val) (d3 : p.val ≠ s.val)
    (d4 : q.val ≠ r.val) (d5 : q.val ≠ s.val) (d6 : r.val ≠ s.val) :
    False := by
  omega

lemma aux644_connected : aux644G.Connected := by
  constructor
  · intro u v
    by_cases huv : u = v
    · subst huv
      exact SimpleGraph.Reachable.refl u
    · by_cases hu0 : u = 0
      · subst hu0
        apply SimpleGraph.Adj.reachable
        rw [aux644_adj]
        exact ⟨huv, Or.inl (by simp)⟩
      · by_cases hv0 : v = 0
        · subst hv0
          apply SimpleGraph.Adj.reachable
          rw [aux644_adj]
          exact ⟨hu0, Or.inr (Or.inl (by simp))⟩
        · have h1 : aux644G.Adj u 0 := by
            rw [aux644_adj]
            exact ⟨hu0, Or.inr (Or.inl (by simp))⟩
          have h2 : aux644G.Adj 0 v := by
            rw [aux644_adj]
            exact ⟨fun h => hv0 h.symm, Or.inl (by simp)⟩
          exact h1.reachable.trans h2.reachable

lemma aux644_degree (v : Fin 18) :
    aux644G.degree v =
      if v.val < 3 then 17 else if v.val < 5 then 4 else 3 := by
  unfold SimpleGraph.degree
  by_cases hv3 : v.val < 3
  · rw [if_pos hv3]
    have hset : aux644G.neighborFinset v = Finset.univ.erase v := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase,
        Finset.mem_univ, and_true]
      rw [aux644_adj]
      constructor
      · rintro ⟨hne, -⟩
        exact fun h => hne h.symm
      · intro hne
        exact ⟨fun h => hne h.symm, Or.inl hv3⟩
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ v)]
    simp
  · rw [if_neg hv3]
    by_cases hv5 : v.val < 5
    · rw [if_pos hv5]
      have hv : v.val = 3 ∨ v.val = 4 := by omega
      rcases hv with hv | hv
      · have hset : aux644G.neighborFinset v =
            {0, 1, 2, 4} := by
          ext y
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]
          rw [aux644_adj]
          have hy := y.isLt
          constructor
          · rintro ⟨hne, h | h | ⟨h1, h2⟩⟩ <;> omega
          · intro h
            have hyv : y.val ≠ v.val := by omega
            refine ⟨fun hh => hyv (by rw [hh]), ?_⟩
            omega
        rw [hset]
        decide
      · have hset : aux644G.neighborFinset v =
            {0, 1, 2, 3} := by
          ext y
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]
          rw [aux644_adj]
          have hy := y.isLt
          constructor
          · rintro ⟨hne, h | h | ⟨h1, h2⟩⟩ <;> omega
          · intro h
            have hyv : y.val ≠ v.val := by omega
            refine ⟨fun hh => hyv (by rw [hh]), ?_⟩
            omega
        rw [hset]
        decide
    · rw [if_neg hv5]
      have hset : aux644G.neighborFinset v = {0, 1, 2} := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        rw [aux644_adj]
        have hy := y.isLt
        constructor
        · rintro ⟨hne, h | h | ⟨h1, h2⟩⟩ <;> omega
        · intro h
          have hyv : y.val ≠ v.val := by omega
          refine ⟨fun hh => hyv (by rw [hh]), ?_⟩
          omega
      rw [hset]
      decide

lemma aux644_edge_card : aux644G.edgeFinset.card = 49 := by
  have hsum : ∑ v : Fin 18, aux644G.degree v = 98 := by
    rw [Finset.sum_congr rfl (fun v _ => aux644_degree v),
      Fin.sum_univ_eq_sum_range
        (fun i => if i < 3 then 17 else if i < 5 then 4 else 3) 18]
    decide
  have h := SimpleGraph.sum_degrees_eq_twice_card_edges aux644G
  omega

lemma aux644_not_hasSubgraph :
    ¬ Audit.A8977.HasSubgraph aux644G (Audit.A8977.forestG [5, 5]) := by
  rintro ⟨f, hf_inj, hf_adj⟩
  set a : Fin 5 → Fin 18 :=
    fun i => f ⟨⟨0, by norm_num⟩, i⟩ with hadef
  set b : Fin 5 → Fin 18 :=
    fun i => f ⟨⟨1, by norm_num⟩, i⟩ with hbdef
  have hkey_aa : ∀ i j : Fin 5,
      f ⟨⟨0, by norm_num⟩, i⟩ = f ⟨⟨0, by norm_num⟩, j⟩ → i = j := by
    intro i j h
    have h1 := hf_inj h
    have h4 := congrArg
      (fun v : Audit.A8977.forestVertex [5, 5] => v.snd.val) h1
    exact Fin.ext (by simpa using h4)
  have hkey_bb : ∀ i j : Fin 5,
      f ⟨⟨1, by norm_num⟩, i⟩ = f ⟨⟨1, by norm_num⟩, j⟩ → i = j := by
    intro i j h
    have h1 := hf_inj h
    have h4 := congrArg
      (fun v : Audit.A8977.forestVertex [5, 5] => v.snd.val) h1
    exact Fin.ext (by simpa using h4)
  have hkey_ab : ∀ i j : Fin 5,
      f ⟨⟨0, by norm_num⟩, i⟩ = f ⟨⟨1, by norm_num⟩, j⟩ → False := by
    intro i j h
    have h1 := hf_inj h
    have h2 := congrArg Sigma.fst h1
    norm_num at h2
  have hne_aa : ∀ i j : Fin 5, i ≠ j → (a i).val ≠ (a j).val := by
    intro i j hij heq
    have h : a i = a j := Fin.ext heq
    rw [hadef] at h
    simp only at h
    exact hij (hkey_aa i j h)
  have hne_bb : ∀ i j : Fin 5, i ≠ j → (b i).val ≠ (b j).val := by
    intro i j hij heq
    have h : b i = b j := Fin.ext heq
    rw [hbdef] at h
    simp only at h
    exact hij (hkey_bb i j h)
  have hne_ab : ∀ i j : Fin 5, (a i).val ≠ (b j).val := by
    intro i j heq
    have h : a i = b j := Fin.ext heq
    rw [hadef, hbdef] at h
    simp only at h
    exact hkey_ab i j h
  have d0_1 : (a 0).val ≠ (a 1).val := hne_aa 0 1 (by norm_num)
  have d0_2 : (a 0).val ≠ (a 2).val := hne_aa 0 2 (by norm_num)
  have d0_3 : (a 0).val ≠ (a 3).val := hne_aa 0 3 (by norm_num)
  have d0_4 : (a 0).val ≠ (a 4).val := hne_aa 0 4 (by norm_num)
  have d0_5 : (a 0).val ≠ (b 0).val := hne_ab 0 0
  have d0_6 : (a 0).val ≠ (b 1).val := hne_ab 0 1
  have d0_7 : (a 0).val ≠ (b 2).val := hne_ab 0 2
  have d0_8 : (a 0).val ≠ (b 3).val := hne_ab 0 3
  have d0_9 : (a 0).val ≠ (b 4).val := hne_ab 0 4
  have d1_2 : (a 1).val ≠ (a 2).val := hne_aa 1 2 (by norm_num)
  have d1_3 : (a 1).val ≠ (a 3).val := hne_aa 1 3 (by norm_num)
  have d1_4 : (a 1).val ≠ (a 4).val := hne_aa 1 4 (by norm_num)
  have d1_5 : (a 1).val ≠ (b 0).val := hne_ab 1 0
  have d1_6 : (a 1).val ≠ (b 1).val := hne_ab 1 1
  have d1_7 : (a 1).val ≠ (b 2).val := hne_ab 1 2
  have d1_8 : (a 1).val ≠ (b 3).val := hne_ab 1 3
  have d1_9 : (a 1).val ≠ (b 4).val := hne_ab 1 4
  have d2_3 : (a 2).val ≠ (a 3).val := hne_aa 2 3 (by norm_num)
  have d2_4 : (a 2).val ≠ (a 4).val := hne_aa 2 4 (by norm_num)
  have d2_5 : (a 2).val ≠ (b 0).val := hne_ab 2 0
  have d2_6 : (a 2).val ≠ (b 1).val := hne_ab 2 1
  have d2_7 : (a 2).val ≠ (b 2).val := hne_ab 2 2
  have d2_8 : (a 2).val ≠ (b 3).val := hne_ab 2 3
  have d2_9 : (a 2).val ≠ (b 4).val := hne_ab 2 4
  have d3_4 : (a 3).val ≠ (a 4).val := hne_aa 3 4 (by norm_num)
  have d3_5 : (a 3).val ≠ (b 0).val := hne_ab 3 0
  have d3_6 : (a 3).val ≠ (b 1).val := hne_ab 3 1
  have d3_7 : (a 3).val ≠ (b 2).val := hne_ab 3 2
  have d3_8 : (a 3).val ≠ (b 3).val := hne_ab 3 3
  have d3_9 : (a 3).val ≠ (b 4).val := hne_ab 3 4
  have d4_5 : (a 4).val ≠ (b 0).val := hne_ab 4 0
  have d4_6 : (a 4).val ≠ (b 1).val := hne_ab 4 1
  have d4_7 : (a 4).val ≠ (b 2).val := hne_ab 4 2
  have d4_8 : (a 4).val ≠ (b 3).val := hne_ab 4 3
  have d4_9 : (a 4).val ≠ (b 4).val := hne_ab 4 4
  have d5_6 : (b 0).val ≠ (b 1).val := hne_bb 0 1 (by norm_num)
  have d5_7 : (b 0).val ≠ (b 2).val := hne_bb 0 2 (by norm_num)
  have d5_8 : (b 0).val ≠ (b 3).val := hne_bb 0 3 (by norm_num)
  have d5_9 : (b 0).val ≠ (b 4).val := hne_bb 0 4 (by norm_num)
  have d6_7 : (b 1).val ≠ (b 2).val := hne_bb 1 2 (by norm_num)
  have d6_8 : (b 1).val ≠ (b 3).val := hne_bb 1 3 (by norm_num)
  have d6_9 : (b 1).val ≠ (b 4).val := hne_bb 1 4 (by norm_num)
  have d7_8 : (b 2).val ≠ (b 3).val := hne_bb 2 3 (by norm_num)
  have d7_9 : (b 2).val ≠ (b 4).val := hne_bb 2 4 (by norm_num)
  have d8_9 : (b 3).val ≠ (b 4).val := hne_bb 3 4 (by norm_num)
  have hadj_a : ∀ i : Fin 4, aux644G.Adj (a ⟨i.val, by omega⟩)
      (a ⟨i.val + 1, by omega⟩) := by
    intro i
    apply hf_adj
    unfold Audit.A8977.forestG Audit.A8977.forestRel
    refine ⟨?_, Or.inl ⟨rfl, rfl⟩⟩
    intro h
    have h3 := congrArg
      (fun v : Audit.A8977.forestVertex [5, 5] => v.snd.val) h
    simp only at h3
    omega
  have hadj_b : ∀ i : Fin 4, aux644G.Adj (b ⟨i.val, by omega⟩)
      (b ⟨i.val + 1, by omega⟩) := by
    intro i
    apply hf_adj
    unfold Audit.A8977.forestG Audit.A8977.forestRel
    refine ⟨?_, Or.inl ⟨rfl, rfl⟩⟩
    intro h
    have h3 := congrArg
      (fun v : Audit.A8977.forestVertex [5, 5] => v.snd.val) h
    simp only at h3
    omega
  have hA := aux644_seq (x0 := a 0) (x1 := a 1) (x2 := a 2)
    (x3 := a 3) (x4 := a 4)
    ⟨d0_1, d0_2, d0_3, d0_4, d1_2, d1_3, d1_4, d2_3, d2_4, d3_4⟩
    (hadj_a 0) (hadj_a 1) (hadj_a 2) (hadj_a 3)
  have hB := aux644_seq (x0 := b 0) (x1 := b 1) (x2 := b 2)
    (x3 := b 3) (x4 := b 4)
    ⟨d5_6, d5_7, d5_8, d5_9, d6_7, d6_8, d6_9, d7_8, d7_9, d8_9⟩
    (hadj_b 0) (hadj_b 1) (hadj_b 2) (hadj_b 3)
  rcases hA with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ |
    ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    rcases hB with ⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩ |
    ⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩ <;>
    exact aux644_four_core h h' g g' (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption)

lemma aux644_exConN_ge :
    49 ≤ Audit.A8977.exConN 18 (Audit.A8977.forestG [5, 5]) := by
  classical
  unfold Audit.A8977.exConN
  apply Nat.le_findGreatest (by decide)
  refine ⟨aux644G, aux644_connected, aux644_not_hasSubgraph, ?_⟩
  have hcard : Nat.card aux644G.edgeSet = aux644G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset]
    simp [SimpleGraph.edgeFinset]
  rw [hcard, aux644_edge_card]

theorem refute_claim_1 : ¬ Audit.A8977.claim_1 := by
  intro h
  obtain ⟨h1, h2⟩ := h 18 (by norm_num) (Fin 18)
    (SimpleGraph.pathGraph 18) (by simp)
    (SimpleGraph.pathGraph_connected 17)
  have hbracket : Audit.A8977.bracketThree 18 10 5 = 48 := by
    decide
  have heq : Audit.A8977.exConN 18 (Audit.A8977.forestG [5, 5]) =
      3 * 18 - 5 := by
    have hle : Audit.A8977.exConN 18 (Audit.A8977.forestG [5, 5]) ≤ 49 := by
      rw [hbracket] at h1
      exact le_trans h1 (by norm_num)
    have hge := aux644_exConN_ge
    omega
  obtain ⟨e, he⟩ := h2 heq
  set a : Fin 18 := e.symm (Sum.inl 0) with hadef
  have hea : e a = Sum.inl 0 := by simp [hadef]
  have hadj_all : ∀ b : Fin 18, b ≠ a →
      (SimpleGraph.pathGraph 18).Adj a b := by
    intro b hb
    rw [he a b, hea]
    cases hcase : e b with
    | inl x =>
      have hx : x ≠ 0 := by
        intro hx
        apply hb
        apply e.injective
        rw [hea, hcase, hx]
      unfold Audit.A8977.joinG Audit.A8977.completeG
      rw [SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inl ?_⟩
      · exact fun hh => hx (Sum.inl.inj hh).symm
      · exact fun hh => hx hh.symm
    | inr x =>
      unfold Audit.A8977.joinG
      rw [SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inl trivial⟩
      simp
  by_cases ha : a.val + 2 < 18
  · set b : Fin 18 := ⟨a.val + 2, ha⟩ with hbdef
    have hb : b ≠ a := by
      intro hh
      have := congrArg Fin.val hh
      simp only [hbdef] at this
      omega
    have h1 := hadj_all b hb
    rw [SimpleGraph.pathGraph_adj] at h1
    simp only [hbdef] at h1
    omega
  · have ha2 : 2 ≤ a.val := by
      have := a.isLt
      omega
    set b : Fin 18 := ⟨a.val - 2, by omega⟩ with hbdef
    have hb : b ≠ a := by
      intro hh
      have := congrArg Fin.val hh
      simp only [hbdef] at this
      omega
    have h1 := hadj_all b hb
    rw [SimpleGraph.pathGraph_adj] at h1
    simp only [hbdef] at h1
    omega

end Sub.S9692
