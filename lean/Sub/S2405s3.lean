import Mathlib
import Audit.A2405
import Audit.A2405s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2405s3

private theorem list_range_map_prod (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ]
    simp [ih, Finset.prod_range_succ]

private theorem list_range_filter_length (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length =
      ((Finset.range n).filter (fun j => p j = true)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih,
      Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]
    cases h : p n <;> simp [h]

private theorem graphDegree_eq_degree (n k : ℕ) (i : Fin n) :
    Audit.A2405.graphDegree n (Audit.A2405.starEdge k) i.val =
      (Audit.A2405s3.kStarGraph n k).degree i := by
  unfold Audit.A2405.graphDegree
  rw [list_range_filter_length]
  have hdeg : (Audit.A2405s3.kStarGraph n k).degree i =
      (Finset.univ.filter (fun j : Fin n => (Audit.A2405s3.kStarGraph n k).Adj i j)).card := by
    change ((Audit.A2405s3.kStarGraph n k).neighborFinset i).card = _
    congr 1
    ext j
    simp
  rw [hdeg]
  symm
  refine Finset.card_bij (fun (j : Fin n) _ => j.val) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
    refine ⟨j.isLt, ?_⟩
    change Audit.A2405s3.kStarAdj n k i j at hj
    simp [Audit.A2405.starEdge, Audit.A2405s3.kStarAdj, Fin.ext_iff] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h
    exact Fin.ext h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    refine ⟨⟨b, hb.1⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change Audit.A2405s3.kStarAdj n k i ⟨b, hb.1⟩
    have hstar := hb.2
    simp [Audit.A2405.starEdge, Audit.A2405s3.kStarAdj, Fin.ext_iff] at hstar ⊢
    exact hstar

private theorem prod2_eq_prod_degree_pow (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hsymm : ∀ {a b : Fin n}, G.Adj a b → G.Adj b a) :
    Audit.A2405s3.prod2 n G = ∏ v : Fin n, (G.degree v) ^ (G.degree v) := by
  unfold Audit.A2405s3.prod2
  set S_lt := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2)
  let S_gt := Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1 ∧ G.Adj p.1 p.2)
  let S_all := Finset.univ.filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)
  rw [Finset.prod_mul_distrib]
  have h_swap : ∏ p ∈ S_lt, G.degree p.2 = ∏ p ∈ S_gt, G.degree p.1 := by
    refine Finset.prod_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, hsymm hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(q.2, q.1), ?_, Prod.ext rfl rfl⟩
      simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hq.1, hsymm hq.2⟩
    · intro p _
      rfl
  have h_disj : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1.1 hp2.1
  have h_union : S_lt ∪ S_gt = S_all := by
    ext p
    simp only [S_lt, S_gt, S_all, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h) <;> exact h.2
    · intro h
      rcases lt_or_gt_of_ne (G.ne_of_adj h) with hlt | hgt
      · exact Or.inl ⟨hlt, h⟩
      · exact Or.inr ⟨hgt, h⟩
  have h_all : ∏ p ∈ S_all, G.degree p.1 = ∏ u : Fin n, (G.degree u) ^ (G.degree u) := by
    dsimp [S_all]
    rw [Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl ?_
    intro u _
    have h1 : ∏ v ∈ Finset.univ.filter (fun v : Fin n => G.Adj u v), G.degree u =
        ∏ v : Fin n, if G.Adj u v then G.degree u else 1 := by
      rw [Finset.prod_filter]
    rw [← h1, Finset.prod_const]
    congr 1
    change (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = (G.neighborFinset u).card
    congr 1
    ext v
    simp
  rw [h_swap, ← Finset.prod_union h_disj, h_union, h_all]

private theorem secondZagreb_eq_prod2 (n k : ℕ) :
    Audit.A2405.secondZagreb n k = Audit.A2405s3.prod2 n (Audit.A2405s3.kStarGraph n k) := by
  rw [prod2_eq_prod_degree_pow n (Audit.A2405s3.kStarGraph n k) (fun h => ⟨Ne.symm h.1, h.2.symm⟩)]
  unfold Audit.A2405.secondZagreb
  rw [list_range_map_prod]
  symm
  refine Finset.prod_bij (fun (i : Fin n) _ => i.val) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_range.mpr i.isLt
  · intro i _ j _ h
    exact Fin.ext h
  · intro b hb
    exact ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩
  · intro i _
    dsimp only
    rw [graphDegree_eq_degree]

theorem solution : Audit.A2405.claim_3 ↔ Audit.A2405s3.claim_1 := by
  unfold Audit.A2405.claim_3 Audit.A2405s3.claim_1
  constructor
  · intro h n k _ hk hkn
    rw [← secondZagreb_eq_prod2]
    exact h k n hk hkn
  · intro h k n hk hkn
    rw [secondZagreb_eq_prod2]
    exact h n k (by omega) hk hkn

end Sub.S2405s3
