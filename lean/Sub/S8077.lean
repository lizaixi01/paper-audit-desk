import Mathlib
import Audit.A7268

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8077

open Audit.A7268

open SimpleGraph Finset

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}

private lemma graph_counts (hc : G.Connected) (hd : somborChem G)
    (hp : 0 < somborEdgeNum G) :
    somborVertCount G 1 + somborVertCount G 2 + somborVertCount G 3 +
      somborVertCount G 4 = Fintype.card V ∧
    somborVertCount G 1 + 2 * somborVertCount G 2 + 3 * somborVertCount G 3 +
      4 * somborVertCount G 4 = 2 * somborEdgeNum G := by
  classical
  let := Classical.decRel G.Adj
  have hpos (x : V) : 0 < somborDeg G x := by
    have he : G.edgeFinset.Nonempty := card_pos.mp hp
    obtain ⟨e,he⟩ := he
    revert he
    refine Sym2.inductionOn e fun u v h => ?_
    have hne := ((G.mem_edgeSet).mp (mem_edgeFinset.mp h)).ne
    rcases eq_or_ne x u with rfl|hx
    · exact (hc _ _).degree_pos_left hne
    exact (hc _ _).degree_pos_left hx
  have hsum (f : ℕ → ℕ) :
      (∑ x, f (somborDeg G x)) = somborVertCount G 1 * f 1 + somborVertCount G 2 * f 2 +
        somborVertCount G 3 * f 3 + somborVertCount G 4 * f 4 := by
    have hs (i : ℕ) : somborVertCount G i * f i =
        ∑ x, if somborDeg G x = i then f i else 0 := by
      rw [← sum_filter]
      simp [somborVertCount]
    rw [hs, hs, hs, hs, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have hl := hpos x
    have hu := hd x
    interval_cases he : somborDeg G x <;> simp
  have hs1 := hsum (fun _ => 1)
  have hs2 := hsum id
  have hg : (∑ x, somborDeg G x) = 2 * somborEdgeNum G := G.sum_degrees_eq_twice_card_edges
  simp only [id_eq] at hs2
  exact ⟨by simpa using hs1.symm, by omega⟩

theorem prove_claim_10 : Audit.A7268.claim_10 := by
  intro V f G
  constructor
  · rintro ⟨h,h1⟩
    obtain ⟨h2,h3⟩ := graph_counts h.1 h.2.1 (by rw [h.2.2]; omega)
    rw [h.2.2] at h3
    refine ⟨h, ?_⟩
    unfold somborInTable4 somborB1 somborB2 somborB3 somborB4
    have h4 : somborVertCount G 4 ≤ 1 := by omega
    by_cases hz : somborVertCount G 1 = 0
    · by_cases he : somborVertCount G 4 = 0
      · exact Or.inr (Or.inl (by omega))
      exact Or.inl (by omega)
    by_cases he : somborVertCount G 4 = 0
    · exact Or.inr (Or.inr (Or.inr (by omega)))
    exact Or.inr (Or.inr (Or.inl (by omega)))
  rintro ⟨h,ht⟩
  unfold somborInTable4 somborB1 somborB2 somborB3 somborB4 at ht
  exact ⟨h, by omega⟩

theorem prove_claim_12 : Audit.A7268.claim_12 := by
  intro V f G
  constructor
  · rintro ⟨h,h1⟩
    obtain ⟨h2,h3⟩ := graph_counts h.1 h.2.1 (by rw [h.2.2]; omega)
    rw [h.2.2] at h3
    refine ⟨h, ?_⟩
    unfold somborInTable6 somborE1 somborE2 somborE3 somborE4 somborE5 somborE6
    have h4 : somborVertCount G 4 ≤ 2 := by omega
    by_cases hz : somborVertCount G 1 = 0
    · by_cases he : somborVertCount G 4 = 0
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      by_cases he1 : somborVertCount G 4 = 1
      · exact Or.inr (Or.inl (by omega))
      exact Or.inl (by omega)
    by_cases he : somborVertCount G 4 = 0
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
    by_cases he1 : somborVertCount G 4 = 1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  rintro ⟨h,ht⟩
  unfold somborInTable6 somborE1 somborE2 somborE3 somborE4 somborE5 somborE6 at ht
  exact ⟨h, by omega⟩

private noncomputable def neigh (G : SimpleGraph V) (x : V) : Finset V := by
  let := Classical.decRel G.Adj
  exact G.neighborFinset x

private noncomputable def links (G : SimpleGraph V) : Finset (Sym2 V) := by
  let := Classical.decRel G.Adj
  exact G.edgeFinset

private lemma neigh_mem (G : SimpleGraph V) (x y : V) : y ∈ neigh G x ↔ G.Adj x y := by
  let := Classical.decRel G.Adj
  exact mem_neighborFinset _ _ _

private lemma deg_eq (G : SimpleGraph V) (x : V) : somborDeg G x = (neigh G x).card := by
  let := Classical.decRel G.Adj
  exact (G.card_neighborFinset_eq_degree x).symm

private lemma links_mem (G : SimpleGraph V) (x y : V) : s(x,y) ∈ links G ↔ G.Adj x y := by
  let := Classical.decRel G.Adj
  exact mem_edgeFinset.trans (G.mem_edgeSet)

private lemma add_deg {x y : V} (h : ¬ G.Adj x y) (hn : x ≠ y) :
    somborDeg (G ⊔ edge x y) x = somborDeg G x + 1 := by
  classical
  have he : neigh (G ⊔ edge x y) x = insert y (neigh G x) := by
    ext v
    simp only [neigh_mem, mem_insert, sup_adj, edge_adj]
    grind
  rw [deg_eq, he, card_insert_of_notMem, ← deg_eq]
  exact mt (neigh_mem _ _ _).mp h

private lemma add_deg' {x y : V} (h : ¬ G.Adj x y) (hn : x ≠ y) :
    somborDeg (G ⊔ edge x y) y = somborDeg G y + 1 := by
  rw [edge_comm]
  exact add_deg (fun he => h he.symm) hn.symm

private lemma keep_deg {x y z : V} (hx : z ≠ x) (hy : z ≠ y) :
    somborDeg (G ⊔ edge x y) z = somborDeg G z := by
  have he : neigh (G ⊔ edge x y) z = neigh G z := by
    ext v
    simp [neigh_mem, sup_adj, edge_adj, hx, hy]
  rw [deg_eq, he, ← deg_eq]

private lemma sum_degree_left (G : SimpleGraph V) (H : SimpleGraph W) (x : V) :
    somborDeg (G ⊕g H) (.inl x) = somborDeg G x := by
  rw [deg_eq,deg_eq]
  symm
  refine card_bij (fun v _ => Sum.inl v) ?_ ?_ ?_
  · exact fun _ h => (neigh_mem _ _ _).mpr (sum_adj_inl.mpr ((neigh_mem _ _ _).mp h))
  · exact fun _ _ _ _ h => Sum.inl.inj h
  rintro (y|y) hy
  · exact ⟨y, by simpa [neigh_mem] using hy,rfl⟩
  simp [neigh_mem] at hy

private lemma sum_degree_right (G : SimpleGraph V) (H : SimpleGraph W) (x : W) :
    somborDeg (G ⊕g H) (.inr x) = somborDeg H x := by
  rw [deg_eq,deg_eq]
  symm
  refine card_bij (fun v _ => Sum.inr v) ?_ ?_ ?_
  · exact fun _ h => (neigh_mem _ _ _).mpr (sum_adj_inr.mpr ((neigh_mem _ _ _).mp h))
  · exact fun _ _ _ _ h => Sum.inr.inj h
  rintro (y|y) hy
  · simp [neigh_mem] at hy
  exact ⟨y, by simpa [neigh_mem] using hy,rfl⟩

private noncomputable def cost (s : ℝ) (i j : ℕ) : ℝ :=
  Real.sqrt (((i:ℝ)-s)^2 + ((j:ℝ)-s)^2)

private lemma cost_sym (s : ℝ) (i j : ℕ) : cost s i j = cost s j i := by
  unfold cost
  rw [add_comm]

private noncomputable def charge (s : ℝ) (G : SimpleGraph V) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => cost s (somborDeg G x) (somborDeg G y),
    fun x y => cost_sym s (somborDeg G x) (somborDeg G y)⟩

private noncomputable def total (s : ℝ) (G : SimpleGraph V) :=
  ∑ e ∈ links G, charge s G e

private lemma total_zero (G : SimpleGraph V) : total 0 G = somborIndex G := by
  unfold total
  refine sum_congr rfl fun e _ => ?_
  refine Sym2.inductionOn e fun x y => ?_
  change cost 0 (somborDeg G x) (somborDeg G y) =
    Real.sqrt ((somborDeg G x : ℝ)^2 + (somborDeg G y : ℝ)^2)
  simp [cost]

private lemma total_one (G : SimpleGraph V) : total 1 G = somborRedIndex G := rfl

private noncomputable def increase (s : ℝ) (G : SimpleGraph V) (x : V) :=
  ∑ v ∈ neigh G x, (cost s (somborDeg G x+1) (somborDeg G v) -
    cost s (somborDeg G x) (somborDeg G v))

open Classical

private lemma charge_pair (s : ℝ) (G : SimpleGraph V) (x y : V) :
    charge s G s(x,y) = cost s (somborDeg G x) (somborDeg G y) := rfl

private lemma affected (s : ℝ) {x y : V} (h : ¬ G.Adj x y) (hn : x ≠ y) :
    (∑ e ∈ (links G).filter (fun e => x ∈ e),
      (charge s (G ⊔ edge x y) e - charge s G e)) = increase s G x := by
  classical
  symm
  refine sum_bij (fun v _ => s(x,v)) ?_ ?_ ?_ ?_
  · intro v hv
    exact mem_filter.mpr ⟨(links_mem _ _ _).mpr ((neigh_mem _ _ _).mp hv), by simp⟩
  · intro a _ b _ he
    exact (Sym2.eq_iff.mp he).elim (fun t => t.2) (fun t => t.2.trans t.1)
  · intro e he
    revert he
    refine Sym2.inductionOn e fun a b hab => ?_
    obtain ⟨hm,hm'⟩ := mem_filter.mp hab
    have hadj := (links_mem _ _ _).mp hm
    rcases Sym2.mem_iff.mp hm' with rfl|rfl
    · exact ⟨b,(neigh_mem _ _ _).mpr hadj,rfl⟩
    exact ⟨a,(neigh_mem _ _ _).mpr hadj.symm,Sym2.eq_swap⟩
  · intro v hv
    have hadj := (neigh_mem _ _ _).mp hv
    have hvy : v ≠ y := fun he => h (by rw [← he]; exact hadj)
    rw [charge_pair, charge_pair, add_deg h hn, keep_deg hadj.ne.symm hvy]

private lemma insertion (s : ℝ) {x y : V} (h : ¬G.Adj x y) (hn : x ≠ y) :
    total s (G ⊔ edge x y) =
      total s G + cost s (somborDeg G x + 1) (somborDeg G y + 1) +
        increase s G x + increase s G y := by
  classical
  let := Classical.decRel G.Adj
  let := Classical.decRel (G ⊔ edge x y).Adj
  let F (e : Sym2 V) := charge s (G ⊔ edge x y) e - charge s G e
  have hx : (∑ e ∈ (links G).filter (fun e => x ∈ e), F e) = increase s G x :=
    affected s h hn
  have hy : (∑ e ∈ (links G).filter (fun e => y ∈ e), F e) = increase s G y := by
    dsimp [F]
    rw [edge_comm]
    exact affected s (fun hh => h hh.symm) hn.symm
  have hs : (∑ e ∈ links G, F e) = increase s G x + increase s G y := by
    rw [← hx, ← hy, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun e he => ?_
    by_cases ha : x ∈ e
    · have hb : y ∉ e := by
        revert ha he
        refine Sym2.inductionOn e fun a b he ha hb => ?_
        have hadj := (links_mem _ _ _).mp he
        rcases Sym2.mem_iff.mp ha with rfl|rfl <;> rcases Sym2.mem_iff.mp hb with h'|h'
        all_goals first | exact hn h'.symm | exact h (h' ▸ hadj) | exact h (h' ▸ hadj.symm)
      simp [ha,hb]
    by_cases hb : y ∈ e
    · simp [ha,hb]
    rw [ite_eq_right ha, ite_eq_right hb, zero_add]
    revert ha hb
    refine Sym2.inductionOn e fun a b ha hb => ?_
    simp only [Sym2.mem_iff, not_or] at ha hb
    dsimp only [F]
    rw [charge_pair, charge_pair, keep_deg (Ne.symm ha.1) (Ne.symm hb.1),
      keep_deg (Ne.symm ha.2) (Ne.symm hb.2), sub_self]
  dsimp only [F] at hs
  rw [sum_sub_distrib] at hs
  have hl : links (G ⊔ edge x y) = insert s(x,y) (links G) := by
    ext e
    simp only [links, mem_edgeFinset, edgeSet_sup, edgeSet_edge_of_ne hn, Set.mem_union,
      Set.mem_singleton_iff, mem_insert, or_comm]
  unfold total
  rw [hl, sum_insert (mt (links_mem _ _ _).mp h), charge_pair, add_deg h hn, add_deg' h hn]
  linarith only [hs]

private lemma cost_up {s : ℝ} (hs : s ≤ 1) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (x : ℕ) : cost s i x < cost s j x := by
  have h1 : (1:ℝ) ≤ i := by exact_mod_cast hi
  have h2 : (i:ℝ) < j := by exact_mod_cast hij
  apply Real.sqrt_lt_sqrt (by positivity)
  exact add_lt_add_left (pow_lt_pow_left₀ (by linarith : (i:ℝ)-s < (j:ℝ)-s)
    (by linarith) (by decide : 2 ≠ 0)) _

private lemma cost_mono {s : ℝ} (hs : s ≤ 1) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (x : ℕ) : cost s i x ≤ cost s j x := by
  rcases hij.eq_or_lt with rfl|lt
  · exact le_rfl
  exact (cost_up hs hi lt x).le

private lemma cost_sq (s : ℝ) (i j : ℕ) :
    cost s i j ^ 2 = ((i:ℝ)-s)^2 + ((j:ℝ)-s)^2 := Real.sq_sqrt (by positivity)

private lemma gap_strict {s : ℝ} (hs : s ≤ 1) {i j x y : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hx : 1 ≤ x) (hxy : x < y) :
    cost s j y - cost s i y < cost s j x - cost s i x := by
  have hy0 := cost_up hs hi hij y
  have hx0 := cost_up hs hi hij x
  have hx1 : cost s i x < cost s i y := by rw [cost_sym, cost_sym s i]; exact cost_up hs hx hxy _
  have hx2 : cost s j x < cost s j y := by rw [cost_sym, cost_sym s j]; exact cost_up hs hx hxy _
  have ha : 0 ≤ cost s i x := Real.sqrt_nonneg _
  have hsum := add_lt_add hx1 hx2
  have hpos := mul_lt_mul_of_pos_left hsum (sub_pos.mpr hy0)
  apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ cost s i x + cost s j x)
  nlinarith only [hpos, cost_sq s i x, cost_sq s j x, cost_sq s i y, cost_sq s j y]

private lemma gap_weak {s : ℝ} (hs : s ≤ 1) {i j x y : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hx : 1 ≤ x) (hxy : x ≤ y) :
    cost s j y - cost s i y ≤ cost s j x - cost s i x := by
  rcases hxy.eq_or_lt with rfl|ht
  · exact le_rfl
  exact (gap_strict hs hi hij hx ht).le

private lemma middle_convex {s : ℝ} (hs : s = 0 ∨ s = 1) :
    cost s 2 2 - cost s 1 2 < cost s 3 2 - cost s 2 2 := by
  have h5 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hl : 2.2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  rcases hs with rfl|rfl
  · have h8 : Real.sqrt 8 < 2.84 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)]
    have h13 : 3.6 < Real.sqrt 13 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13), Real.sqrt_nonneg 13]
    norm_num [cost]
    linarith
  · have h2 : Real.sqrt 2 < 1.5 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num [cost]
    linarith

private lemma unit_increase {x y : V} (s : ℝ) (h : somborDeg G x = 1) (ha : G.Adj x y) :
    increase s G x = cost s 2 (somborDeg G y) - cost s 1 (somborDeg G y) := by
  have hx : neigh G x = {y} := by
    symm
    apply eq_of_subset_of_card_le
    · exact singleton_subset_iff.mpr ((neigh_mem _ _ _).mpr ha)
    rw [card_singleton, ← deg_eq, h]
  rw [increase,hx,sum_singleton,h]

private lemma gain_nonneg {s : ℝ} (hs : s ≤ 1) {x : V} (hx : 1 ≤ somborDeg G x) :
    0 ≤ increase s G x :=
  sum_nonneg fun _ _ => sub_nonneg.mpr (cost_mono hs hx (Nat.le_succ _) _)

private lemma moving_leaf {s : ℝ} (hs : s = 0 ∨ s = 1) {x y z u : V}
    (hxu : ¬ G.Adj u x) (hyu : ¬ G.Adj u y) (hux : u ≠ x) (huy : u ≠ y)
    (hx : 2 ≤ somborDeg G x) (hu : somborDeg G u ≤ 1) (hy : somborDeg G y = 1)
    (hz : 2 ≤ somborDeg G z) (hyz : G.Adj y z) :
    total s (G ⊔ edge u y) < total s (G ⊔ edge u x) := by
  have hs' : s ≤ 1 := by rcases hs with rfl|rfl <;> norm_num
  rw [insertion s hyu huy, insertion s hxu hux, unit_increase s hy hyz,hy,
    cost_sym s (somborDeg G u+1),cost_sym s (somborDeg G u+1)]
  have hl := gap_weak hs' (by decide : 1 ≤ 1) (by decide : 1 < 2)
    (by decide : 1 ≤ 2) hz
  have hr := gap_weak hs' (by decide : 1 ≤ 2) (by decide : 2 < 3)
    (by omega : 1 ≤ somborDeg G u+1) (by omega : somborDeg G u+1 ≤ 2)
  have hh := cost_mono hs' (by decide : 1 ≤ 3) (show 3 ≤ somborDeg G x+1 by omega)
    (somborDeg G u+1)
  have hg := gain_nonneg hs' (show 1 ≤ somborDeg G x by omega)
  norm_num only at *
  linarith [middle_convex hs]

private lemma compare_both (G H : SimpleGraph V)
    (h : ∀ s : ℝ, s = 0 ∨ s = 1 → total s H < total s G) :
    somborIndex G > somborIndex H ∧ somborRedIndex G > somborRedIndex H := by
  exact ⟨by simpa only [total_zero] using h 0 (.inl rfl),
    by simpa only [total_one] using h 1 (.inr rfl)⟩

theorem prove_claim_1 : Audit.A7268.claim_1 := by
  intro V W _ _ G P a b c d v _ _ _ _ ha hb hc hd hab hcd _
  apply compare_both
  intro s hs
  let B := G ⊕g P
  have hax : somborDeg B (.inl a) = 1 := (sum_degree_left _ _ _).trans ha
  have hdx : somborDeg B (.inl d) = 1 := (sum_degree_left _ _ _).trans hd
  have ha' : ¬ B.Adj (.inl a) (.inr v) := by simp [B]
  have hd' : ¬ B.Adj (.inl d) (.inr v) := by simp [B]
  unfold somborL21G1 somborL21G2
  rw [insertion s hd' (by simp), insertion s ha' (by simp),
    unit_increase s hdx (sum_adj_inl.mpr hcd.symm),
    unit_increase s hax (sum_adj_inl.mpr hab), hax, hdx]
  dsimp only [B]
  rw [sum_degree_left, sum_degree_left, hb]
  have hs' : s ≤ 1 := by rcases hs with rfl|rfl <;> norm_num
  have hh := gap_strict hs' (by decide : 1 ≤ 1) (by decide : 1 < 2)
    (by decide : 1 ≤ 2) (by omega : 2 < somborDeg G c)
  linarith

private lemma path_deg (k : ℕ) (i : Fin (k+1)) :
    somborDeg (pathGraph (k+1)) i =
      (if i.val=0 then 0 else 1) + (if i.val=k then 0 else 1) := by
  rw [deg_eq]
  let P := pathGraph (k+1)
  let L := (neigh P i).filter (fun j => j.val < i.val)
  let R := (neigh P i).filter (fun j => ¬j.val < i.val)
  have hL : L.card = if i.val = 0 then 0 else 1 := by
    split
    · rename_i hi
      rw [card_eq_zero]
      ext j
      simp [L,hi]
    rename_i hi
    let u : Fin (k+1) := ⟨i.val-1, by omega⟩
    apply card_eq_one.mpr
    refine ⟨u,?_⟩
    ext j
    simp only [L,P,mem_filter,neigh_mem,pathGraph_adj,mem_singleton,Fin.ext_iff,u]
    omega
  have hR : R.card = if i.val = k then 0 else 1 := by
    split
    · rename_i hi
      rw [card_eq_zero]
      apply eq_empty_of_forall_notMem
      intro j hj
      have ht := mem_filter.mp hj
      have ha := pathGraph_adj.mp ((neigh_mem _ _ _).mp ht.1)
      omega
    rename_i hi
    let u : Fin (k+1) := ⟨i.val+1, by omega⟩
    apply card_eq_one.mpr
    refine ⟨u,?_⟩
    ext j
    simp only [R,P,mem_filter,neigh_mem,pathGraph_adj,mem_singleton,Fin.ext_iff,u]
    omega
  rw [← hL, ← hR]
  exact (card_filter_add_card_filter_not (fun j : Fin (k+1) => j.val < i.val)).symm

private def hasPath (B : SimpleGraph V) {k : ℕ} (v : Fin (k+1) → V) : Prop :=
  Function.Injective v ∧
  (∀ i, somborDeg B (v i) = (if i.val = 0 then 0 else 1) + (if i.val = k then 0 else 1)) ∧
  (∀ i j, i.val + 1 = j.val → B.Adj (v i) (v j))

private lemma first_deg {k : ℕ} {v : Fin (k+1) → V} (h : hasPath G v) :
    somborDeg G (v (somborFirst k)) = if k = 0 then 0 else 1 := by
  rw [h.2.1]
  simp [somborFirst,eq_comm]

private lemma tail_info {k : ℕ} {v : Fin (k+1) → V} {x : V}
    (h : hasPath G v) (hne : ∀ i, v i ≠ x) (hn : ¬G.Adj (v (somborFirst k)) x) :
    let G' := G ⊔ edge (v (somborFirst k)) x
    somborDeg G' (v (somborLast k)) = 1 ∧
      ∃ z, G'.Adj (v (somborLast k)) z ∧
        somborDeg G' z = if k=0 then somborDeg G x + 1 else 2 := by
  dsimp only
  cases k with
  | zero =>
    have he : somborLast 0 = somborFirst 0 := rfl
    rw [he,add_deg hn (hne _),first_deg h]
    refine ⟨rfl,x,?_,add_deg' hn (hne _)⟩
    exact (sup_adj _ _ _ _).mpr (.inr ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,hne _⟩))
  | succ k =>
    let a : Fin (k+2) := ⟨k, by omega⟩
    have hf : v (somborLast (k+1)) ≠ v (somborFirst (k+1)) :=
      h.1.ne (by simp [somborLast, somborFirst])
    rw [keep_deg hf (hne _),h.2.1]
    refine ⟨by simp [somborLast],v a,?_,?_⟩
    · exact (sup_adj _ _ _ _).mpr (.inl (h.2.2 a (somborLast _) rfl).symm)
    rcases eq_or_ne k 0 with hz|hz
    · subst k
      change somborDeg _ (v (somborFirst 1)) = _
      rw [add_deg hn (hne _),first_deg h]
      rfl
    have ha : v a ≠ v (somborFirst (k+1)) := h.1.ne (by simp [a,somborFirst,hz])
    rw [keep_deg ha (hne _),h.2.1]
    simp [a,hz]

private lemma relocate_path (B : SimpleGraph V) (x y : V) (k l : ℕ)
    (hy : 1 ≤ somborDeg B y) (hx : 2 ≤ somborDeg B x ∨ x = y) :
    somborIndex (somborL24G1 B x y k l) > somborIndex (somborL24G2 B x y k l) ∧
    somborRedIndex (somborL24G1 B x y k l) > somborRedIndex (somborL24G2 B x y k l) := by
  let H := somborBase2 B k l
  let p : Fin (k+1) → somborV2 V k l := somborV2p
  let q : Fin (l+1) → somborV2 V k l := somborV2q
  let a : V → somborV2 V k l := somborV2a
  let u := p (somborFirst k)
  let v := q (somborFirst l)
  let w := q (somborLast l)
  let F := H ⊔ edge v (a y)
  have hp : hasPath H p := by
    refine ⟨fun _ _ h => Sum.inl.inj (Sum.inr.inj h),fun i => ?_,fun i j h => ?_⟩
    · unfold H p somborV2p somborBase2
      rw [sum_degree_right, sum_degree_left,path_deg]
    exact sum_adj_inr.mpr (sum_adj_inl.mpr (pathGraph_adj.mpr (.inl h)))
  have hq : hasPath H q := by
    refine ⟨fun _ _ h => Sum.inr.inj (Sum.inr.inj h),fun i => ?_,fun i j h => ?_⟩
    · unfold H q somborV2q somborBase2
      rw [sum_degree_right, sum_degree_right,path_deg]
    exact sum_adj_inr.mpr (sum_adj_inr.mpr (pathGraph_adj.mpr (.inl h)))
  have hdeg (z : V) : somborDeg H (a z) = somborDeg B z := sum_degree_left _ _ _
  have hv : ¬ H.Adj v (a y) := by simp [H,v,q,a,somborV2q,somborV2a,somborBase2]
  have hu : somborDeg F u ≤ 1 := by
    have huv : u ≠ v := by simp [u,v,p,q,somborV2p,somborV2q]
    have huy : u ≠ a y := by simp [u,p,a,somborV2p,somborV2a]
    rw [show F = H ⊔ edge v (a y) from rfl,keep_deg huv huy]
    unfold u
    rw [first_deg hp]
    split <;> omega
  have hx' : 2 ≤ somborDeg F (a x) := by
    unfold F
    rcases eq_or_ne x y with rfl|hne
    · rw [add_deg' hv (by simp [v,a,q,somborV2q,somborV2a]), hdeg]
      omega
    rw [keep_deg (by simp [a,v,q,somborV2q,somborV2a]) (by simp [a,somborV2a,hne]),hdeg]
    exact hx.resolve_right hne
  obtain ⟨hw,z,hz,hz'⟩ := tail_info (x := a y) hq
    (fun _ => by simp [q,a,somborV2q,somborV2a]) hv
  have hzz : 2 ≤ somborDeg F z := by
    rw [show somborDeg F z = _ from hz', hdeg]
    split <;> omega
  have hux : ¬ F.Adj u (a x) := by
    simp [F,H,u,v,p,q,a,somborV2p,somborV2q,somborV2a,somborBase2,edge_adj]
  have huw : ¬ F.Adj u w := by
    simp [F,H,u,v,w,p,q,a,somborV2p,somborV2q,somborV2a,somborBase2,edge_adj]
  apply compare_both
  intro s hs
  unfold somborL24G1 somborL24G2
  rw [sup_right_comm (somborBase2 B k l) (edge _ (somborV2a x)) (edge _ (somborV2a y))]
  exact moving_leaf hs hux huw (by simp [somborV2p,somborV2a])
    (by simp [somborV2p,somborV2q]) hx' hu hw hzz hz

theorem prove_claim_3 : Audit.A7268.claim_3 := by
  intro V v B x k l _ hx
  exact relocate_path B x x k l (by omega) (.inr rfl)

theorem prove_claim_4 : Audit.A7268.claim_4 := by
  intro V v B x y k l _ hx hy
  exact relocate_path B x y k l (by omega) (.inl (by omega))

private lemma keep_increase (s : ℝ) {x y z : V} (hx : z ≠ x) (hy : z ≠ y)
    (hx' : ¬G.Adj z x) (hy' : ¬G.Adj z y) :
    increase s (G ⊔ edge x y) z = increase s G z := by
  have he : neigh (G ⊔ edge x y) z = neigh G z := by
    ext v
    simp [neigh_mem,edge_adj,hx,hy]
  rw [increase, increase, he, keep_deg hx hy]
  refine sum_congr rfl fun t ht => ?_
  have hzt := (neigh_mem _ _ _).mp ht
  have htx : t ≠ x := fun hh => hx' (by rwa [← hh])
  have hty : t ≠ y := fun hh => hy' (by rwa [← hh])
  rw [keep_deg htx hty]

private lemma swap_gain {x y u z w : V} {k : ℕ}
    (hx : 2 ≤ somborDeg G x) (hy : 2 ≤ somborDeg G y)
    (hu : somborDeg G u = if k = 0 then 0 else 1)
    (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y) (hzy : z ≠ y) (huw : u ≠ w)
    (nux : ¬ G.Adj u x) (nuy : ¬ G.Adj u y) (nxy : ¬ G.Adj x y)
    (nzy : ¬ (G ⊔ edge u x).Adj z y) (nuw : ¬ (G ⊔ edge x y).Adj u w)
    (hz : somborDeg (G ⊔ edge u x) z = 1)
    (hw : somborDeg (G ⊔ edge x y) w = 1)
    (hz' : ∃ i, (G ⊔ edge u x).Adj z i ∧
      somborDeg (G ⊔ edge u x) i = if k = 0 then somborDeg G x + 1 else 2)
    (hw' : ∃ j, (G ⊔ edge x y).Adj w j ∧ 2 ≤ somborDeg (G ⊔ edge x y) j)
    {s : ℝ} (hs : s ≤ 1) :
    total s (G ⊔ edge x y ⊔ edge u w) < total s (G ⊔ edge u x ⊔ edge z y) := by
  obtain ⟨i,hi,hi'⟩ := hz'
  obtain ⟨j,hj,hj'⟩ := hw'
  have hgain := gap_weak hs (by decide : 1 ≤ 1) (by decide : 1 < 2)
    (by decide : 1 ≤ 2) hj'
  have hcross := gap_strict hs (by decide : 1 ≤ 2) (show 2 < somborDeg G x+1 by omega)
    (by decide : 1 ≤ 2) (show 2 < somborDeg G y+1 by omega)
  rw [cost_sym s (somborDeg G x+1) 2] at hcross
  have nyp : ¬G.Adj y u := fun he => nuy he.symm
  have nyx : ¬G.Adj y x := fun he => nxy he.symm
  rw [insertion s nuw huw,insertion s nzy hzy, insertion s nxy hxy, insertion s nux hux,
    keep_deg hux huy,keep_deg huy.symm hxy.symm,
    keep_increase s hux huy nux nuy, keep_increase s huy.symm hxy.symm nyp nyx,
    unit_increase s hw hj, unit_increase s hz hi, hz, hw, hi', hu]
  by_cases hk : k = 0
  · rw [ite_eq_left hk,ite_eq_left hk]
    norm_num only
    linarith only [hgain,hcross]
  rw [ite_eq_right hk,ite_eq_right hk]
  norm_num only
  linarith only [hgain,hcross]

theorem prove_claim_2 : Audit.A7268.claim_2 := by
  intro V W vF wF G K a b k l _ _ ha hb
  let B := somborBase4 G K k l
  let p : Fin (k+1) → somborV4 V W k l := somborV4p
  let q : Fin (l+1) → somborV4 V W k l := somborV4q
  let x : somborV4 V W k l := somborV4a a
  let y : somborV4 V W k l := somborV4g b
  let u := p (somborFirst k)
  let v := q (somborFirst l)
  let z := p (somborLast k)
  let w := q (somborLast l)
  let H := B ⊔ edge v x
  have hpx (i) : p i ≠ x := by simp [p,x,somborV4a,somborV4p]
  have hpy (i) : p i ≠ y := by simp [p,y,somborV4g,somborV4p]
  have hqx (i) : q i ≠ x := by simp [q,x,somborV4a,somborV4q]
  have hqy (i) : q i ≠ y := by simp [q,y,somborV4g,somborV4q]
  have hpq (i j) : p i ≠ q j := by simp [p,q,somborV4p,somborV4q]
  have hxy : x ≠ y := by simp [x,y,somborV4a,somborV4g]
  have npx (i) : ¬ B.Adj (p i) x := by
    simp [p,x,B,somborV4p,somborV4a,somborBase4]
  have npy (i) : ¬ B.Adj (p i) y := by
    simp [p,y,B,somborV4p,somborV4g,somborBase4]
  have nqx (i) : ¬ B.Adj (q i) x := by
    simp [q,x,B,somborV4q,somborV4a,somborBase4]
  have nxy : ¬ B.Adj x y := by simp [B,x,y,somborBase4,somborV4a,somborV4g]
  have nuw : ¬ B.Adj u w := by simp [B,u,w,p,q,somborBase4,somborV4p,somborV4q]
  have hx : somborDeg B x = somborDeg G a := sum_degree_left _ _ _
  have hy : somborDeg B y = somborDeg K b := by
    unfold B somborBase4 y somborV4g
    rw [sum_degree_right,sum_degree_left]
  have hx' : 2 ≤ somborDeg H x := by
    unfold H v
    rw [add_deg' (nqx _) (hqx _),hx]
    omega
  have hy' : 2 ≤ somborDeg H y := by
    unfold H v
    rw [keep_deg (hqy _).symm hxy.symm,hy]
    omega
  have nux' : ¬ H.Adj u x := by
    simp [H,u,v,npx,edge_adj,hpq,hpx]
  have nuy' : ¬ H.Adj u y := by
    simp [H,u,v,npy,edge_adj,hpq,hpx]
  have nxy' : ¬ H.Adj x y := by
    simp [H,v,nxy,edge_adj,Ne.symm (hqx _), Ne.symm (hqy _)]
  have nzy' : ¬ (H ⊔ edge u x).Adj z y := by
    simp [H,u,v,z,edge_adj,npy,hpq,hpx,hxy.symm]
  have nuw' : ¬ (H ⊔ edge x y).Adj u w := by
    have n1 : u ≠ v := hpq _ _
    have n2 : u ≠ x := hpx _
    have n3 : u ≠ y := hpy _
    simp [H,edge_adj,nuw,n1,n2,n3]
  have hp : hasPath H p := by
    refine ⟨fun _ _ he => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj he)),fun i => ?_,fun i j he => ?_⟩
    · unfold H v
      rw [keep_deg (hpq _ _) (hpx _)]
      unfold B p somborBase4 somborV4p
      rw [sum_degree_right,sum_degree_right,sum_degree_left,path_deg]
    exact (sup_adj _ _ _ _).mpr (.inl (sum_adj_inr.mpr
      (sum_adj_inr.mpr (sum_adj_inl.mpr (pathGraph_adj.mpr (.inl he))))))
  have hq : hasPath (B ⊔ edge x y) q := by
    refine ⟨fun _ _ he => Sum.inr.inj (Sum.inr.inj (Sum.inr.inj he)),fun i => ?_,fun i j he => ?_⟩
    · rw [keep_deg (hqx _) (hqy _)]
      unfold B q somborBase4 somborV4q
      rw [sum_degree_right,sum_degree_right,sum_degree_right,path_deg]
    exact (sup_adj _ _ _ _).mpr (.inl (sum_adj_inr.mpr
      (sum_adj_inr.mpr (sum_adj_inr.mpr (pathGraph_adj.mpr (.inl he))))))
  have hnv : ¬ (B ⊔ edge x y).Adj v x := by
    simp [v,nqx,edge_adj,hqx,hqy]
  obtain ⟨hz,hz'⟩ := tail_info hp hpx nux'
  have hw := tail_info hq hqx hnv
  dsimp only at hw
  rw [sup_right_comm B (edge x y)] at hw
  obtain ⟨hw1,j,hj,hj'⟩ := hw
  have hj2 : 2 ≤ somborDeg (H ⊔ edge x y) j := by
    rw [show somborDeg (H ⊔ edge x y) j = _ from hj',add_deg nxy hxy,hx]
    split <;> omega
  apply compare_both
  intro s hs
  have hs' : s ≤ 1 := by rcases hs with rfl|rfl <;> norm_num
  change total s (H ⊔ edge x y ⊔ edge u w) <
    total s (B ⊔ edge u x ⊔ edge v x ⊔ edge z y)
  rw [sup_right_comm B (edge u x)]
  exact swap_gain hx' hy' (first_deg hp) (hpx _) (hpy _) hxy (hpy _) (hpq _ _)
    nux' nuy' nxy' nzy' nuw' hz hw1 hz' ⟨j,hj,hj2⟩ hs'

end Sub.S8077
