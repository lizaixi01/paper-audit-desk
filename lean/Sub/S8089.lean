import Mathlib
import Audit.A7268

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8089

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


private noncomputable def cost (s : ℝ) (i j : ℕ) : ℝ :=
  Real.sqrt (((i:ℝ)-s)^2 + ((j:ℝ)-s)^2)

private lemma cost_sym (s : ℝ) (i j : ℕ) : cost s i j = cost s j i := by
  unfold cost
  rw [add_comm]


private lemma cost_up {s : ℝ} (hs : s ≤ 1) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (x : ℕ) : cost s i x < cost s j x := by
  have h1 : (1:ℝ) ≤ i := by exact_mod_cast hi
  have h2 : (i:ℝ) < j := by exact_mod_cast hij
  apply Real.sqrt_lt_sqrt (by positivity)
  exact add_lt_add_left (pow_lt_pow_left₀ (by linarith : (i:ℝ)-s < (j:ℝ)-s)
    (by linarith) (by decide : 2 ≠ 0)) _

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

open Classical

private abbrev Weight := {f : ℕ → ℕ → ℝ // ∀ x y, f x y = f y x}

private noncomputable def paid (G : SimpleGraph V) (f : Weight) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => f.val (somborDeg G x) (somborDeg G y), fun _ _ => f.property _ _⟩

private lemma paid_edge (G : SimpleGraph V) (f : Weight) (x y) :
    paid G f s(x,y) = f.val (somborDeg G x) (somborDeg G y) := rfl

private noncomputable def tally (G : SimpleGraph V) (f : Weight) :=
  ∑ e ∈ links G, paid G f e

private noncomputable def marker (a b : ℕ) : Weight :=
  ⟨fun i j => if ({i,j}:Finset ℕ) = {a,b} then 1 else 0, by
    intro x y
    dsimp
    rw [Finset.pair_comm]⟩

private lemma marked (G : SimpleGraph V) (a b : ℕ) :
    tally G (marker a b) = (somborEdgeMult G a b : ℝ) := by
  let := Classical.decRel G.Adj
  unfold somborEdgeMult
  have hcard (F : Finset (Sym2 V)) : (F.card:ℝ) = ∑ _ ∈ F, (1:ℝ) := by simp
  rw [hcard, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  refine Sym2.inductionOn e fun i j => ?_
  rw [paid_edge]
  change (if ({somborDeg G i,somborDeg G j}:Finset ℕ) = {a,b} then (1:ℝ) else 0) =
    if (if ({somborDeg G i,somborDeg G j}:Finset ℕ) = {a,b} then (1:ℕ) else 0) = 1 then 1 else 0
  split <;> simp

private noncomputable def fee (s : ℝ) : Weight := ⟨cost s, cost_sym s⟩

private lemma fee_zero (G : SimpleGraph V) : tally G (fee 0) = somborIndex G := by
  unfold tally
  refine sum_congr rfl fun e _ => ?_
  refine Sym2.inductionOn e fun x y => ?_
  change cost 0 (somborDeg G x) (somborDeg G y) =
    Real.sqrt ((somborDeg G x : ℝ)^2 + (somborDeg G y : ℝ)^2)
  simp [cost]

private lemma fee_one (G : SimpleGraph V) : tally G (fee 1) = somborRedIndex G := rfl

private noncomputable def atEnds (f : ℕ → ℝ) : Weight :=
  ⟨fun i j => f i + f j, fun _ _ => add_comm _ _⟩

private lemma tally_ends (G : SimpleGraph V) (f : ℕ → ℝ) :
    tally G (atEnds f) = ∑ x, (somborDeg G x : ℝ) * f (somborDeg G x) := by
  let := Classical.decRel G.Adj
  have ht (x : V) : (somborDeg G x : ℝ) * f (somborDeg G x) =
      ∑ e ∈ links G, if x ∈ e then f (somborDeg G x) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hh : ((links G).filter (fun e => x ∈ e)).card = somborDeg G x := by
      change (G.edgeFinset.filter (fun e => x ∈ e)).card = G.degree x
      rw [← incidenceFinset_eq_filter,card_incidenceFinset_eq_degree]
    rw [hh]
  simp_rw [ht]
  rw [sum_comm (f := fun x e => if x ∈ e then f (somborDeg G x) else 0)]
  refine sum_congr rfl fun e he => ?_
  revert he
  refine Sym2.inductionOn e fun x y hxy => ?_
  have hn := ((links_mem _ _ _).mp hxy).ne
  rw [paid_edge, ← sum_filter]
  have hh : univ.filter (fun u => u ∈ s(x,y)) = ({x,y} : Finset V) := by
    ext i; simp [Sym2.mem_iff]
  rw [hh, sum_pair hn]
  rfl

private lemma tree_edges (h : G.IsTree) : somborEdgeNum G + 1 = Fintype.card V := by
  let := Classical.decRel G.Adj
  exact h.card_edgeFinset

private lemma tree_counts (h : somborCT G) (hn : 3 ≤ Fintype.card V) :
    somborVertCount G 1 = 2 + somborVertCount G 3 + 2*somborVertCount G 4 ∧
    somborVertCount G 1 + somborVertCount G 2 + somborVertCount G 3 +
      somborVertCount G 4 = Fintype.card V := by
  have he := tree_edges h.1
  obtain ⟨h1,h2⟩ := graph_counts h.1.connected h.2 (by omega)
  exact ⟨by omega,h1⟩

private lemma tree_pos (h : somborCT G) (hn : 3 ≤ Fintype.card V) (x : V) :
    0 < somborDeg G x := by
  let := Classical.decRel G.Adj
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨y,hy⟩ := exists_ne x
  exact (h.1.connected _ _).degree_pos_left hy.symm

private lemma degree_sum (h : somborCT G) (hn : 3 ≤ Fintype.card V) (f : ℕ → ℝ) :
    tally G (atEnds f) =
      (somborVertCount G 1:ℝ) * f 1 + 2 * (somborVertCount G 2:ℝ) * f 2 +
      3 * (somborVertCount G 3:ℝ) * f 3 + 4 * (somborVertCount G 4:ℝ) * f 4 := by
  have hs (i : ℕ) : (i:ℝ) * (somborVertCount G i:ℝ) * f i =
      ∑ x, if somborDeg G x = i then (i:ℝ)*f i else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,somborVertCount]
    ring
  rw [tally_ends]
  convert_to _ = (↑(1:ℕ):ℝ)*(somborVertCount G 1:ℝ)*f 1 +
    (↑(2:ℕ):ℝ)*(somborVertCount G 2:ℝ)*f 2 +
    (↑(3:ℕ):ℝ)*(somborVertCount G 3:ℝ)*f 3 +
    (↑(4:ℕ):ℝ)*(somborVertCount G 4:ℝ)*f 4 using 1
  · norm_num
  rw [hs, hs, hs, hs, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hp := tree_pos h hn x
  have hu := h.2 x
  interval_cases he : somborDeg G x <;> norm_num

private lemma leaf_unique {x y z : V} (hx : somborDeg G x = 1) (hy : G.Adj x y)
    (hz : G.Adj x z) : z = y := by
  have ht : neigh G x = {y} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr ((neigh_mem _ _ _).mpr hy))
    rw [card_singleton,←deg_eq,hx]
  exact mem_singleton.mp (ht ▸ (neigh_mem _ _ _).mpr hz)

private lemma no_leaf_pair (h : somborCT G) (hn : 3 ≤ Fintype.card V) (x y : V)
    (hxy : G.Adj x y) : ¬(somborDeg G x = 1 ∧ somborDeg G y = 1) := by
  rintro ⟨hx,hy⟩
  have hall : (univ : Finset V) ⊆ {x,y} := by
    intro z _
    have hh := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (h.1.connected x z)
    induction hh with
    | refl => simp
    | tail _ hstep ih =>
      simp only [mem_insert,mem_singleton] at ih ⊢
      rcases ih (mem_univ _) with rfl|rfl
      · exact Or.inr (leaf_unique hx hxy hstep)
      exact Or.inl (leaf_unique hy hxy.symm hstep)
  have ht := card_le_card hall
  rw [card_univ,card_pair hxy.ne] at ht
  omega

private lemma avoid_degree {k : ℕ} (h : somborVertCount G k = 0) (x : V) :
    somborDeg G x ≠ k := by
  intro he
  have hp : 0 < somborVertCount G k := card_pos.mpr
    ⟨x,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  omega

private lemma unique_degree {k : ℕ} (h : somborVertCount G k = 1) (x y : V) (hxy : G.Adj x y) :
    ¬ (somborDeg G x = k ∧ somborDeg G y = k) := by
  rintro ⟨hx,hy⟩
  unfold somborVertCount at h
  obtain ⟨z,hz⟩ := card_eq_one.mp h
  have h1 : x = z := mem_singleton.mp (hz ▸ mem_filter.mpr ⟨mem_univ _,hx⟩)
  have h2 : y = z := mem_singleton.mp (hz ▸ mem_filter.mpr ⟨mem_univ _,hy⟩)
  exact hxy.ne (h1.trans h2.symm)

private def residue (f : Weight) (i j : ℕ) : ℝ :=
  f.val i j + f.val 2 2 - f.val i 2 - f.val j 2

private lemma fees_local (f : Weight) {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hi' : i ≤ 4) (hj' : j ≤ 4) (h1 : ¬(i=1 ∧ j=1)) (h4 : ¬(i=4 ∧ j=4))
    (h34 : (i ≠ 3 ∧ j ≠ 3) ∨ (i ≠ 4 ∧ j ≠ 4)) :
    f.val i j = f.val i 2 + f.val j 2 - f.val 2 2 +
      (marker 1 3).val i j * residue f 1 3 +
      (marker 1 4).val i j * residue f 1 4 +
      (marker 3 3).val i j * residue f 3 3 := by
  interval_cases i <;> interval_cases j <;> try omega
  all_goals simp (config := {decide := true}) [marker,residue]
  all_goals linarith [f.property 2 1,f.property 2 3,f.property 2 4,f.property 3 1,f.property 4 1]

private lemma fees_exact (h : somborCT G) (hn : 3 ≤ Fintype.card V)
    (hl : (somborVertCount G 3 = 0 ∧ somborVertCount G 4 = 1) ∨ somborVertCount G 4 = 0)
    (f : Weight) :
    tally G f =
      (somborVertCount G 1:ℝ) * f.val 1 2 + 2 * (somborVertCount G 2:ℝ) * f.val 2 2 +
      3 * (somborVertCount G 3:ℝ) * f.val 3 2 + 4 * (somborVertCount G 4:ℝ) * f.val 4 2 -
      somborEdgeNum G * f.val 2 2 + somborEdgeMult G 1 3 * residue f 1 3 +
      somborEdgeMult G 1 4 * residue f 1 4 + somborEdgeMult G 3 3 * residue f 3 3 := by
  have hcount : (somborEdgeNum G : ℝ) * f.val 2 2 = ∑ _ ∈ links G, f.val 2 2 := by
    simp [links,somborEdgeNum]
  have he := degree_sum h hn (fun j => f.val j 2)
  rw [← he, hcount, ← marked, ← marked, ← marked]
  unfold tally
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← sum_sub_distrib,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e hm => ?_
  revert hm
  refine Sym2.inductionOn e fun x y hxy => ?_
  have hg := (links_mem _ _ _).mp hxy
  refine fees_local f (tree_pos h hn x) (tree_pos h hn y) (h.2 x) (h.2 y)
    (no_leaf_pair h hn x y hg) ?_ ?_
  · rcases hl with ht|ht
    · exact unique_degree ht.2 x y hg
    exact fun hh => avoid_degree ht x hh.1
  · rcases hl with ht|ht
    · exact .inl ⟨avoid_degree ht.1 x, avoid_degree ht.1 y⟩
    exact .inr ⟨avoid_degree ht x, avoid_degree ht y⟩

private noncomputable def ofType (G : SimpleGraph V) (a b : ℕ) : Finset (Sym2 V) :=
  (links G).filter fun e => Sym2.lift ⟨fun x y =>
    if ({somborDeg G x, somborDeg G y}:Finset ℕ) = {a,b} then 1 else 0, by
      intro x y; simp only; rw [pair_comm]⟩ e = (1:ℕ)

private lemma type_pair (G : SimpleGraph V) (a b : ℕ) (x y : V) :
    s(x,y) ∈ ofType G a b ↔ G.Adj x y ∧
      ({somborDeg G x,somborDeg G y} : Finset ℕ) = {a,b} := by
  rw [ofType,mem_filter,links_mem, Sym2.lift_mk]
  dsimp only
  split <;> simp_all

private lemma no_count {b : ℕ} (hb : somborVertCount G b = 0) (a : ℕ) :
    somborEdgeMult G a b = 0 := by
  change (ofType G a b).card = 0
  rw [card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro e
  refine Sym2.inductionOn e fun x y he => ?_
  have h := (type_pair _ _ _ _ _).mp he
  have hh : b ∈ ({somborDeg G x,somborDeg G y}:Finset ℕ) := by rw [h.2]; simp
  simp [Ne.symm (avoid_degree hb x),Ne.symm (avoid_degree hb y)] at hh

private lemma triple_bound (h : somborCT G) (h3 : somborVertCount G 3 = 3) :
    somborEdgeMult G 3 3 ≤ 2 := by
  let D := univ.filter (fun x => somborDeg G x = 3)
  let W := ↥(D : Set V)
  let H := G.induce (D : Set V)
  have hw : Fintype.card W = 3 := by
    change Fintype.card ↥(D : Set V) = 3
    simpa [D, somborVertCount] using h3
  have ha : H.IsAcyclic := h.1.isAcyclic.comap
    (show H →g G from ⟨Subtype.val,fun hxy => hxy⟩) Subtype.val_injective
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have hH := ha.ncard_edgeSet_add_one_le_card
  change H.edgeSet.ncard + 1 ≤ Nat.card W at hH
  let := Classical.decRel H.Adj
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← edgeFinset_card,
    Nat.card_eq_fintype_card,hw] at hH
  have hsub : ofType G 3 3 ⊆ H.edgeFinset.image (Sym2.map Subtype.val) := by
    intro e
    refine Sym2.inductionOn e fun x y he => ?_
    obtain ⟨hadj,heq⟩ := (type_pair _ _ _ _ _).mp he
    have hx : somborDeg G x = 3 := by
      have : somborDeg G x ∈ ({3,3}:Finset ℕ) := heq ▸ mem_insert_self _ _
      simpa using this
    have hy : somborDeg G y = 3 := by
      have : somborDeg G y ∈ ({3,3}:Finset ℕ) := by rw [← heq]; simp
      simpa using this
    let a : W := ⟨x, mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    let b : W := ⟨y, mem_filter.mpr ⟨mem_univ _,hy⟩⟩
    exact mem_image.mpr ⟨s(a,b), mem_edgeFinset.mpr ((H.mem_edgeSet).mpr hadj), rfl⟩
  change (ofType G 3 3).card ≤ 2
  exact (card_le_card hsub).trans (card_image_le.trans (by omega))

private noncomputable def phiValue (n : ℕ) (f : Weight) :=
  4 * f.val 1 2 + 4 * f.val 4 2 + ((n:ℝ)-9) * f.val 2 2

private noncomputable def omegaValue (n : ℕ) (f : Weight) :=
  5 * f.val 1 2 + 5 * f.val 3 2 + 2 * f.val 3 3 + ((n:ℝ)-13) * f.val 2 2

private lemma phi_formula (h : somborCT G) (hn : 9 ≤ Fintype.card V)
    (h3 : somborVertCount G 3 = 0) (h4 : somborVertCount G 4 = 1) (f : Weight) :
    tally G f = phiValue (Fintype.card V) f + somborEdgeMult G 1 4 * residue f 1 4 := by
  have he := tree_edges h.1
  obtain ⟨ha,hb⟩ := tree_counts h (by omega)
  rw [fees_exact h (by omega) (.inl ⟨h3,h4⟩), no_count h3 1, no_count h3 3, h3,h4,
    show somborVertCount G 1 = 4 by omega, show somborVertCount G 2 = Fintype.card V-5 by omega,
    show somborEdgeNum G = Fintype.card V - 1 by omega,
    Nat.cast_sub (show 5 ≤ Fintype.card V by omega), Nat.cast_sub (show 1 ≤ Fintype.card V by omega)]
  unfold phiValue
  push_cast
  ring

private lemma omega_formula (h : somborCT G) (hn : 13 ≤ Fintype.card V)
    (h3 : somborVertCount G 3 = 3) (h4 : somborVertCount G 4 = 0) (f : Weight) :
    tally G f = omegaValue (Fintype.card V) f + somborEdgeMult G 1 3 * residue f 1 3 -
      (2 - (somborEdgeMult G 3 3:ℝ)) * residue f 3 3 := by
  have he := tree_edges h.1
  obtain ⟨ha,hb⟩ := tree_counts h (by omega)
  rw [fees_exact h (by omega) (.inr h4), no_count h4 1,h3,h4,
    show somborVertCount G 1 = 5 by omega, show somborVertCount G 2 = Fintype.card V-8 by omega,
    show somborEdgeNum G = Fintype.card V - 1 by omega,
    Nat.cast_sub (show 8 ≤ Fintype.card V by omega), Nat.cast_sub (show 1 ≤ Fintype.card V by omega)]
  unfold omegaValue residue
  push_cast
  ring

private lemma phi_at (h : somborCT G) (hn : 9 ≤ Fintype.card V)
    (h3 : somborVertCount G 3 = 0) (h4 : somborVertCount G 4 = 1)
    (he : somborEdgeMult G 1 4 = 0) : somborPhi G := by
  obtain ⟨ha,hb⟩ := tree_counts h (by omega)
  have hh (i j : ℕ) : (somborEdgeMult G i j:ℝ) = phiValue (Fintype.card V) (marker i j) := by
    rw [← marked,phi_formula h hn h3 h4,he,Nat.cast_zero,zero_mul,add_zero]
  refine ⟨h,h4,by omega,by omega,?_,?_,he,?_⟩
  · have hx := hh 1 2
    norm_num (config := {decide := true}) [phiValue, marker] at hx
    exact_mod_cast hx
  · have hx := hh 2 4
    norm_num (config := {decide := true}) [phiValue, marker] at hx
    exact_mod_cast hx
  have hx := hh 2 2
  norm_num (config := {decide := true}) [phiValue, marker] at hx
  exact_mod_cast (show (somborEdgeMult G 2 2:ℝ) = ↑(Fintype.card V - 9)
    by rw [Nat.cast_sub hn]; norm_num; exact hx)

private lemma omega_at (h : somborCT G) (hn : 13 ≤ Fintype.card V)
    (h3 : somborVertCount G 3 = 3) (h4 : somborVertCount G 4 = 0)
    (he : somborEdgeMult G 1 3 = 0) (he' : somborEdgeMult G 3 3 = 2) : somborOmega G := by
  obtain ⟨ha,hb⟩ := tree_counts h (by omega)
  have hh (i j : ℕ) : (somborEdgeMult G i j:ℝ) = omegaValue (Fintype.card V) (marker i j) := by
    rw [← marked,omega_formula h hn h3 h4,he,he']
    norm_num
  refine ⟨h,h3,by omega,by omega,?_,?_,he,he',?_⟩
  · have hx := hh 1 2
    norm_num (config := {decide := true}) [omegaValue,marker] at hx
    exact_mod_cast hx
  · have hx := hh 2 3
    norm_num (config := {decide := true}) [omegaValue,marker] at hx
    exact_mod_cast hx
  have hx := hh 2 2
  norm_num (config := {decide := true}) [omegaValue, marker] at hx
  exact_mod_cast (show (somborEdgeMult G 2 2:ℝ) = ↑(Fintype.card V - 13)
    by rw [Nat.cast_sub hn]; norm_num; exact hx)

private lemma phi_low (h : somborCT G) (hn : 9 ≤ Fintype.card V)
    (h3 : somborVertCount G 3 = 0) (h4 : somborVertCount G 4 = 1)
    (hg : ¬somborPhi G) (s : ℝ) (hs : s ≤ 1) :
    phiValue (Fintype.card V) (fee s) < tally G (fee s) := by
  have hp : 0 < somborEdgeMult G 1 4 := Nat.pos_of_ne_zero (mt (phi_at h hn h3 h4) hg)
  rw [phi_formula h hn h3 h4]
  apply lt_add_of_pos_right
  apply mul_pos (by exact_mod_cast hp)
  change 0 < cost s 1 4 + cost s 2 2 - cost s 1 2 - cost s 4 2
  rw [cost_sym s 4]
  linarith [gap_strict hs (by decide : 1 ≤ 1) (by decide : 1 < 2)
    (by decide : 1 ≤ 2) (by decide : 2 < 4)]

private lemma omega_low (h : somborCT G) (hn : 13 ≤ Fintype.card V)
    (h3 : somborVertCount G 3 = 3) (h4 : somborVertCount G 4 = 0)
    (hg : ¬somborOmega G) (s : ℝ) (hs : s ≤ 1) :
    omegaValue (Fintype.card V) (fee s) < tally G (fee s) := by
  have hle : (somborEdgeMult G 3 3:ℝ) ≤ 2 := by exact_mod_cast triple_bound h h3
  have hr : 0 < residue (fee s) 1 3 := by
    change 0 < cost s 1 3 + cost s 2 2 - cost s 1 2 - cost s 3 2
    rw [cost_sym s 3]
    linarith [gap_strict hs (by decide : 1 ≤ 1) (by decide : 1 < 2)
      (by decide : 1 ≤ 2) (by decide : 2 < 3)]
  have hr' : residue (fee s) 3 3 < 0 := by
    change cost s 3 3 + cost s 2 2 - cost s 3 2 - cost s 3 2 < 0
    linarith [cost_sym s 2 3, gap_strict hs (by decide : 1 ≤ 2) (by decide : 2 < 3)
      (by decide : 1 ≤ 2) (by decide : 2 < 3)]
  rw [omega_formula h hn h3 h4]
  rcases eq_or_ne (somborEdgeMult G 1 3) 0 with he|he
  · have hh := mt (omega_at h hn h3 h4 he) hg
    have hlt : (somborEdgeMult G 3 3:ℝ) < 2 := lt_of_le_of_ne hle (by exact_mod_cast hh)
    rw [he,Nat.cast_zero,zero_mul,add_zero]
    linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hr']
  have hh := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero he : (0:ℝ) < somborEdgeMult G 1 3) hr
  linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) hr'.le]

private noncomputable def potential (s : ℝ) (d : ℕ) :=
  ((d:ℝ)-s) * (Real.sqrt 2 / 2) + (if d = 1 then s/4 else 0)

private lemma coarse_edge (a b : ℝ) :
    a * (Real.sqrt 2 / 2) + b * (Real.sqrt 2 / 2) ≤ Real.sqrt (a^2+b^2) := by
  apply Real.le_sqrt_of_sq_le
  calc
    _ = (a+b)^2 * (Real.sqrt 2)^2 / 4 := by ring
    _ ≤ _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; nlinarith [sq_nonneg (a-b)]

private lemma coarse_leaf {i : ℕ} (hi : 2 ≤ i) :
    potential 1 1 + potential 1 i ≤ cost 1 1 i := by
  have hl : (2:ℝ) ≤ i := by exact_mod_cast hi
  have hs : Real.sqrt 2 < 1.5 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have ht : (1:ℝ) ≤ (i:ℝ)-1 := by linarith
  norm_num [potential, cost, show i ≠ 1 by omega, Real.sqrt_sq (show 0 ≤ (i:ℝ)-1 by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr ht)]

private lemma coarse_pair {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hh : ¬(i=1 ∧ j=1))
    {s : ℝ} (hs : s=0 ∨ s=1) :
    potential s i + potential s j ≤ cost s i j := by
  rcases hs with rfl|rfl
  · simpa [potential,cost] using coarse_edge i j
  rcases eq_or_ne i 1 with rfl|h1
  · exact coarse_leaf (by omega)
  rcases eq_or_ne j 1 with rfl|h2
  · rw [cost_sym, add_comm]
    exact coarse_leaf (by omega)
  simpa [potential,cost,h1,h2] using coarse_edge ((i:ℝ)-1) ((j:ℝ)-1)

private lemma coarse_total (h : somborCT G) (hn : 3 ≤ Fintype.card V)
    {s : ℝ} (hs : s=0 ∨ s=1) :
    (((Fintype.card V:ℝ)-1)*(2-s) + ((somborVertCount G 3:ℝ) +
      3 * somborVertCount G 4 - 1)) * Real.sqrt 2 +
      (somborVertCount G 1:ℝ) * (s/4) ≤ tally G (fee s) := by
  have hle : tally G (atEnds (potential s)) ≤ tally G (fee s) := by
    refine sum_le_sum fun e he => ?_
    revert he
    refine Sym2.inductionOn e fun x y hxy => ?_
    exact coarse_pair (tree_pos h hn x) (tree_pos h hn y)
      (no_leaf_pair h hn x y ((links_mem _ _ _).mp hxy)) hs
  obtain ⟨h1,h2⟩ := tree_counts h hn
  have he : (somborVertCount G 1:ℝ) =
      2 + somborVertCount G 3 + 2 * (somborVertCount G 4:ℝ) := by exact_mod_cast h1
  have hv : (Fintype.card V:ℝ) = (somborVertCount G 1:ℝ) + somborVertCount G 2 +
      somborVertCount G 3 + somborVertCount G 4 := by exact_mod_cast h2.symm
  rw [degree_sum h hn] at hle
  refine le_trans (le_of_eq ?_) hle
  rw [hv, he]
  norm_num [potential]
  ring

private lemma high_total (h : somborCT G) (hn : 3 ≤ Fintype.card V)
    (hex : 4 ≤ somborVertCount G 3 + 3*somborVertCount G 4)
    (hl : 5 ≤ somborVertCount G 1) {s : ℝ} (hs : s=0 ∨ s=1) :
    (((Fintype.card V:ℝ)-1)*(2-s) + 3)*Real.sqrt 2 + 5*(s/4) ≤ tally G (fee s) := by
  refine le_trans ?_ (coarse_total h hn hs)
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have hx : (4:ℝ) ≤ (somborVertCount G 3:ℝ) + 3*somborVertCount G 4 := by exact_mod_cast hex
    linarith
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl)
    (by rcases hs with rfl|rfl <;> norm_num)

private lemma comparison (n : ℕ) {s : ℝ} (hs : s=0 ∨ s=1) :
    phiValue n (fee s) < (((n:ℝ)-1)*(2-s)+3)*Real.sqrt 2 + 5*(s/4) ∧
    omegaValue n (fee s) < (((n:ℝ)-1)*(2-s)+3)*Real.sqrt 2 + 5*(s/4) := by
  have h2 : 1.414 < Real.sqrt 2 :=
    by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have h5 : Real.sqrt 5 < 2.237 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have h10 : Real.sqrt 10 < 3.163 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)]
  have h13 : Real.sqrt 13 < 3.606 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8:ℝ) = 2^2 * 2 by norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have h18 : Real.sqrt 18 = 3 * Real.sqrt 2 := by
    rw [show (18:ℝ) = 3^2 * 2 by norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have h20 : Real.sqrt 20 = 2 * Real.sqrt 5 := by
    rw [show (20:ℝ) = 2^2 * 5 by norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rcases hs with rfl|rfl <;> norm_num [phiValue,omegaValue,fee,cost] <;>
    simp only [h8,h18,h20] <;> constructor <;> linarith

private noncomputable def modelValue (p : Bool) (n : ℕ) (f : Weight) :=
  if p then phiValue n f else omegaValue n f

private def model (p : Bool) (G : SimpleGraph V) :=
  somborCT G ∧ ∀ f : Weight, tally G f = modelValue p (Fintype.card V) f

private lemma model_phi (h : model true G) (hn : 9 ≤ Fintype.card V) : somborPhi G := by
  have ht (k : ℕ) := (degree_sum h.1 (by omega) (fun i => if i=k then 1 else 0)).symm.trans
    (h.2 (atEnds (fun i => if i=k then 1 else 0)))
  have h3 := ht 3
  have h4 := ht 4
  have he := (marked G 1 4).symm.trans (h.2 _)
  norm_num (config := {decide := true}) [modelValue,phiValue,atEnds,marker] at h3 h4 he
  exact phi_at h.1 hn h3 h4 he

private lemma model_omega (h : model false G) (hn : 13 ≤ Fintype.card V) : somborOmega G := by
  have ht (k : ℕ) := (degree_sum h.1 (by omega) (fun i => if i=k then 1 else 0)).symm.trans
    (h.2 (atEnds (fun i => if i=k then 1 else 0)))
  have h3 := ht 3
  have h4 := ht 4
  have he := (marked G 1 3).symm.trans (h.2 _)
  have he' := (marked G 3 3).symm.trans (h.2 _)
  norm_num (config := {decide := true}) [modelValue,omegaValue,atEnds,marker] at h3 h4 he he'
  apply omega_at h.1 hn _ _ he
  · exact_mod_cast he'
  · exact_mod_cast (show (somborVertCount G 3:ℝ) = 3 by linarith)
  · exact h4

private lemma model_leaf {p : Bool} (h : model p G) :
    ∃ x y : V, G.Adj x y ∧ somborDeg G x = 1 ∧ somborDeg G y = 2 := by
  have hpos : 0 < somborEdgeMult G 1 2 := by
    have he := (marked G 1 2).symm.trans (h.2 _)
    cases p <;> norm_num (config := {decide := true})
      [modelValue,phiValue,omegaValue,marker] at he <;>
      exact_mod_cast (show (0:ℝ) < (somborEdgeMult G 1 2:ℝ) by linarith)
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (ofType G 1 2).card from hpos)
  revert he
  refine Sym2.inductionOn e fun x y he => ?_
  obtain ⟨hxy,hd⟩ := (type_pair _ _ _ _ _).mp he
  have h1 : 1 ∈ ({somborDeg G x,somborDeg G y}:Finset ℕ) := by rw [hd]; simp
  have h2 : 2 ∈ ({somborDeg G x,somborDeg G y}:Finset ℕ) := by rw [hd]; simp
  simp only [mem_insert,mem_singleton] at h1 h2
  rcases h1 with h1|h1
  · exact ⟨x,y,hxy,h1.symm,by omega⟩
  exact ⟨y,x,hxy.symm,h1.symm,by omega⟩

private lemma embed_edges (e : V ↪ W) (G : SimpleGraph V) :
    links (G.map e) = (links G).map e.sym2Map := by
  ext a
  simp only [links,mem_map,mem_edgeFinset,edgeSet_map,Set.mem_image]

private lemma embed_deg (e : V ↪ W) (G : SimpleGraph V) (x : V) :
    somborDeg (G.map e) (e x) = somborDeg G x := by
  let := Classical.decRel G.Adj
  let := Classical.decRel (G.map e).Adj
  exact degree_map_apply G e x

private lemma model_transfer {p : Bool} (h : model p G) (e : V ≃ W) :
    model p (G.map e.toEmbedding) := by
  refine ⟨⟨(Iso.map e G).isTree_iff.mp h.1.1,?_⟩,?_⟩
  · intro w
    obtain ⟨v,hv⟩ := e.surjective w
    rw [← hv]
    exact (embed_deg e.toEmbedding _ _).trans_le (h.1.2 v)
  intro f
  rw [← Fintype.card_congr e, ← h.2, tally, embed_edges, Finset.sum_map]
  refine sum_congr rfl fun a _ => ?_
  refine Sym2.inductionOn a fun i j => ?_
  change f.val (somborDeg _ (e.toEmbedding i)) (somborDeg _ (e.toEmbedding j)) = _
  rw [embed_deg,embed_deg]
  rfl

private lemma model_extend {p : Bool} (h : model p G) (e : V ↪ W) (z : W)
    (hz : ∀ v, e v ≠ z) (hall : ∀ w, w = z ∨ ∃ v, e v = w)
    (hn : Fintype.card W = Fintype.card V + 1) :
    ∃ H : SimpleGraph W, model p H := by
  obtain ⟨x,y,hxy,hx,hy⟩ := model_leaf h
  let B := G.map e
  let H := B ⊔ edge (e x) z
  let := Classical.decRel B.Adj
  let := Classical.decRel H.Adj
  have hnz (w : W) : ¬ B.Adj w z := by
    rw [map_adj e]
    rintro ⟨u,v,_,_,hv⟩
    exact hz v hv
  have hz0 : somborDeg B z = 0 := by
    rw [deg_eq,card_eq_zero]
    exact eq_empty_of_forall_notMem fun w hw => hnz w ((neigh_mem _ _ _).mp hw).symm
  have hdz : somborDeg H z = 1 := by rw [show H = _ from rfl,add_deg' (hnz _) (hz _),hz0]
  have hdx : somborDeg H (e x) = 2 := by
    unfold H
    rw [add_deg (hnz _) (hz _),embed_deg,hx]
  have hkeep (v : V) (hv : v ≠ x) : somborDeg H (e v) = somborDeg G v := by
    unfold H
    rw [keep_deg (e.injective.ne hv) (hz _),embed_deg]
  have hc : H.Connected := by
    let φ : G →g H := ⟨e,fun hxy => (sup_adj _ _ _ _).mpr (.inl (map_adj_apply.mpr hxy))⟩
    have hr (w : W) : H.Reachable w (e x) := by
      rcases hall w with hw|⟨v,rfl⟩
      · subst w
        have he : H.Adj (e x) z := (sup_adj _ _ _ _).mpr
          (.inr ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,hz _⟩))
        exact he.symm.reachable
      exact (h.1.1.connected v x).map φ
    have : Nonempty W := ⟨z⟩
    exact Connected.mk fun v w => (hr v).trans (hr w).symm
  have hedge : H.edgeFinset = insert s(e x,z) ((links G).map e.sym2Map) := by
    rw [←embed_edges]
    change H.edgeFinset = insert s(e x,z) B.edgeFinset
    rw [B.edgeFinset_sup_edge (hnz _) (hz _),cons_eq_insert]
  have hnew : s(e x,z) ∉ (links G).map e.sym2Map := by
    rw [←embed_edges, links_mem]
    exact hnz _
  have htree : H.IsTree := by
    refine isTree_iff_connected_and_card.mpr ⟨hc,?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
      hedge, card_insert_of_notMem hnew, card_map, hn]
    exact congrArg (·+1) (tree_edges h.1.1)
  have hchem : somborChem H := by
    intro w
    rcases hall w with rfl|⟨v,rfl⟩
    · rw [hdz]; decide
    rcases eq_or_ne v x with rfl|hne
    · rw [hdx]; decide
    rw [hkeep _ hne]
    exact h.1.2 v
  refine ⟨H,⟨htree,hchem⟩,?_⟩
  intro f
  have change_sum :
      (∑ a ∈ links G, (paid H f (e.sym2Map a) - paid G f a)) = f.val 2 2 - f.val 1 2 := by
    rw [sum_eq_single s(x,y)]
    · change f.val (somborDeg H (e x)) (somborDeg H (e y)) -
        f.val (somborDeg G x) (somborDeg G y) = _
      rw [hdx,hkeep _ hxy.ne.symm,hx,hy]
    · intro a
      refine Sym2.inductionOn a fun u v huv hne => ?_
      have hh := (links_mem _ _ _).mp huv
      have hu : u ≠ x := by
        rintro rfl
        exact hne (by rw [leaf_unique hx hxy hh])
      have hv : v ≠ x := by
        rintro rfl
        exact hne (by rw [leaf_unique hx hxy hh.symm]; exact Sym2.eq_swap)
      change f.val (somborDeg H (e u)) (somborDeg H (e v)) -
        f.val (somborDeg G u) (somborDeg G v) = _
      rw [hkeep u hu,hkeep v hv, sub_self]
    exact fun hne => (hne ((links_mem _ _ _).mpr hxy)).elim
  rw [sum_sub_distrib] at change_sum
  have hbase := h.2 f
  unfold tally at hbase
  have hL : links H = H.edgeFinset := by ext a; simp [links]
  rw [tally,hL]
  rw [hedge,sum_insert hnew,paid_edge,hdx,hdz,sum_map,hn,f.property 2 1]
  rw [hbase] at change_sum
  have hshift : modelValue p (Fintype.card V+1) f =
      modelValue p (Fintype.card V) f + f.val 2 2 := by
    cases p <;> simp [modelValue,phiValue,omegaValue] <;> ring
  rw [hshift]
  linarith only [change_sum]

private lemma model_all {p : Bool} {m : ℕ} {B : SimpleGraph (Fin m)} (h : model p B)
    (W : Type) [Fintype W] (hm : m ≤ Fintype.card W) : ∃ H : SimpleGraph W, model p H := by
  suffices hh : ∀ n, m ≤ n → ∀ (U : Type) [Fintype U], Fintype.card U = n →
      ∃ H : SimpleGraph U, model p H from hh _ hm W rfl
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro U _ hu
    let e : Fin m ≃ U := Fintype.equivOfCardEq (by simp [hu])
    exact ⟨_,model_transfer h e⟩
  | succ n _ ih =>
    intro U _ hu
    obtain ⟨z⟩ : Nonempty U := Fintype.card_pos_iff.mp (by omega)
    let V := {x : U // x ≠ z}
    have hv : Fintype.card V = n := by
      dsimp [V]
      rw [Fintype.card_subtype_compl (fun x : U => x = z)]
      simp [hu]
    obtain ⟨G,hG⟩ := ih V hv
    let f : V ↪ U := ⟨Subtype.val,Subtype.val_injective⟩
    exact model_extend hG f z (fun v => v.property)
      (fun w => or_iff_not_imp_left.mpr fun hw => ⟨⟨w,hw⟩,rfl⟩) (by omega)

open SimpleGraph Finset

variable {n : ℕ} [NeZero n]

private abbrev Links (n : ℕ) := List (Fin n × Fin n)

private def pairs (L : Links n) : Finset (Sym2 (Fin n)) :=
  (L.map (fun e => s(e.1,e.2))).toFinset

private def makeGraph (L : Links n) : SimpleGraph (Fin n) :=
  fromEdgeSet (pairs L : Set (Sym2 (Fin n)))

private def rawDegree (L : Links n) (x : Fin n) := ((pairs L).filter (fun e => x ∈ e)).card

private def rawCount (D : Fin n → ℕ) (i : ℕ) := (univ.filter (fun v => D v = i)).card

private def rawMult (L : Links n) (D : Fin n → ℕ) (i j : ℕ) :=
  ((pairs L).filter (fun e => Sym2.lift ⟨fun a b =>
    if ({D a,D b} : Finset ℕ) = {i,j} then 1 else 0, by
      intro a b
      simp only
      rw [Finset.pair_comm]⟩ e = (1:ℕ))).card

private abbrev Checked (L : Links n) (D : Fin n → ℕ) :=
  (∀ a ∈ L, a.1 ≠ a.2) ∧
  (∀ x : Fin n, 0 < x.val → ∃ y : Fin n, y.val < x.val ∧ s(x,y) ∈ pairs L) ∧
  (∀ x : Fin n, rawDegree L x = D x)

variable {L : Links n} {D : Fin n → ℕ}

omit [NeZero n] in
private lemma edge_table (h : Checked L D) :
    (by let := Classical.decRel (makeGraph L).Adj
        exact (makeGraph L).edgeFinset) = pairs L := by
  let := Classical.decRel (makeGraph L).Adj
  change (makeGraph L).edgeFinset = _
  ext e
  rw [mem_edgeFinset, makeGraph, edgeSet_fromEdgeSet]
  refine ⟨fun he => he.1, fun he => ⟨he, ?_⟩⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  exact h.1 a ha

private lemma table_connected (h : Checked L D) : (makeGraph L).Connected := by
  have hr (x : Fin n) : (makeGraph L).Reachable x 0 := by
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      rcases eq_or_ne x 0 with rfl|hx
      · exact Reachable.refl _
      obtain ⟨y,hy,he⟩ := h.2.1 x (Nat.pos_of_ne_zero fun ht => hx (Fin.ext ht))
      have ha : (makeGraph L).Adj x y :=
        (fromEdgeSet_adj _).mpr ⟨he, (show y < x from hy).ne'⟩
      exact ha.reachable.trans (ih y hy)
  exact Connected.mk fun i j => (hr i).trans (hr j).symm

omit [NeZero n] in
private lemma table_edges (h : Checked L D) : somborEdgeNum (makeGraph L) = (pairs L).card :=
  congrArg Finset.card (edge_table h)

omit [NeZero n] in
private lemma table_degree (h : Checked L D) (x : Fin n) :
    somborDeg (makeGraph L) x = D x := by
  let := Classical.decRel (makeGraph L).Adj
  change (makeGraph L).degree x = _
  rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, edge_table h]
  exact h.2.2 x

omit [NeZero n] in
private lemma table_counts (h : Checked L D) (i : ℕ) :
    somborVertCount (makeGraph L) i = rawCount D i := by
  simp [somborVertCount, table_degree h, rawCount]

omit [NeZero n] in
private lemma table_mult (h : Checked L D) (i j : ℕ) :
    somborEdgeMult (makeGraph L) i j = rawMult L D i j := by
  let := Classical.decRel (makeGraph L).Adj
  have hd (x : Fin n) : (makeGraph L).degree x = D x := table_degree h x
  unfold somborEdgeMult
  simp_rw [edge_table h,hd]
  rfl

omit [NeZero n] in
private lemma table_chem (h : Checked L D) (hd : ∀ i, D i ≤ 4) :
    somborChem (makeGraph L) := by
  intro x
  rw [table_degree h x]
  exact hd x

private lemma table_tree (h : Checked L D) (he : (pairs L).card + 1 = n)
    (hd : ∀ i, D i ≤ 4) : somborCT (makeGraph L) := by
  let := Classical.decRel (makeGraph L).Adj
  refine ⟨isTree_iff_connected_and_card.mpr ⟨table_connected h, ?_⟩, table_chem h hd⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
    edge_table h, Fintype.card_fin]
  exact he

private def starEdges : Links 9 :=
  [(0,1),(0,2),(0,3),(0,4),(1,5),(2,6),(3,7),(4,8)]
private def starDegrees : Fin 9 → ℕ := ![4,2,2,2,2,1,1,1,1]

private def branchEdges : Links 13 :=
  [(0,1),(1,2),(0,3),(3,4),(0,5),(5,6),(1,7),(7,8),(2,9),(9,10),(2,11),(11,12)]
private def branchDegrees : Fin 13 → ℕ := ![3,3,3,2,1,2,1,2,1,2,1,2,1]

private lemma star_seed : model true (makeGraph starEdges) := by
  have h : Checked starEdges starDegrees := by decide +kernel
  have ht := table_tree h (by decide +kernel) (by decide +kernel)
  refine ⟨ht,fun f => ?_⟩
  have h3 : somborVertCount (makeGraph starEdges) 3 = 0 := by rw [table_counts h]; decide +kernel
  have h4 : somborVertCount (makeGraph starEdges) 4 = 1 := by rw [table_counts h]; decide +kernel
  have he : somborEdgeMult (makeGraph starEdges) 1 4 = 0 := by rw [table_mult h]; decide +kernel
  rw [phi_formula ht (by simp) h3 h4, he,Nat.cast_zero,zero_mul,add_zero]
  rfl

private lemma branch_seed : model false (makeGraph branchEdges) := by
  have h : Checked branchEdges branchDegrees := by decide +kernel
  have ht := table_tree h (by decide +kernel) (by decide +kernel)
  refine ⟨ht,fun f => ?_⟩
  have h3 : somborVertCount (makeGraph branchEdges) 3 = 3 := by rw [table_counts h]; decide +kernel
  have h4 : somborVertCount (makeGraph branchEdges) 4 = 0 := by rw [table_counts h]; decide +kernel
  have he : somborEdgeMult (makeGraph branchEdges) 1 3 = 0 := by rw [table_mult h]; decide +kernel
  have he' : somborEdgeMult (makeGraph branchEdges) 3 3 = 2 := by rw [table_mult h]; decide +kernel
  rw [omega_formula ht (by simp) h3 h4, he,he']
  norm_num [modelValue]

private lemma model_better {p : Bool} {H : SimpleGraph V} (h : model p H)
    (hle : ∀ s : ℝ, s = 0 ∨ s = 1 → modelValue p (Fintype.card V) (fee s) < tally G (fee s)) :
    somborIndex H < somborIndex G ∧ somborRedIndex H < somborRedIndex G := by
  rw [← fee_zero H, ← fee_zero G, ← fee_one H, ← fee_one G, h.2, h.2]
  exact ⟨hle 0 (.inl rfl), hle 1 (.inr rfl)⟩

theorem prove_claim_5 : Audit.A7268.claim_5 := by
  intro V f G hn h hmax hnot
  obtain ⟨H,hH⟩ := model_all star_seed V hn
  refine ⟨H,model_phi hH hn,model_better hH ?_⟩
  have h4 : 1 ≤ somborVertCount G 4 := by
    by_contra! ht
    have hm : somborMaxDeg G ≤ 3 := by
      apply Finset.sup_le
      intro x _
      have hne := avoid_degree (by omega : somborVertCount G 4 = 0) x
      have := h.2 x
      omega
    omega
  intro s hs
  have hs' : s ≤ 1 := by rcases hs with rfl|rfl <;> norm_num
  by_cases hl : somborVertCount G 3 = 0 ∧ somborVertCount G 4 = 1
  · exact phi_low h hn hl.1 hl.2 hnot s hs'
  have h1 := (tree_counts h (by omega)).1
  have hex : 4 ≤ somborVertCount G 3 + 3*somborVertCount G 4 := by omega
  have hle : 5 ≤ somborVertCount G 1 := by omega
  exact (comparison _ hs).1.trans_le (high_total h (by omega) hex hle hs)

theorem prove_claim_6 : Audit.A7268.claim_6 := by
  intro V f G hn h hmax h3 hnot
  obtain ⟨H,hH⟩ := model_all branch_seed V hn
  refine ⟨H,model_omega hH hn,model_better hH ?_⟩
  have h4 : somborVertCount G 4 = 0 := by
    unfold somborVertCount
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro x hx
    have hle : somborDeg G x ≤ somborMaxDeg G := le_sup (f := somborDeg G) (mem_univ _)
    have := (mem_filter.mp hx).2
    omega
  intro s hs
  have hs' : s ≤ 1 := by rcases hs with rfl|rfl <;> norm_num
  rcases h3.eq_or_lt with he|he
  · exact omega_low h hn he.symm h4 hnot s hs'
  have h1 := (tree_counts h (by omega)).1
  have hex : 4 ≤ somborVertCount G 3 + 3*somborVertCount G 4 := by omega
  have hle : 5 ≤ somborVertCount G 1 := by omega
  exact (comparison _ hs).2.trans_le (high_total h (by omega) hex hle hs)

end Sub.S8089
