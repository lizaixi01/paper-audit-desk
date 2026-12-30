import Mathlib
import Audit.A7273

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11083

open Audit.A7273 Finset Filter Topology SimpleGraph
open scoped Classical ENat

noncomputable def kyDel {n : ℕ} (G : Net n) (u v : Fin n) := G.deleteEdges {s(u,v)}

theorem kyGShorter {n : ℕ} {G : Net n} {a x y : Fin n} {c : G.Walk a a}
    (hc : c.IsCycle) (he : s(x,y) ∈ c.edges) :
    ∃ q : G.Walk x y, s(x,y) ∉ q.edges ∧ q.length < c.length := by
  have hne : y ≠ x := (c.adj_of_mem_edges he).ne.symm
  have hx := c.fst_mem_support_of_mem_edges he
  let p := c.rotate x hx
  have hy : y ∈ p.support := (c.mem_support_rotate_iff x hx).mpr (c.snd_mem_support_of_mem_edges he)
  have hd := (hc.isTrail.rotate hx).disjoint_edges_takeUntil_dropUntil hy
  have hl : p.length = c.length := c.length_rotate x hx
  by_cases ht : s(x,y) ∈ (p.takeUntil y hy).edges
  · refine ⟨(p.dropUntil y hy).reverse, ?_, ?_⟩
    · rw [Walk.edges_reverse, List.mem_reverse]
      exact fun h => hd ht h
    · rw [Walk.length_reverse, ← hl]
      exact Walk.length_dropUntil_lt_length hy hne
  · exact ⟨p.takeUntil y hy, ht, (Walk.length_takeUntil_lt_length hy hne).trans_eq hl⟩

theorem kyGSub {n : ℕ} {G : Net n} {x y a b : Fin n}
    (p : (G ⊔ edge x y).Walk a b) (he : s(x,y) ∉ p.edges) :
    ∀ e ∈ p.edges, e ∈ G.edgeSet := by
  intro e h
  have h' := p.edges_subset_edgeSet h
  rw [edgeSet_sup] at h'
  refine h'.elim id (fun he' => False.elim ?_)
  have hxy : e = s(x,y) := edgeSet_edge_subset he'
  exact he (hxy ▸ h)

theorem kyAdd {n g : ℕ} {G : Net n} {x y : Fin n} (hg : (g:ℕ∞)+1 ≤ G.egirth)
    (hxy : (g:ℕ∞) ≤ G.edist x y) : (g:ℕ∞)+1 ≤ (G ⊔ edge x y).egirth := by
  refine le_egirth.mpr (fun a c hc => ?_)
  by_cases he : s(x,y) ∈ c.edges
  · obtain ⟨q,hq,hl⟩ := kyGShorter hc he
    have hd := hxy.trans (q.transfer G (kyGSub q hq)).edist_le
    rw [Walk.length_transfer] at hd
    have hlen : g ≤ q.length := by exact_mod_cast hd
    exact_mod_cast (show g + 1 ≤ c.length by omega)
  · have hct : (c.transfer G (kyGSub c he)).IsCycle := hc.transfer _
    simpa only [Walk.length_transfer] using hg.trans hct.egirth_le_length

theorem kyDelDist {n g : ℕ} {G : Net n} {u v : Fin n} (hg : (g:ℕ∞)+1 ≤ G.egirth)
    (huv : G.Adj u v) : (g:ℕ∞) ≤ (kyDel G u v).edist u v := by
  refine le_iInf (fun p => ?_)
  have hd : kyDel G u v ≤ G := deleteEdges_le _
  let q := p.mapLe hd
  have hmiss : s(v,u) ∉ q.toPath.val.edges := by
    rw [Sym2.eq_swap]
    intro he
    have hm : s(u,v) ∈ q.edges := q.edges_toPath_subset_edges he
    rw [show q.edges = p.edges from p.edges_mapLe_eq_edges hd] at hm
    have hbad := p.edges_subset_edgeSet hm
    simp [kyDel] at hbad
  have hcyc := q.toPath.cons_isCycle huv.symm hmiss
  have hlen := hg.trans hcyc.egirth_le_length
  rw [Walk.length_cons] at hlen
  have hp : g + 1 ≤ q.toPath.val.length + 1 := by exact_mod_cast hlen
  have hle : q.toPath.val.length ≤ p.length := q.length_bypass_le_length.trans_eq (p.length_mapLe hd)
  exact_mod_cast (show g ≤ p.length by omega)

theorem kyGWalk {n : ℕ} {G : Net n} {x u y v : Fin n} (p : (G ⊔ edge x u).Walk y v) :
    G.edist y v ≤ p.length ∨ G.edist x v ≤ p.length ∨ G.edist u v ≤ p.length := by
  induction p with
  | nil => exact Or.inl (by simp)
  | @cons a b c hadj q ih =>
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    have hle : (q.length : ℕ∞) ≤ q.length + (1 : ℕ∞) := le_add_of_nonneg_right zero_le_one
    rcases ih with h | h | h
    · rcases (SimpleGraph.sup_adj _ _ _ _).mp hadj with he | he
      · left
        rw [add_comm]
        exact (SimpleGraph.edist_triangle (v := b)).trans
          (add_le_add (edist_eq_one_iff_adj.mpr he).le h)
      · rcases ((edge_adj _ _ _ _).mp he).1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inr (Or.inr (h.trans hle))
        · exact Or.inr (Or.inl (h.trans hle))
    · exact Or.inr (Or.inl (h.trans hle))
    · exact Or.inr (Or.inr (h.trans hle))

theorem kyFar {n g : ℕ} {G : Net n} {x u y v : Fin n}
    (hx : (g:ℕ∞) ≤ G.edist x v) (hu : (g:ℕ∞) ≤ G.edist u v)
    (hy : (g:ℕ∞) ≤ G.edist y v) : (g:ℕ∞) ≤ (G ⊔ edge x u).edist y v := by
  refine le_iInf (fun p => ?_)
  rcases kyGWalk p with h | h | h
  · exact hy.trans h
  · exact hx.trans h
  · exact hu.trans h

theorem kyBParent {n r : ℕ} {G : Net n} {o x : Fin n}
    (hg : ((2*r+2:ℕ):ℕ∞) ≤ G.egirth) (hx : x ∈ ballV G o r) :
    ∃ a : Fin n, ∀ y ∈ ballV G o r, G.Adj x y → G.dist y o ≤ G.dist x o →
      x ≠ o ∧ y = a := by
  have hs (u : Fin n) (hu : u ∈ ballV G o r) : G.Reachable u o ∧ G.dist u o ≤ r := by
    change G.edist o u ≤ (r : ℕ∞) at hu
    have he : G.Reachable o u :=
      edist_ne_top_iff_reachable.mp (hu.trans_lt (ENat.natCast_lt_top _)).ne
    exact ⟨he.symm, by rw [SimpleGraph.dist_comm]
                       exact ENat.natCast_le_natCast.mp (natCast_dist_le_edist.trans hu)⟩
  obtain ⟨hxo, hxr⟩ := hs x hx
  obtain ⟨p, hp, hpx⟩ := hxo.exists_path_of_dist
  refine ⟨p.snd, ?_⟩
  intro y hy hxy hle
  obtain ⟨hyo, hyr⟩ := hs y hy
  obtain ⟨q, hq, hqy⟩ := hyo.exists_path_of_dist
  have hxq : x ∉ q.support := by
    intro h
    have hh := Walk.length_dropUntil_lt_length h hxy.ne
    exact (dist_le (q.dropUntil x h)).not_gt (hh.trans_le (hqy.le.trans hle))
  have he : p = Walk.cons hxy q := by
    by_contra hn
    obtain ⟨_, _, _, c, hc, hlen⟩ :=
      hp.exists_isCycle_length_le_add_of_ne (hq.cons hxq) hn
    have hge := ENat.natCast_le_natCast.mp (hg.trans hc.egirth_le_length)
    rw [Walk.length_cons] at hlen
    omega
  exact ⟨fun he => hxq (he.symm ▸ q.end_mem_support), by rw [he, Walk.snd_cons]⟩

theorem kyBAcyclic {n r : ℕ} {G : Net n} (o : Fin n)
    (hg : ((2*r+2:ℕ):ℕ∞) ≤ G.egirth) : (ballG G o r).IsAcyclic := by
  intro u p hp
  obtain ⟨x, hx, hmax⟩ := exists_max_image p.support.toFinset (fun a => G.dist a o)
    ⟨u, List.mem_toFinset.mpr p.start_mem_support⟩
  have hx' := List.mem_toFinset.mp hx
  let c := p.rotate x hx'
  have hc : c.IsCycle := hp.rotate hx'
  have hm (i : ℕ) : G.dist (c.getVert i) o ≤ G.dist x o :=
    hmax _ (List.mem_toFinset.mpr ((p.mem_support_rotate_iff x hx').mp (c.getVert_mem_support i)))
  have hh (y : Fin n) (h : (ballG G o r).Adj x y) :
      x ∈ ballV G o r ∧ y ∈ ballV G o r ∧ G.Adj x y := by
    rw [ballG, keep, fromRel_adj] at h
    rcases h.2 with h|⟨hy,hx,hxy⟩
    · exact h
    · exact ⟨hx,hy,hxy.symm⟩
  obtain ⟨hxb, hfst, hxf⟩ := hh c.snd (Walk.adj_snd hc.not_nil)
  obtain ⟨_, hlst, hxl⟩ := hh c.penultimate (Walk.adj_penultimate hc.not_nil).symm
  obtain ⟨a, ha⟩ := kyBParent hg hxb
  exact hc.snd_ne_penultimate ((ha _ hfst hxf (hm 1)).2.trans (ha _ hlst hxl (hm _)).2.symm)

theorem kyBall {n d r : ℕ} {G : Net n} (hd : regular G d) (hd2 : 2 ≤ d) (o : Fin n)
    (hg : ((2*r+2:ℕ):ℕ∞) ≤ G.egirth) :
    (ballG G o r).IsAcyclic ∧ d ≤ (boundaryE G (ballV G o r)).ncard := by
  refine ⟨kyBAcyclic o hg, ?_⟩
  let T := (ballV G o r).toFinset
  let B := (boundaryE G (ballV G o r)).toFinset
  let E := (T ×ˢ (univ : Finset (Fin n))).filter (fun e => G.Adj e.1 e.2)
  let U := (T ×ˢ T).filter (fun e => G.Adj e.1 e.2 ∧ G.dist e.2 o ≤ G.dist e.1 o)
  have hT : o ∈ T := Set.mem_toFinset.mpr (by simp [ballV])
  have hE : E.card = T.card * d := by
    calc
      E.card = ∑ x ∈ T, d := by
        unfold E
        rw [card_filter, sum_product]
        apply sum_congr rfl
        intro x _
        have hs : (univ.filter (fun y => G.Adj x y)) = (G.neighborSet x).toFinset := by
          ext y
          simp
        rw [← hd x, deg, Set.ncard_eq_toFinset_card', ← hs, card_filter]
      _ = _ := by simp
  have hU : U.card ≤ T.card - 1 := by
    rw [← card_erase_of_mem hT]
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨x,y⟩ h
      obtain ⟨hxy, ha, hl⟩ := mem_filter.mp h
      obtain ⟨hx, hy⟩ := mem_product.mp hxy
      obtain ⟨_, hp⟩ := kyBParent hg (Set.mem_toFinset.mp hx)
      exact mem_erase.mpr ⟨(hp y (Set.mem_toFinset.mp hy) ha hl).1, hx⟩
    · rintro ⟨x,y⟩ h ⟨x',z⟩ h' he
      change x = x' at he
      subst x'
      obtain ⟨hxy, ha, hl⟩ := mem_filter.mp h
      obtain ⟨hxz, ha', hl'⟩ := mem_filter.mp h'
      obtain ⟨hx, hy⟩ := mem_product.mp hxy
      obtain ⟨_, hz⟩ := mem_product.mp hxz
      obtain ⟨a, hp⟩ := kyBParent hg (Set.mem_toFinset.mp hx)
      exact Prod.ext rfl ((hp y (Set.mem_toFinset.mp hy) ha hl).2.trans
        (hp z (Set.mem_toFinset.mp hz) ha' hl').2.symm)
  have hsub : E ⊆ B ∪ U ∪ U.image Prod.swap := by
    rintro ⟨x,y⟩ he
    obtain ⟨hxy, ha⟩ := mem_filter.mp he
    have hx : x ∈ T := (mem_product.mp hxy).1
    by_cases hy : y ∈ T
    · rcases le_total (G.dist y o) (G.dist x o) with h|h
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
          ⟨mem_product.mpr ⟨hx, hy⟩, ha, h⟩))
      · exact mem_union_right _ (mem_image.mpr ⟨(y,x), mem_filter.mpr
          ⟨mem_product.mpr ⟨hy, hx⟩, ha.symm, h⟩, rfl⟩)
    · exact mem_union_left _ (mem_union_left _ (Set.mem_toFinset.mpr
        ⟨ha, Set.mem_toFinset.mp hx, fun h => hy (Set.mem_toFinset.mpr h)⟩))
  have hle : E.card ≤ B.card + U.card + U.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) card_image_le))
  rw [Set.ncard_eq_toFinset_card']
  change d ≤ B.card
  have hpos : 0 < T.card := card_pos.mpr ⟨o, hT⟩
  have hmul := Nat.mul_le_mul_left (T.card - 1) hd2
  simp only [Nat.sub_mul, one_mul] at hmul
  have hdeg := Nat.le_mul_of_pos_left d hpos
  omega

theorem kyCOutside {n : ℕ} {G : Net n} {T : Set (Fin n)} {x y : Fin n}
    (h : (outside G T).Adj x y) : x ∉ T ∧ G.Adj x y := by
  rw [outside, keep, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · exact ⟨h.1, h.2.2⟩
  · exact ⟨h.2.1, h.2.2.symm⟩

theorem kyChance {n l : ℕ} {G : Net n} {p : Params} {o : Fin n}
    (hd : regular G p.d) (hw : 1 ≤ p.w)
    (hb : p.w ≤ (boundaryE G (ballV G o l)).ncard)
    (hne : (samples G o l).Nonempty) :
    1 ≤ chance (samples G o l) (fun s => ¬ Swap.metricBounds ⟨G,o,l,s⟩ p) *
      ((n:ℝ)*p.d)^(p.w-1) := by
  let T := ballV G o l
  let B := boundaryE G T
  let S := samples G o l
  let bad := {s ∈ S | ¬ Swap.metricBounds ⟨G,o,l,s⟩ p}
  have hb' : p.w ≤ B.toFinset.card := by rw [← Set.ncard_eq_toFinset_card']; exact hb
  obtain ⟨I,hIB,hI⟩ := Finset.exists_subset_card_eq hb'
  have hi {i : Edge n} (h : i ∈ I) : i ∈ B := Set.mem_toFinset.mp (hIB h)
  obtain ⟨b,hbI⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
  let f (s : S) (i : Edge n) := if i ∈ I then s.val b else s.val i
  have hf (s : S) : f s ∈ bad := by
    have hbase := s.property.1 b (hi hbI)
    constructor
    · constructor
      · intro i h
        unfold f
        split
        · exact hbase
        · exact s.property.1 i h
      · intro i h
        unfold f
        rw [ite_eq_right (fun hi' => h (hi hi'))]
        exact s.property.2 i h
    · intro hgood
      have hc := hgood.1 (s.val b).1 (kyCOutside hbase).1
      refine hc.not_ge ?_
      rw [← hI, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_
      intro i hi'
      refine ⟨hi hi', ?_⟩
      change (outside G T).edist (s.val b).1 (f s i).1 ≤ _
      unfold f
      rw [ite_eq_left (show i ∈ I from hi'), SimpleGraph.edist_self]
      exact bot_le
  let E := Σ x : Fin n, G.neighborSet x
  let encode : S → bad × (↥(I.erase b) → E) := fun s =>
    (⟨f s, hf s⟩, fun i => ⟨(s.val i.val).1, (s.val i.val).2,
      (kyCOutside (s.property.1 _ (hi (mem_erase.mp i.property).2))).2⟩)
  have hinj : Function.Injective encode := by
    intro s t hst
    apply Subtype.ext
    funext i
    by_cases h : i ∈ I.erase b
    · have he := congrFun (congrArg Prod.snd hst) ⟨i,h⟩
      exact congrArg (fun e : E => (e.1,e.2.val)) he
    · have he : f s i = f t i := congrFun (congrArg (fun a => a.1.val) hst) i
      by_cases hii : i ∈ I
      · have : i = b := Classical.byContradiction fun hne => h (mem_erase.mpr ⟨hne,hii⟩)
        subst i
        simpa [f,hbI] using he
      · simpa [f,hii] using he
  have hE : Nat.card E = n * p.d := by
    unfold E
    rw [Nat.card_sigma]
    have hc (i : Fin n) : Nat.card (G.neighborSet i) = p.d := hd i
    simp only [hc]
    simp
  have hcard : S.ncard ≤ bad.ncard * (n * p.d)^(p.w-1) := by
    have hc := Nat.card_le_card_of_injective encode hinj
    rw [Nat.card_prod, Nat.card_fun, hE, Nat.card_eq_fintype_card (α:=↥(I.erase b)),
      Fintype.card_coe, card_erase_of_mem hbI, hI] at hc
    exact hc
  have hp : 0 < (S.ncard : ℝ) := by exact_mod_cast (Set.ncard_pos (Set.toFinite S)).mpr hne
  change 1 ≤ bad.ncard / (S.ncard:ℝ) * _
  rw [div_mul_eq_mul_div, le_div_iff₀ hp, one_mul]
  exact_mod_cast hcard

theorem kyLLog {x : ℝ} (hx : (20000 : ℝ)^2 ≤ x) :
    Real.log x ≤ x/10000 := by
  have hp : 0 < x := by linarith
  have hs : 20000 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hx
  have ht := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
  rw [Real.log_sqrt hp.le] at ht
  nlinarith only [ht, Real.sq_sqrt hp.le, mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg x)]

theorem kyLNum (d : ℕ) (hd : 3 ≤ d) (he : Even d) :
    let p : Params := ⟨5,8,d,1/16,1/1000⟩
    ∀ N : ℕ, ∃ n ≥ N, 2 ≤ n ∧ p.d < n ∧ Even (n*p.d) ∧ p.start n ≤ p.R n ∧
        2*(p.d+1)^(2*p.R n+2) < n ∧
        p.error n 1 * ((n:ℝ) * p.d)^(p.w-1) < 1 := by
  intro p N
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n,hn,hnd,hx,hy⟩ := ((eventually_ge_atTop N).and ((eventually_gt_atTop d).and
    ((hlog.eventually (eventually_ge_atTop ((20000 : ℝ)^2))).and
      (hlog.eventually (eventually_ge_atTop (100000 * Real.log ((d:ℝ)+1))))))).exists
  change (20000 : ℝ)^2 ≤ Real.log n at hx
  change 100000 * Real.log ((d:ℝ)+1) ≤ Real.log n at hy
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hdp : 0 < (d:ℝ) := by linarith
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hl := Real.log_pos (show 1 < (d:ℝ)-1 by linarith)
  have hx' : 0 < Real.log n := by linarith only [hx]
  have hh := Real.log_le_log (show 0 < (d:ℝ)-1 by linarith)
    (show (d:ℝ)-1 ≤ (d:ℝ)+1 by linarith)
  refine ⟨n, hn, by omega, hnd, he.mul_left n, ?_, ?_, ?_⟩
  · change ⌈5 * (Real.log (Real.log n) / Real.log ((d:ℝ)-1))⌉₊ ≤
      ⌊1/1000 * (Real.log n / Real.log ((d:ℝ)-1))⌋₊
    have hll := Real.log_nonneg (show 1 ≤ Real.log n by linarith only [hx])
    apply Nat.le_floor
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [← mul_div_assoc, ← mul_div_assoc, div_add' _ _ _ hl.ne']
    apply div_le_div_of_nonneg_right _ hl.le
    linarith only [kyLLog hx, hy, hh, hx']
  · have hr : (p.R n:ℝ) * Real.log ((d:ℝ)-1) ≤ Real.log n / 1000 := by
      rw [← le_div_iff₀ hl, show Real.log n / 1000 / Real.log ((d:ℝ)-1) =
        1/1000 * (Real.log n / Real.log ((d:ℝ)-1)) by ring]
      exact Nat.floor_le (by positivity : 0 ≤ 1/1000 * (Real.log n / Real.log ((d:ℝ)-1)))
    have hl2 : Real.log ((d:ℝ)+1) ≤ 2 * Real.log ((d:ℝ)-1) := by
      have hi := Real.log_le_log (show 0 < (d:ℝ)+1 by positivity)
        (show (d:ℝ)+1 ≤ ((d:ℝ)-1)^2 by nlinarith only [hd'])
      rwa [Real.log_pow, Nat.cast_ofNat] at hi
    have hc := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show 2 ≤ (d:ℝ)+1 by linarith)
    suffices (2:ℝ)*((d:ℝ)+1)^(2*p.R n+2) < n by exact_mod_cast this
    apply (Real.log_lt_log_iff (by positivity) hnp).mp
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    linarith only [hr, hy, hc, hx', mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg (p.R n))]
  · change 1 * (n:ℝ)^((1:ℝ)/16 - (8:ℕ)) * ((n:ℝ) * d)^7 < 1
    rw [one_mul]
    apply (Real.log_lt_log_iff (by positivity) (by norm_num)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_rpow hnp, Real.log_mul hnp.ne' hdp.ne', Real.log_one]
    push_cast
    have h := Real.log_le_log hdp (show (d:ℝ) ≤ (d:ℝ)+1 by linarith)
    linarith only [hy, hx', h]

theorem kyLarge :
    ∃ p : Params, p.ok ∧ 2 ≤ p.d ∧ 1 ≤ p.w ∧ p.w ≤ p.d ∧
      ∀ N : ℕ, ∃ n ≥ N, 2 ≤ n ∧ p.d < n ∧ Even (n*p.d) ∧ p.start n ≤ p.R n ∧
        2*(p.d+1)^(2*p.R n+2) < n ∧
        p.error n 1 * ((n:ℝ) * p.d)^(p.w-1) < 1 := by
  let d : ℕ := 2^140
  have he : Even d := by
    unfold d
    exact Even.pow_of_ne_zero (by decide) (by decide)
  have hd : 8 ≤ d := by norm_num [d]
  refine ⟨⟨5,8,d,1/16,1/1000⟩, ?_, le_trans (by decide) hd, by decide, hd,
    kyLNum d (le_trans (by decide) hd) he⟩
  refine ⟨?_, ?_⟩
  · norm_num [Params.rangeOK]
  · refine ⟨by norm_num, le_rfl, ?_⟩
    apply Real.le_sqrt_of_sq_le
    norm_num [d]

theorem kyDeg {n : ℕ} (G : Net n) (x : Fin n) : deg G x = (G.neighborFinset x).card := by
  unfold deg
  rw [Set.ncard_eq_toFinset_card]
  congr 1
  ext y
  simp

noncomputable def kyNear {n : ℕ} (G : Net n) (r : ℕ) (x : Fin n) :=
  univ.filter fun y => G.edist y x ≤ (r:ℕ∞)

theorem kySize {n d : ℕ} {G : Net n} (hd : ∀ i, deg G i ≤ d) (x : Fin n) (r : ℕ) :
    (kyNear G r x).card ≤ (d+1)^r := by
  induction r with
  | zero =>
    have he : kyNear G 0 x = {x} := by ext; simp [kyNear,edist_eq_zero_iff]
    simp [he]
  | succ r ih =>
    let B := kyNear G r x
    let N := fun y => insert y (G.neighborFinset y)
    have hs : kyNear G (r+1) x ⊆ B.biUnion N := by
      intro y hy
      have hy' := (mem_filter.mp hy).2
      have hpath : ∀ (z : Fin n) (p : G.Walk z x), p.length ≤ r+1 → z ∈ B.biUnion N := by
        intro z p
        cases p with
        | nil =>
          intro _
          exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,by simp⟩,mem_insert_self ..⟩
        | @cons v w _ h p =>
          intro hp
          have hw : G.edist w x ≤ (r:ℕ∞) := (edist_le p).trans
            (ENat.natCast_le_natCast.mpr (by simpa using hp))
          exact mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩,
            mem_insert_of_mem ((G.mem_neighborFinset w _).mpr h.symm)⟩
      obtain ⟨p,hp⟩ := exists_walk_of_edist_ne_top (lt_of_le_of_lt hy' (ENat.natCast_lt_top _)).ne
      exact hpath _ p (ENat.natCast_le_natCast.mp (hp.trans_le hy'))
    calc
      _ ≤ ∑ y ∈ B, (N y).card := (card_le_card hs).trans card_biUnion_le
      _ ≤ ∑ _ ∈ B, (d+1) := sum_le_sum fun y _ =>
        (card_insert_le ..).trans (Nat.add_le_add_right (by rw [← kyDeg]; exact hd y) 1)
      _ = B.card * (d+1) := by simp
      _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih

theorem kyRemote {n d g : ℕ} {G : Net n} (hd : ∀ i, deg G i ≤ d) (x y : Fin n)
    (hn : 2*(d+1)^(g+1) < n) :
    ∃ u, (g:ℕ∞)+1 < G.edist x u ∧ (g:ℕ∞)+1 < G.edist y u := by
  let S := kyNear G (g+1) x ∪ kyNear G (g+1) y
  have hl : S.card < (univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin]
    refine lt_of_le_of_lt ((card_union_le ..).trans
      (Nat.add_le_add (kySize hd x _) (kySize hd y _))) ?_
    rwa [← two_mul]
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card hl
  simp [S,kyNear] at hu
  exact ⟨u,hu.1.trans_eq edist_comm, hu.2.trans_eq edist_comm⟩

theorem kyPlus {n : ℕ} {G : Net n} {x y : Fin n} (hne : x ≠ y) (hn : ¬ G.Adj x y)
    (i : Fin n) :
    deg (G ⊔ edge x y) i = deg G i + (if i = x then 1 else 0) + (if i = y then 1 else 0) := by
  let H := G ⊔ edge x y
  have hH (a b : Fin n) : H.Adj a b ↔ G.Adj a b ∨ (edge x y).Adj a b := Iff.rfl
  change deg H i = _
  clear_value H
  rw [kyDeg,kyDeg]
  by_cases hx : i = x
  · subst i
    have he : H.neighborFinset x = insert y (G.neighborFinset x) := by
      ext j
      simp [hH,edge_adj,hne, or_comm]
      grind
    rw [he,card_insert_of_notMem (by simpa using hn)]
    simp [hne]
  by_cases hy : i = y
  · subst i
    have he : H.neighborFinset y = insert x (G.neighborFinset y) := by
      ext j
      simp [hH,edge_adj,hne.symm,or_comm]
      grind
    rw [he,card_insert_of_notMem (by simpa using (show ¬G.Adj y x from fun h => hn h.symm))]
    simp [hne.symm]
  have he : H.neighborFinset i = G.neighborFinset i := by
    ext j
    simp [hH,edge_adj,hx,hy]
  simp [he,hx,hy]

theorem kyMinus {n : ℕ} {G : Net n} {u v : Fin n} (h : G.Adj u v) (i : Fin n) :
    deg G i = deg (kyDel G u v) i + (if i = u then 1 else 0) + (if i = v then 1 else 0) := by
  have h' : ¬ (kyDel G u v).Adj u v := by simp [kyDel]
  have he : kyDel G u v ⊔ edge u v = G := by
    ext a b
    simp only [kyDel,sup_adj,edge_adj,deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff]
    have hn := h.ne
    have hm := h.symm
    grind
  exact (congrArg (fun H => deg H i) he.symm).trans (kyPlus h.ne h' i)

theorem kyDef {n d : ℕ} {G : Net n} (hd : ∀ i, deg G i ≤ d) (hev : Even (n*d))
    (x : Fin n) (hx : deg G x < d) :
    ∃ y, ∀ i, deg G i + (if i = x then 1 else 0) + (if i = y then 1 else 0) ≤ d := by
  have hle (i : Fin n) : deg G i + (if i = x then 1 else 0) ≤ d := by
    by_cases h : i = x
    · subst i; simp; omega
    · simpa [h] using hd i
  by_cases ht : ∃ i, deg G i + (if i = x then 1 else 0) < d
  · obtain ⟨y,hy⟩ := ht
    use y
    intro i
    by_cases h : i = y
    · subst i; simp only [ite_true]; omega
    · simpa [h] using hle i
  push Not at ht
  have he : ∑ i, (deg G i + (if i = x then 1 else 0)) = ∑ _i : Fin n, d :=
    sum_congr rfl (fun i _ => (hle i).antisymm (ht i))
  have hs : ∑ i, deg G i = 2 * G.edgeFinset.card := by
    simp only [kyDeg,card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges]
  simp [sum_add_distrib,hs] at he
  obtain ⟨k,hk⟩ := hev
  omega

theorem kyAway {n g : ℕ} (hg : 2 ≤ g) {G : Net n} {x y : Fin n}
    (h : (g:ℕ∞) ≤ G.edist x y) : x ≠ y ∧ ¬ G.Adj x y := by
  have h1 : (1:ℕ∞) < g := by exact_mod_cast (show 1 < g by omega)
  have hn := not_le.mpr (h1.trans_le h)
  rw [edist_le_one_iff_adj_or_eq] at hn
  exact ⟨fun he => hn (.inr he), fun he => hn (.inl he)⟩

theorem kyMax {n d g : ℕ} (hd0 : 2 ≤ d) (hg : 2 ≤ g) (hev : Even (n*d))
    (hn : 2*(d+1)^(g+1) < n) :
    ∃ G : Net n, regular G d ∧ (g:ℕ∞)+1 ≤ G.egirth := by
  let S : Finset (Net n) := univ.filter (fun H =>
    (∀ i, deg H i ≤ d) ∧ (g:ℕ∞)+1 ≤ H.egirth)
  have hs : S.Nonempty := by
    refine ⟨⊥,mem_filter.mpr ⟨mem_univ _,fun i => ?_,by simp⟩⟩
    simp [kyDeg]
  obtain ⟨G,hG,hmax⟩ := exists_max_image S (fun H => ∑ i, deg H i) hs
  obtain ⟨hd,hgir⟩ := (mem_filter.mp hG).2
  refine ⟨G,?_,hgir⟩
  intro x
  apply le_antisymm (hd x)
  by_contra! hx
  obtain ⟨y,hy⟩ := kyDef hd hev x hx
  obtain ⟨u,hxu,hyu⟩ := kyRemote hd x y hn
  have hxg : (g:ℕ∞) ≤ G.edist x u := (le_self_add.trans hxu.le)
  obtain ⟨hxu',hnx⟩ := kyAway hg hxg
  have hdu : deg G u = d := by
    apply le_antisymm (hd u)
    by_contra! hu
    have hle (i : Fin n) : deg (G ⊔ edge x u) i ≤ d := by
      rw [kyPlus hxu' hnx]
      have hi := hd i
      split_ifs with a b <;> subst_vars <;> omega
    have he := hmax _ (mem_filter.mpr ⟨mem_univ _,hle,kyAdd hgir hxg⟩)
    simp only [kyPlus hxu' hnx,sum_add_distrib] at he
    simp at he
  have hnu : (G.neighborFinset u).Nonempty := card_pos.mp (by rw [← kyDeg,hdu]; omega)
  obtain ⟨v,hv⟩ := hnu
  have huv := (G.mem_neighborFinset u v).mp hv
  let H := kyDel G u v
  have hHG : H ≤ G := fun _ _ h => (deleteEdges_adj.mp h).1
  have hsep (w : Fin n) (hw : (g:ℕ∞)+1 < G.edist w u) :
      (g:ℕ∞) ≤ H.edist w v := by
    refine le_trans ?_ (edist_anti hHG)
    by_contra! hlt
    have ht : G.edist w u ≤ G.edist w v + G.edist v u := SimpleGraph.edist_triangle
    rw [edist_eq_one_iff_adj.mpr huv.symm] at ht
    exact hw.not_ge (ht.trans (add_le_add_left hlt.le _))
  have hH : (g:ℕ∞)+1 ≤ H.egirth := hgir.trans (egirth_anti hHG)
  have hxH := hxg.trans (edist_anti hHG)
  have hvH : (g:ℕ∞) ≤ H.edist u v := kyDelDist hgir huv
  have hyH := kyFar (hsep x hxu) hvH (hsep y hyu)
  let J := (H ⊔ edge x u) ⊔ edge y v
  have hj : (g:ℕ∞)+1 ≤ J.egirth := kyAdd (kyAdd hH hxH) hyH
  have he (i : Fin n) : deg J i =
      deg G i + (if i = x then 1 else 0) + (if i = y then 1 else 0) := by
    obtain ⟨he1,he2⟩ := kyAway hg hyH
    unfold J
    rw [kyPlus he1 he2,kyPlus hxu' (fun h => hnx (hHG h)),kyMinus huv]
    unfold H
    omega
  have hle (i : Fin n) : deg J i ≤ d := (he i).trans_le (hy i)
  have he' := hmax J (mem_filter.mpr ⟨mem_univ _,hle,hj⟩)
  simp only [he,sum_add_distrib] at he'
  simp at he'

-- [REPAIR] L3059-3066 states one event for all x simultaneously. L3115-3127 estimates the probability only for a fixed x. Our argument concerns the simultaneous assertion, not the fixed-vertex estimate.
-- [REPAIR] L3112 specifies independent oriented edge draws. Repetitions are allowed. If w chosen draws coincide, their common first vertex has distance zero from all w endpoints.
-- [REPAIR] L3044 informally says at most w. L3066 instead requires strictly fewer than w, and L3124 tests failure at at least w. The witness does not contradict the informal non-strict threshold.
-- [REPAIR] L2963-2966 use vertex 1. We take o=0 under zero-based indexing. The explicit family uses w=8, d=2^140, alpha=5, delta=1/16 and kappa=1/1000 with even n*d as required at L1355-1363.
-- We construct arbitrarily large simple regular graphs whose radius R balls are trees, so the witness graphs satisfy even a zero excess assumption.
theorem refute_claim_20 : ¬ claim_20 := by
  intro h
  obtain ⟨p,hp,hd,hw,hwd,hlarge⟩ := kyLarge
  obtain ⟨N,hN⟩ := h p hp 1 one_pos
  obtain ⟨n,hn,hn2,hdn,hev,hs,hsize,he⟩ := hlarge N
  let g := 2*p.R n+1
  have hg : 2 ≤ g := by
    have hs' : 0 < p.start n := by
      have h8 : 8 ≤ p.d := hp.2.2.1.trans hwd
      have h8r : (8:ℝ) ≤ p.d := by exact_mod_cast h8
      have hnr : (8:ℝ) < n := by exact_mod_cast (h8.trans_lt hdn)
      apply Nat.ceil_pos.mpr
      apply mul_pos (by linarith [hp.1.1])
      apply Real.logb_pos (by linarith : 1 < (p.d:ℝ)-1)
      exact (Real.lt_log_iff_exp_lt (by linarith : 0 < (n:ℝ))).mpr (by linarith [Real.exp_one_lt_d9])
    unfold g
    omega
  obtain ⟨G,hr,hg'⟩ := kyMax (g:=g) hd hg hev hsize
  have hball (r : ℕ) (hle : r ≤ p.R n) (x : Fin n) :
      (ballG G x r).IsAcyclic ∧ p.d ≤ (boundaryE G (ballV G x r)).ncard := by
    apply kyBall hr hd x
    refine le_trans ?_ hg'
    exact_mod_cast (show 2*r+2 ≤ g+1 by unfold g; omega)
  have hb : p.bar G := by
    refine ⟨hr, ?_, ?_⟩
    · intro x
      exact ⟨_,le_rfl,(hball _ le_rfl x).1,by simp, by simp⟩
    · have hz : {x | ¬ (ballG G x (p.R n)).IsAcyclic} = ∅ :=
        Set.eq_empty_of_forall_notMem (fun x hx => hx (hball _ le_rfl x).1)
      rw [hz, Set.ncard_empty, Nat.cast_zero]
      positivity
  let o : Fin n := ⟨0,by omega⟩
  obtain ⟨hne,hb'⟩ := hN n hn hn2 hdn hev G o (p.start n) ⟨le_rfl,by omega⟩ hb
  have hx := kyChance (o:=o) (p:=p) hr hw (hwd.trans (hball _ hs o).2) hne
  exact he.not_ge (hx.trans (mul_le_mul_of_nonneg_right hb' (by positivity)))

end Sub.S11083
