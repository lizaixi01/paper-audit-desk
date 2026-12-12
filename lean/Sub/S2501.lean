import Audit.A2192

set_option autoImplicit false

namespace Sub.S2501

open Audit.A2192 Classical

private lemma path_length_eq_dist {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (u v : V)
    (q : T.Path u v) : (q : T.Walk u v).length = T.dist u v := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist u v
  have hsub : p.bypass.length ≤ p.length := by
    have hs := p.support_bypass_sublist_support.length_le
    rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_support] at hs
    omega
  have hq : q = p.toPath := (hT.isAcyclic.subsingleton_path u v).elim q p.toPath
  have hle : T.dist u v ≤ (q : T.Walk u v).length := T.dist_le q.1
  rw [hq] at hle ⊢
  change T.dist u v ≤ p.bypass.length at hle
  change p.bypass.length = T.dist u v
  omega

private lemma tree_adj_dist_cases {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (root u w : V) (p : T.Path root u) (hadj : T.Adj u w) :
    (w ∈ (p : T.Walk root u).support ∧ T.dist root w + 1 = T.dist root u ∧
      (∀ w', T.Adj u w' → T.dist root w' < T.dist root u → w' = w)) ∨
    (w ∉ (p : T.Walk root u).support ∧ T.dist root w = T.dist root u + 1) := by
  by_cases hw : w ∈ (p : T.Walk root u).support
  · left
    have hrev_supp : w ∈ (p : T.Walk root u).reverse.support := by simpa using hw
    have hw_snd : w = (p : T.Walk root u).reverse.snd :=
      hT.isAcyclic.eq_snd_of_adj_start p.2.reverse hadj hrev_supp
    have hplen : (p : T.Walk root u).length = T.dist root u := path_length_eq_dist T hT root u p
    have hne : u ≠ root := by
      intro hu
      have hnil : (p : T.Walk root u) = hu ▸ SimpleGraph.Walk.nil := by
        cases hu
        exact congrArg Subtype.val ((hT.isAcyclic.subsingleton_path _ _).elim p SimpleGraph.Path.nil)
      subst hu
      rw [hnil] at hw
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      exact hadj.ne hw.symm
    cases hrev : (p : T.Walk root u).reverse with
    | nil => exact absurd rfl hne
    | @cons _ b _ hadjb q' =>
      have hqsnd : (p : T.Walk root u).reverse.snd = b := by simp [hrev]
      have hwb : w = b := hw_snd.trans hqsnd
      subst hwb
      have hq'path : q'.IsPath := by
        have hp_rev : (p : T.Walk root u).reverse.IsPath := p.2.reverse
        rw [hrev] at hp_rev
        exact hp_rev.of_cons
      have hq'len : q'.length = T.dist root w := by
        simpa using path_length_eq_dist T hT root w ⟨q'.reverse, hq'path.reverse⟩
      have hrev_len : (p : T.Walk root u).reverse.length = T.dist root u := by simpa using hplen
      rw [hrev, SimpleGraph.Walk.length_cons] at hrev_len
      refine ⟨hw, by omega, ?_⟩
      intro w' hadj' hw'lt
      by_cases hw'supp : w' ∈ (p : T.Walk root u).support
      · have hw'snd : w' = (p : T.Walk root u).reverse.snd :=
          hT.isAcyclic.eq_snd_of_adj_start p.2.reverse hadj' (by simpa using hw'supp)
        exact hw'snd.trans hw_snd.symm
      · have hcat : T.dist root w' = T.dist root u + 1 := by
          have := path_length_eq_dist T hT root w' ⟨(p : T.Walk root u).concat hadj', p.2.concat hw'supp hadj'⟩
          simpa [hplen] using this.symm
        omega
  · right
    have hplen : (p : T.Walk root u).length = T.dist root u := path_length_eq_dist T hT root u p
    have hcat : T.dist root w = T.dist root u + 1 := by
      have := path_length_eq_dist T hT root w ⟨(p : T.Walk root u).concat hadj, p.2.concat hw hadj⟩
      simpa [hplen] using this.symm
    exact ⟨hw, hcat⟩

private lemma tree_parent_unique {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (root u : V) (hpos : 0 < T.dist root u) :
    ∃! w : V, T.Adj u w ∧ T.dist root w + 1 = T.dist root u := by
  obtain ⟨p0, hp0⟩ := hT.connected.exists_walk_length_eq_dist root u
  let p : T.Path root u := p0.toPath
  have hplen : (p : T.Walk root u).length = T.dist root u := path_length_eq_dist T hT root u p
  have hne : u ≠ root := by
    rintro rfl
    simp at hpos
  cases hrev : (p : T.Walk root u).reverse with
  | nil => exact absurd rfl hne
  | @cons _ w _ hadjw q' =>
    have hq'path : q'.IsPath := by
      have hp_rev : (p : T.Walk root u).reverse.IsPath := p.2.reverse
      rw [hrev] at hp_rev
      exact hp_rev.of_cons
    have hq'len : q'.length = T.dist root w := by
      simpa using path_length_eq_dist T hT root w ⟨q'.reverse, hq'path.reverse⟩
    have hrev_len : (p : T.Walk root u).reverse.length = T.dist root u := by simpa using hplen
    rw [hrev, SimpleGraph.Walk.length_cons] at hrev_len
    have hwdist : T.dist root w + 1 = T.dist root u := by omega
    refine ⟨w, ⟨hadjw, hwdist⟩, ?_⟩
    rintro w' ⟨hadj', hw'dist⟩
    rcases tree_adj_dist_cases T hT root u w p hadjw with ⟨_, _, huniq⟩ | ⟨_, hgt⟩
    · exact huniq w' hadj' (by omega)
    · omega

private lemma tree_exists_dist_le {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (root v0 : V) {t : ℕ} (ht : t ≤ T.dist root v0) :
    ∃ v : V, T.dist root v = t := by
  obtain ⟨p0, _⟩ := hT.connected.exists_walk_length_eq_dist root v0
  let p : T.Path root v0 := p0.toPath
  have hplen : (p : T.Walk root v0).length = T.dist root v0 := path_length_eq_dist T hT root v0 p
  refine ⟨(p : T.Walk root v0).getVert t, ?_⟩
  have hlen : ((p : T.Walk root v0).take t).length = t := by
    rw [SimpleGraph.Walk.take_length, hplen, min_eq_left ht]
  have htakePath : ((p : T.Walk root v0).take t).IsPath := p.2.take t
  have hdist := path_length_eq_dist T hT root ((p : T.Walk root v0).getVert t)
    ⟨(p : T.Walk root v0).take t, htakePath⟩
  simpa [hlen] using hdist.symm

private lemma levelCount_pos {n k : ℕ} {T : SimpleGraph (Fin n)} {root : Fin n} {d : Fin k → ℕ}
    (hG : IsGenBetheTree T root k d) (j : ℕ) (hj : j < k) :
    0 < levelCount T root k j := by
  rcases hG with ⟨hk, hT, _, ⟨v0, hv0⟩, _⟩
  have ht : k - 1 - j ≤ T.dist root v0 := by omega
  obtain ⟨v, hv⟩ := tree_exists_dist_le T hT root v0 ht
  exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩

private lemma d_zero_eq_one {n k : ℕ} {T : SimpleGraph (Fin n)} {root : Fin n} {d : Fin k → ℕ}
    (hG : IsGenBetheTree T root k d) :
    d ⟨0, by rcases hG with ⟨hk, _⟩; omega⟩ = 1 := by
  rcases hG with ⟨hk, hT, hdist_lt, ⟨v0, hv0⟩, hdeg⟩
  have hpos : 0 < T.dist root v0 := by omega
  obtain ⟨w, ⟨hadjw, hwdist⟩, huniq⟩ := tree_parent_unique T hT root v0 hpos
  obtain ⟨p0, _⟩ := hT.connected.exists_walk_length_eq_dist root v0
  let p : T.Path root v0 := p0.toPath
  have hns : T.neighborFinset v0 = {w} := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    constructor
    · intro hx
      rcases tree_adj_dist_cases T hT root v0 x p hx with ⟨_, hlt, _⟩ | ⟨_, hgt⟩
      · exact huniq x ⟨hx, by omega⟩
      · have := hdist_lt x
        omega
    · rintro rfl
      exact hadjw
  have hdeg_eq : T.degree v0 = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hns, Finset.card_singleton]
  have hk0 : k - 1 - T.dist root v0 < k := by omega
  have hd0 := hdeg v0 hk0
  have hidx : (⟨k - 1 - T.dist root v0, hk0⟩ : Fin k) = ⟨0, by omega⟩ := by
    ext; simp [hv0]
  rw [hidx] at hd0
  omega

private lemma levelCount_succ_eq {n k : ℕ} {T : SimpleGraph (Fin n)} {root : Fin n} {d : Fin k → ℕ}
    (hG : IsGenBetheTree T root k d) (j : ℕ) (hj : j + 1 < k) :
    levelCount T root k j = levelCount T root k (j + 1) *
      (if j + 1 = k - 1 then d ⟨j + 1, hj⟩ else d ⟨j + 1, hj⟩ - 1) ∧
    (j + 1 ≠ k - 1 → 1 ≤ d ⟨j + 1, hj⟩) := by
  rcases hG with ⟨hk, hT, hdist_lt, ⟨v0, hv0⟩, hdeg⟩
  let t_child := k - 1 - j
  let t_par := k - 1 - (j + 1)
  have ht_rel : t_par + 1 = t_child := by omega
  have ht_child_pos : 0 < t_child := by omega
  let E : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun q => T.dist root q.1 = t_par ∧ T.dist root q.2 = t_child ∧ T.Adj q.1 q.2)
  let L_child : Finset (Fin n) := Finset.univ.filter (fun v => T.dist root v = t_child)
  let L_par : Finset (Fin n) := Finset.univ.filter (fun u => T.dist root u = t_par)
  -- Count E by second coordinate
  have hE_child : E.card = L_child.card := by
    have hmap : E = L_child.biUnion (fun v =>
        Finset.univ.filter (fun q : Fin n × Fin n => q.2 = v ∧ T.dist root q.1 = t_par ∧ T.Adj q.1 v)) := by
      ext q
      simp only [E, L_child, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨q.2, h2, rfl, h1, h3⟩
      · rintro ⟨v, hv, rfl, h1, h3⟩
        exact ⟨h1, hv, h3⟩
    rw [hmap]
    rw [Finset.card_biUnion (fun x _ y _ hxy => Finset.disjoint_left.mpr fun q hqx hqy => by
      simp only [Finset.mem_filter] at hqx hqy
      exact hxy (hqx.2.1.symm.trans hqy.2.1))]
    trans ∑ v ∈ L_child, 1
    · refine Finset.sum_congr rfl fun v hv => ?_
      have hvdist : T.dist root v = t_child := (Finset.mem_filter.mp hv).2
      obtain ⟨u, ⟨hadj, hudist⟩, huniq⟩ := tree_parent_unique T hT root v (by omega)
      rw [Finset.card_eq_one]
      refine ⟨(u, v), ?_⟩
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hq2, hq1, hqadj⟩
        refine Prod.ext ?_ hq2
        have hq1' : T.dist root q.1 = t_par := hq1
        exact huniq q.1 ⟨hqadj.symm, by dsimp [t_par] at hq1'; omega⟩
      · rintro rfl
        refine ⟨rfl, ?_, hadj.symm⟩
        dsimp [t_par]
        omega
    · simp
  -- Count E by first coordinate
  have hd_ge_one : j + 1 ≠ k - 1 → 1 ≤ d ⟨j + 1, hj⟩ := by
    intro hne
    have hpos_par : 0 < levelCount T root k (j + 1) := levelCount_pos ⟨hk, hT, hdist_lt, ⟨v0, hv0⟩, hdeg⟩ (j + 1) hj
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos_par
    have hudist : T.dist root u = t_par := (Finset.mem_filter.mp hu).2
    have hupos : 0 < T.dist root u := by omega
    obtain ⟨w, ⟨hadjw, _⟩, _⟩ := tree_parent_unique T hT root u hupos
    have hdeg_pos : 0 < T.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
      exact ⟨w, (SimpleGraph.mem_neighborFinset T u w).mpr hadjw⟩
    have hk_u : k - 1 - T.dist root u < k := by omega
    have hdu := hdeg u hk_u
    have hidx : (⟨k - 1 - T.dist root u, hk_u⟩ : Fin k) = ⟨j + 1, hj⟩ := by
      ext; simp [hudist]; omega
    rw [hidx] at hdu
    omega
  have hE_par : E.card = L_par.card * (if j + 1 = k - 1 then d ⟨j + 1, hj⟩ else d ⟨j + 1, hj⟩ - 1) := by
    have hmap : E = L_par.biUnion (fun u =>
        Finset.univ.filter (fun q : Fin n × Fin n => q.1 = u ∧ T.dist root q.2 = t_child ∧ T.Adj u q.2)) := by
      ext q
      simp only [E, L_par, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨q.1, h1, rfl, h2, h3⟩
      · rintro ⟨u, hu, rfl, h2, h3⟩
        exact ⟨hu, h2, h3⟩
    rw [hmap]
    rw [Finset.card_biUnion (fun x _ y _ hxy => Finset.disjoint_left.mpr fun q hqx hqy => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hqx hqy
      exact hxy (hqx.1.symm.trans hqy.1))]
    trans ∑ u ∈ L_par, (if j + 1 = k - 1 then d ⟨j + 1, hj⟩ else d ⟨j + 1, hj⟩ - 1)
    · refine Finset.sum_congr rfl fun u hu => ?_
      have hudist : T.dist root u = t_par := (Finset.mem_filter.mp hu).2
      have hk_u : k - 1 - T.dist root u < k := by omega
      have hdu := hdeg u hk_u
      have hidx : (⟨k - 1 - T.dist root u, hk_u⟩ : Fin k) = ⟨j + 1, hj⟩ := by
        ext; simp [hudist]; omega
      rw [hidx] at hdu
      obtain ⟨p0, _⟩ := hT.connected.exists_walk_length_eq_dist root u
      let p : T.Path root u := p0.toPath
      have hfib : (Finset.univ.filter (fun q : Fin n × Fin n => q.1 = u ∧ T.dist root q.2 = t_child ∧ T.Adj u q.2)).card =
          ((T.neighborFinset u).filter (fun v => T.dist root v = t_child)).card := by
        refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset] at hq ⊢
          exact ⟨hq.2.2, hq.2.1⟩
        · intro q1 hq1 q2 hq2 hqeq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
          exact Prod.ext (hq1.1.trans hq2.1.symm) hqeq
        · intro v hv
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hv
          exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hv.2, hv.1⟩, rfl⟩
      rw [hfib]
      split_ifs with htop
      · have hdist_u0 : T.dist root u = 0 := by dsimp [t_par] at hudist; omega
        have hsub : (T.neighborFinset u).filter (fun v => T.dist root v = t_child) = T.neighborFinset u := by
          ext v
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
          intro hadjv
          rcases tree_adj_dist_cases T hT root u v p hadjv with ⟨_, hlt, _⟩ | ⟨_, hgt⟩
          · omega
          · dsimp [t_child]; omega
        rw [hsub, SimpleGraph.card_neighborFinset_eq_degree, hdu]
      · have hupos : 0 < T.dist root u := by omega
        obtain ⟨w, ⟨hadjw, hwdist⟩, huniq⟩ := tree_parent_unique T hT root u hupos
        have hsplit : T.neighborFinset u = insert w ((T.neighborFinset u).filter (fun v => T.dist root v = t_child)) := by
          ext v
          simp only [Finset.mem_insert, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          constructor
          · intro hadjv
            rcases tree_adj_dist_cases T hT root u v p hadjv with ⟨_, hlt, _⟩ | ⟨_, hgt⟩
            · left; exact huniq v ⟨hadjv, by omega⟩
            · right; exact ⟨hadjv, by omega⟩
          · rintro (rfl | ⟨hadjv, _⟩)
            · exact hadjw
            · exact hadjv
        have hw_not_mem : w ∉ (T.neighborFinset u).filter (fun v => T.dist root v = t_child) := by
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, not_and]
          intro _
          omega
        have hcard := congrArg Finset.card hsplit
        rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_insert_of_notMem hw_not_mem, hdu] at hcard
        omega
    · simp [Finset.sum_const, smul_eq_mul]
  refine ⟨?_, hd_ge_one⟩
  have h1 : levelCount T root k j = L_child.card := rfl
  have h2 : levelCount T root k (j + 1) = L_par.card := rfl
  rw [h1, h2, ← hE_child, hE_par]

private lemma m_eq {n k : ℕ} {T : SimpleGraph (Fin n)} {root : Fin n} {d : Fin k → ℕ}
    (hG : IsGenBetheTree T root k d) (j : ℕ) (hj : j + 1 < k) :
    ((levelCount T root k j : ℝ) / (levelCount T root k (j + 1) : ℝ)) =
      if j + 1 = k - 1 then (d ⟨j + 1, hj⟩ : ℝ) else (d ⟨j + 1, hj⟩ : ℝ) - 1 := by
  obtain ⟨hcnt, hge⟩ := levelCount_succ_eq hG j hj
  have hpos : (0 : ℝ) < (levelCount T root k (j + 1) : ℝ) := by
    exact_mod_cast levelCount_pos hG (j + 1) hj
  have hne : (levelCount T root k (j + 1) : ℝ) ≠ 0 := ne_of_gt hpos
  rw [hcnt]
  push_cast
  rw [mul_div_cancel_left₀ _ hne]
  split_ifs with htop
  · rfl
  · have h1 : 1 ≤ d ⟨j + 1, hj⟩ := hge htop
    rw [Nat.cast_sub h1, Nat.cast_one]

private lemma tridiagT_submatrix {k : ℕ} {d : Fin k → ℕ} {α : ℝ} (j : ℕ) :
    (tridiagT k d α (j + 1)).submatrix Fin.castSucc Fin.castSucc = tridiagT k d α j := by
  ext r c
  simp [tridiagT, Matrix.submatrix_apply]

private lemma charmatrix_submatrix_castSucc {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (M.charmatrix).submatrix Fin.castSucc Fin.castSucc = (M.submatrix Fin.castSucc Fin.castSucc).charmatrix := by
  ext r c
  by_cases h : r = c
  · subst h
    simp [Matrix.charmatrix_apply_eq, Matrix.submatrix_apply]
  · have h' : r.castSucc ≠ c.castSucc := fun hq => h (Fin.castSucc_inj.mp hq)
    simp [h, h', Matrix.submatrix_apply]

private lemma tridiagT_charpoly_rec {k : ℕ} {d : Fin k → ℕ} {α : ℝ} (j : ℕ) (hj : j + 1 < k) :
    (tridiagT k d α (j + 2)).charpoly =
      (Polynomial.X - Polynomial.C (α * (d ⟨j + 1, hj⟩ : ℝ))) *
        (tridiagT k d α (j + 1)).charpoly -
      Polynomial.C (((if j + 1 = k - 1
          then (1 - α) * Real.sqrt (d ⟨j + 1, hj⟩ : ℝ)
          else (1 - α) * Real.sqrt ((d ⟨j + 1, hj⟩ : ℝ) - 1)) ^ 2)) *
        (tridiagT k d α j).charpoly := by
  let M := tridiagT k d α (j + 2)
  let A := M.charmatrix
  let t : ℝ := if j + 1 = k - 1
    then (1 - α) * Real.sqrt (d ⟨j + 1, hj⟩ : ℝ)
    else (1 - α) * Real.sqrt ((d ⟨j + 1, hj⟩ : ℝ) - 1)
  have hchar : (tridiagT k d α (j + 2)).charpoly = A.det := rfl
  rw [hchar, Matrix.det_succ_row A (Fin.last (j + 1))]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  -- Zero out columns 0..j-1
  have hzero_col : ∀ c : Fin j, A (Fin.last (j + 1)) c.castSucc.castSucc = 0 := by
    intro c
    have hcval : c.castSucc.castSucc.val + 1 < (Fin.last (j + 1)).val := by simp [Fin.val_last]
    have hM0 : M (Fin.last (j + 1)) c.castSucc.castSucc = 0 := by
      simp only [M, tridiagT, Matrix.of_apply, Fin.val_last, Fin.val_castSucc]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [show A (Fin.last (j + 1)) c.castSucc.castSucc =
        - Polynomial.C (M (Fin.last (j + 1)) c.castSucc.castSucc) from
      Matrix.charmatrix_apply_ne M _ _ (by intro h; have := congrArg Fin.val h; simp at this; omega)]
    rw [hM0, map_zero, neg_zero]
  have hsum0 : (∑ c : Fin j, (-1 : Polynomial ℝ) ^ ((Fin.last (j + 1) : ℕ) + (c.castSucc.castSucc : ℕ)) *
      A (Fin.last (j + 1)) c.castSucc.castSucc *
      (A.submatrix (Fin.last (j + 1)).succAbove c.castSucc.castSucc.succAbove).det) = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [hzero_col c]
    simp
  rw [hsum0, zero_add]
  -- Evaluate last column term c = Fin.last (j + 1)
  have hdiag : A (Fin.last (j + 1)) (Fin.last (j + 1)) =
      Polynomial.X - Polynomial.C (α * (d ⟨j + 1, hj⟩ : ℝ)) := by
    have hMdiag : M (Fin.last (j + 1)) (Fin.last (j + 1)) = α * (d ⟨j + 1, hj⟩ : ℝ) := by
      simp [M, tridiagT, hj]
    rw [show A (Fin.last (j + 1)) (Fin.last (j + 1)) =
        Polynomial.X - Polynomial.C (M (Fin.last (j + 1)) (Fin.last (j + 1))) from
      Matrix.charmatrix_apply_eq M _, hMdiag]
  have hdet_main : (A.submatrix (Fin.last (j + 1)).succAbove (Fin.last (j + 1)).succAbove).det =
      (tridiagT k d α (j + 1)).charpoly := by
    rw [Fin.succAbove_last]
    change (A.submatrix Fin.castSucc Fin.castSucc).det = _
    rw [charmatrix_submatrix_castSucc, tridiagT_submatrix]
    rfl
  have hsign1 : (-1 : Polynomial ℝ) ^ ((Fin.last (j + 1) : ℕ) + (Fin.last (j + 1) : ℕ)) = 1 := by
    rw [Fin.val_last, ← two_mul, pow_mul]
    norm_num
  -- Evaluate subdiagonal column term c = (Fin.last j).castSucc
  have hsub1 : A (Fin.last (j + 1)) (Fin.last j).castSucc = - Polynomial.C t := by
    have hMsub : M (Fin.last (j + 1)) (Fin.last j).castSucc = t := by
      simp only [M, tridiagT, Matrix.of_apply, Fin.val_last, Fin.val_castSucc]
      rw [if_neg (by omega), if_neg (by omega)]
      simp only [↓reduceIte, dif_pos hj]
      rfl
    rw [show A (Fin.last (j + 1)) (Fin.last j).castSucc =
        - Polynomial.C (M (Fin.last (j + 1)) (Fin.last j).castSucc) from
      Matrix.charmatrix_apply_ne M _ _ (by intro h; have := congrArg Fin.val h; simp at this), hMsub]
  -- Expand minor along column Fin.last j
  let B : Matrix (Fin (j + 1)) (Fin (j + 1)) (Polynomial ℝ) :=
    A.submatrix (Fin.last (j + 1)).succAbove ((Fin.last j).castSucc).succAbove
  have hBdet : B.det = (-1 : Polynomial ℝ) ^ ((Fin.last j : ℕ) + (Fin.last j : ℕ)) *
      (- Polynomial.C t) * (tridiagT k d α j).charpoly := by
    rw [Matrix.det_succ_column B (Fin.last j), Fin.sum_univ_castSucc]
    have hzero_row : ∀ r : Fin j, B r.castSucc (Fin.last j) = 0 := by
      intro r
      have hrval : r.castSucc.val + 1 < (Fin.last (j + 1)).val := by simp [Fin.val_last]
      have hsucc : ((Fin.last j).castSucc).succAbove (Fin.last j) = Fin.last (j + 1) := by
        rw [Fin.succAbove_castSucc_self]; rfl
      simp only [B, Matrix.submatrix_apply, Fin.succAbove_last, hsucc]
      have hMr : M r.castSucc.castSucc (Fin.last (j + 1)) = 0 := by
        simp only [M, tridiagT, Matrix.of_apply, Fin.val_last, Fin.val_castSucc]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [show A r.castSucc.castSucc (Fin.last (j + 1)) =
          - Polynomial.C (M r.castSucc.castSucc (Fin.last (j + 1))) from
        Matrix.charmatrix_apply_ne M _ _ (by intro h; have := congrArg Fin.val h; simp at this; omega)]
      rw [hMr, map_zero, neg_zero]
    have hsumr : (∑ r : Fin j, (-1 : Polynomial ℝ) ^ ((r.castSucc : ℕ) + (Fin.last j : ℕ)) *
        B r.castSucc (Fin.last j) * (B.submatrix r.castSucc.succAbove (Fin.last j).succAbove).det) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [hzero_row r]
      simp
    rw [hsumr, zero_add]
    have hBdiag : B (Fin.last j) (Fin.last j) = - Polynomial.C t := by
      have hsucc : ((Fin.last j).castSucc).succAbove (Fin.last j) = Fin.last (j + 1) := by
        rw [Fin.succAbove_castSucc_self]; rfl
      simp only [B, Matrix.submatrix_apply, Fin.succAbove_last, hsucc]
      have hMt : M (Fin.last j).castSucc (Fin.last (j + 1)) = t := by
        simp only [M, tridiagT, Matrix.of_apply, Fin.val_last, Fin.val_castSucc]
        rw [if_neg (by omega)]
        simp only [↓reduceIte, dif_pos hj]
        rfl
      rw [show A (Fin.last j).castSucc (Fin.last (j + 1)) =
          - Polynomial.C (M (Fin.last j).castSucc (Fin.last (j + 1))) from
        Matrix.charmatrix_apply_ne M _ _ (by intro h; have := congrArg Fin.val h; simp at this), hMt]
    have hBminor : (B.submatrix (Fin.last j).succAbove (Fin.last j).succAbove).det =
        (tridiagT k d α j).charpoly := by
      have hBsub : B.submatrix (Fin.last j).succAbove (Fin.last j).succAbove =
          (tridiagT k d α j).charmatrix := by
        ext r c
        have hc1 : ((Fin.last j).castSucc).succAbove c.castSucc = c.castSucc.castSucc :=
          Fin.succAbove_castSucc_of_lt _ _ c.isLt
        simp only [B, Matrix.submatrix_apply, Fin.succAbove_last, hc1]
        by_cases hrc : r = c
        · subst hrc
          simp only [A, Matrix.charmatrix_apply_eq, M, tridiagT, Matrix.of_apply, Fin.val_castSucc]
        · have hrc' : r.castSucc.castSucc ≠ c.castSucc.castSucc :=
            fun hq => hrc (Fin.castSucc_inj.mp (Fin.castSucc_inj.mp hq))
          simp only [A, Matrix.charmatrix_apply_ne _ _ _ hrc', Matrix.charmatrix_apply_ne _ _ _ hrc,
            M, tridiagT, Matrix.of_apply, Fin.val_castSucc]
      rw [hBsub]
      rfl
    rw [hBdiag, hBminor]
  rw [hdiag, hdet_main, hsign1, one_mul, hsub1, hBdet]
  have hsign2 : (-1 : Polynomial ℝ) ^ ((Fin.last (j + 1) : ℕ) + ((Fin.last j).castSucc : ℕ)) *
      (- Polynomial.C t) * ((-1 : Polynomial ℝ) ^ ((Fin.last j : ℕ) + (Fin.last j : ℕ)) * (- Polynomial.C t)) =
      - Polynomial.C (t ^ 2) := by
    rw [Fin.val_last, Fin.val_castSucc, Fin.val_last]
    have hp1 : (-1 : Polynomial ℝ) ^ ((j + 1) + j) = -1 := by
      rw [show (j + 1) + j = 2 * j + 1 by omega, pow_add, pow_mul]
      norm_num
    have hp2 : (-1 : Polynomial ℝ) ^ (j + j) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [hp1, hp2]
    rw [Polynomial.C_pow]
    ring
  calc
    (-1 : Polynomial ℝ) ^ ((Fin.last (j + 1) : ℕ) + ((Fin.last j).castSucc : ℕ)) *
        (- Polynomial.C t) *
        ((-1 : Polynomial ℝ) ^ ((Fin.last j : ℕ) + (Fin.last j : ℕ)) *
          (- Polynomial.C t) * (tridiagT k d α j).charpoly) +
      (Polynomial.X - Polynomial.C (α * (d ⟨j + 1, hj⟩ : ℝ))) * (tridiagT k d α (j + 1)).charpoly
    _ = (Polynomial.X - Polynomial.C (α * (d ⟨j + 1, hj⟩ : ℝ))) * (tridiagT k d α (j + 1)).charpoly +
        ((-1 : Polynomial ℝ) ^ ((Fin.last (j + 1) : ℕ) + ((Fin.last j).castSucc : ℕ)) *
          (- Polynomial.C t) * ((-1 : Polynomial ℝ) ^ ((Fin.last j : ℕ) + (Fin.last j : ℕ)) *
          (- Polynomial.C t))) * (tridiagT k d α j).charpoly := by ring
    _ = (Polynomial.X - Polynomial.C (α * (d ⟨j + 1, hj⟩ : ℝ))) * (tridiagT k d α (j + 1)).charpoly -
        Polynomial.C (t ^ 2) * (tridiagT k d α j).charpoly := by rw [hsign2]; ring

theorem solution : Audit.A2192.claim_5 := by
  intro n k T root d α hG hα0 _ m j
  have hk2 : 2 ≤ k := hG.1
  have hmain : ∀ idx : ℕ, idx ≤ k → (tridiagT k d α idx).charpoly = polyP k d m α idx := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hle
      rcases idx with _ | _ | j'
      · simp [polyP, Matrix.charpoly, Matrix.det_fin_zero]
      · have h0 : tridiagT k d α 1 = Matrix.of (fun _ _ : Fin 1 => α) := by
          ext r c
          have hd0 : d ⟨0, by omega⟩ = 1 := d_zero_eq_one hG
          have hr : r = 0 := Subsingleton.elim r 0
          have hc : c = 0 := Subsingleton.elim c 0
          subst hr hc
          simp [tridiagT, show (0 : ℕ) < k by omega, hd0]
        rw [h0]
        simp only [Matrix.charpoly, polyP]
        rw [Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
        simp
      · have hj'k : j' + 1 < k := by omega
        rw [tridiagT_charpoly_rec j' hj'k]
        rw [ih (j' + 1) (by omega) (by omega), ih j' (by omega) (by omega)]
        simp only [polyP, dif_pos hj'k]
        congr 2
        congr 1
        dsimp only [m]
        rw [m_eq hG j' hj'k]
        obtain ⟨_, hge⟩ := levelCount_succ_eq hG j' hj'k
        split_ifs with htop
        · rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        · have h1 : (0 : ℝ) ≤ (d ⟨j' + 1, hj'k⟩ : ℝ) - 1 := by
            have := hge htop
            have : (1 : ℝ) ≤ (d ⟨j' + 1, hj'k⟩ : ℝ) := by exact_mod_cast this
            linarith
          rw [mul_pow, Real.sq_sqrt h1]
  exact hmain (j.val + 1) (Nat.succ_le_of_lt j.isLt)

end Sub.S2501
