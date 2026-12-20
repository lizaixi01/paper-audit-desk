import Mathlib
import Audit.A2868

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8604

open Audit.A2868
open SimpleGraph

theorem w62_no3 {V : Type*} {G : SimpleGraph V} (hg : (6 : ℕ∞) ≤ G.egirth)
    {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (a1 : G.Adj x y) (a2 : G.Adj y z) (a3 : G.Adj z x) : False := by
  let w : G.Walk x x := Walk.cons a1 (Walk.cons a2 (Walk.cons a3 Walk.nil))
  have hc : w.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    constructor
    · exact Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [Ne.symm hxz]))
        (by simp [hyz, Ne.symm hxy])
    · simp [Walk.edges_cons, Walk.edges_nil, Sym2.eq, hxy, hxz, hyz]
  have hle := hc.egirth_le_length
  have hlen : w.length = 3 := rfl
  rw [hlen] at hle
  have h6 : (6 : ℕ∞) ≤ 3 := le_trans hg hle
  norm_num at h6

theorem w62_no4 {V : Type*} {G : SimpleGraph V} (hg : (6 : ℕ∞) ≤ G.egirth)
    {x y z w : V} (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (a1 : G.Adj x y) (a2 : G.Adj y z) (a3 : G.Adj z w) (a4 : G.Adj w x) : False := by
  let p : G.Walk x x := Walk.cons a1 (Walk.cons a2 (Walk.cons a3 (Walk.cons a4 Walk.nil)))
  have hc : p.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    constructor
    · exact Walk.IsPath.cons
        (Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [Ne.symm hxw]))
          (by simp [hzw, Ne.symm hxz]))
        (by simp [hyz, hyw, Ne.symm hxy])
    · simp [Walk.edges_cons, Walk.edges_nil, Sym2.eq, hxy, hxz, hxw, hyz, hyw, hzw]
  have hle := hc.egirth_le_length
  have hlen : p.length = 4 := rfl
  rw [hlen] at hle
  have h6 : (6 : ℕ∞) ≤ 4 := le_trans hg hle
  norm_num at h6

theorem w62_no5 {V : Type*} {G : SimpleGraph V} (hg : (6 : ℕ∞) ≤ G.egirth)
    {x y z w u : V} (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hxu : x ≠ u)
    (hyz : y ≠ z) (hyw : y ≠ w) (hyu : y ≠ u) (hzw : z ≠ w) (hzu : z ≠ u) (hwu : w ≠ u)
    (a1 : G.Adj x y) (a2 : G.Adj y z) (a3 : G.Adj z w) (a4 : G.Adj w u)
    (a5 : G.Adj u x) : False := by
  let p : G.Walk x x :=
    Walk.cons a1 (Walk.cons a2 (Walk.cons a3 (Walk.cons a4 (Walk.cons a5 Walk.nil))))
  have hc : p.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    constructor
    · exact Walk.IsPath.cons
        (Walk.IsPath.cons
          (Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [Ne.symm hxu]))
            (by simp [hwu, Ne.symm hxw]))
          (by simp [hzw, hzu, Ne.symm hxz]))
        (by simp [hyz, hyw, hyu, Ne.symm hxy])
    · simp [Walk.edges_cons, Walk.edges_nil, Sym2.eq, hxy, hxz, hxw, hxu, hyz, hyw, hyu,
        hzw, hzu, hwu]
  have hle := hc.egirth_le_length
  have hlen : p.length = 5 := rfl
  rw [hlen] at hle
  have h6 : (6 : ℕ∞) ≤ 5 := le_trans hg hle
  norm_num at h6

theorem w62_far {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hg : (6 : ℕ∞) ≤ G.egirth) (hfin : G.egirth ≠ ⊤) (v : V) :
    ∃ f : V, f ≠ v ∧ ¬ G.Adj v f ∧ ¬ ∃ a : V, G.Adj v a ∧ G.Adj a f := by
  classical
  by_contra hcon
  push_neg at hcon
  let lev : V → ℕ := fun f => if f = v then 0 else if G.Adj v f then 1 else 2
  have lev_eq : ∀ f : V, lev f = if f = v then 0 else if G.Adj v f then 1 else 2 :=
    fun f => rfl
  have lev_le : ∀ f : V, lev f ≤ 2 := by
    intro f
    rw [lev_eq]
    split_ifs <;> omega
  have lev_v : lev v = 0 := by simp [lev_eq]
  have lev_of_adj : ∀ {f : V}, G.Adj v f → lev f = 1 := by
    intro f hf
    rw [lev_eq, if_neg (hf.symm.ne), if_pos hf]
  have lev_eq_zero : ∀ {f : V}, lev f = 0 → f = v := by
    intro f hf
    by_contra hne
    rw [lev_eq, if_neg hne] at hf
    split_ifs at hf
  have lev_eq_one : ∀ {f : V}, lev f = 1 → G.Adj v f := by
    intro f hf
    by_contra hna
    rw [lev_eq] at hf
    by_cases hfv : f = v
    · rw [if_pos hfv] at hf
      omega
    · rw [if_neg hfv, if_neg hna] at hf
      omega
  have lev_eq_two : ∀ {f : V}, lev f = 2 →
      f ≠ v ∧ ¬ G.Adj v f ∧ ∃ a : V, G.Adj v a ∧ G.Adj a f := by
    intro f hf
    have hfv : f ≠ v := by
      intro h
      rw [h, lev_v] at hf
      omega
    have hna : ¬ G.Adj v f := by
      intro h
      rw [lev_of_adj h] at hf
      omega
    exact ⟨hfv, hna, hcon f hfv hna⟩
  have cat : ∀ f : V, f = v ∨ G.Adj v f ∨
      (f ≠ v ∧ ¬ G.Adj v f ∧ ∃ a : V, G.Adj v a ∧ G.Adj a f) := by
    intro f
    by_cases hfv : f = v
    · exact Or.inl hfv
    by_cases hadj : G.Adj v f
    · exact Or.inr (Or.inl hadj)
    · exact Or.inr (Or.inr ⟨hfv, hadj, hcon f hfv hadj⟩)
  have lev_of_cat2 : ∀ {f : V}, f ≠ v → ¬ G.Adj v f → lev f = 2 := by
    intro f h1 h2
    rw [lev_eq, if_neg h1, if_neg h2]
  have adj_lev_ne : ∀ {x y : V}, G.Adj x y → lev x ≠ lev y := by
    intro x y hxy heq
    rcases cat x with rfl | hx1 | ⟨hxv, hxn, a, ha1, ha2⟩ <;>
      rcases cat y with rfl | hy1 | ⟨hyv, hyn, b, hb1, hb2⟩
    · exact G.irrefl hxy
    · rw [lev_v, lev_of_adj hy1] at heq
      omega
    · rw [lev_v, lev_of_cat2 hyv hyn] at heq
      omega
    · rw [lev_of_adj hx1, lev_v] at heq
      omega
    · exact w62_no3 hg (hx1.ne) (hy1.ne) (hxy.ne) hx1 hxy hy1.symm
    · rw [lev_of_adj hx1, lev_of_cat2 hyv hyn] at heq
      omega
    · rw [lev_of_cat2 hxv hxn, lev_v] at heq
      omega
    · rw [lev_of_cat2 hxv hxn, lev_of_adj hy1] at heq
      omega
    · by_cases hab : a = b
      · subst hab
        exact w62_no3 hg (ha2.ne) (hb2.ne) (hxy.ne) ha2 hxy hb2.symm
      · have hxb : x ≠ b := by
          intro h
          apply hxn
          rw [h]
          exact hb1
        have hay : a ≠ y := by
          intro h
          apply hyn
          rw [← h]
          exact ha1
        exact w62_no5 hg (ha2.symm.ne) hxv hxb (hxy.ne)
          (ha1.symm.ne) hab hay (hb1.ne) (Ne.symm hyv) (hb2.ne)
          ha2.symm ha1.symm hb1 hb2 hxy.symm
  have parent_unique : ∀ {z a b : V}, lev z = 2 → G.Adj a z → G.Adj b z →
      lev a = 1 → lev b = 1 → a = b := by
    intro z a b hz haz hbz ha hb
    by_contra hab
    obtain ⟨hzv, hzn, -⟩ := lev_eq_two hz
    have hva : G.Adj v a := lev_eq_one ha
    have hvb : G.Adj v b := lev_eq_one hb
    exact w62_no4 hg (hva.ne) (Ne.symm hzv) (hvb.ne)
      (haz.ne) hab (hbz.symm.ne) hva haz hbz.symm hvb.symm
  have hexists : ∀ e : G.edgeSet, ∃ z w : V, e.1 = s(z, w) ∧ G.Adj z w ∧ lev w < lev z := by
    intro e
    obtain ⟨x, y, hxy⟩ : ∃ x y : V, e.1 = s(x, y) := by
      obtain ⟨x, y⟩ := e.1
      exact ⟨x, y, rfl⟩
    have hadj : G.Adj x y := by
      have he := e.2
      rw [hxy] at he
      exact (SimpleGraph.mem_edgeSet G).mp he
    have hne := adj_lev_ne hadj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨y, x, by rw [hxy, Sym2.eq_swap], hadj.symm, hlt⟩
    · exact ⟨x, y, hxy, hadj, hgt⟩
  choose zf wf hzf using hexists
  have hz_ne : ∀ e : G.edgeSet, zf e ≠ v := by
    intro e h
    have hlt := (hzf e).2.2
    rw [h, lev_v] at hlt
    omega
  let F : G.edgeSet → {x : V // x ≠ v} := fun e => ⟨zf e, hz_ne e⟩
  have hF_inj : Function.Injective F := by
    intro e1 e2 hEq
    have hz_eq : zf e1 = zf e2 := congrArg Subtype.val hEq
    have hw_eq : wf e1 = wf e2 := by
      have h1 := hzf e1
      have h2 := hzf e2
      rw [hz_eq] at h1
      by_cases hz1 : lev (zf e2) = 1
      · have hw1 : lev (wf e1) = 0 := by omega
        have hw2 : lev (wf e2) = 0 := by omega
        rw [lev_eq_zero hw1, lev_eq_zero hw2]
      by_cases hz2 : lev (zf e2) = 2
      · have hzn : ¬ G.Adj v (zf e2) := (lev_eq_two hz2).2.1
        have hw1 : lev (wf e1) = 1 := by
          have hle1 : lev (wf e1) ≤ 1 := by omega
          have hne0 : lev (wf e1) ≠ 0 := by
            intro h0
            apply hzn
            have : wf e1 = v := lev_eq_zero h0
            rw [← this]
            exact h1.2.1.symm
          omega
        have hw2 : lev (wf e2) = 1 := by
          have hle2 : lev (wf e2) ≤ 1 := by omega
          have hne0 : lev (wf e2) ≠ 0 := by
            intro h0
            apply hzn
            have : wf e2 = v := lev_eq_zero h0
            rw [← this]
            exact h2.2.1.symm
          omega
        exact parent_unique hz2 h1.2.1.symm h2.2.1.symm hw1 hw2
      · have hle := lev_le (zf e2)
        have hlt := h2.2.2
        omega
    apply Subtype.ext
    rw [(hzf e1).1, (hzf e2).1, hz_eq, hw_eq]
  have hcard_sub : Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype]
    rw [show Finset.univ.filter (fun x : V => x ≠ v) = Finset.univ \ {v} by
      ext x
      simp]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_singleton]
  have hcard_edge : Nat.card G.edgeSet ≤ Fintype.card V - 1 := by
    calc Nat.card G.edgeSet ≤ Nat.card {x : V // x ≠ v} :=
          Nat.card_le_card_of_injective F hF_inj
      _ = Fintype.card V - 1 := by rw [Nat.card_eq_fintype_card, hcard_sub]
  have hreach : ∀ x : V, G.Reachable v x := by
    intro x
    rcases cat x with rfl | h1 | ⟨-, -, a, ha1, ha2⟩
    · exact SimpleGraph.Reachable.refl _
    · exact h1.reachable
    · exact ha1.reachable.trans ha2.reachable
  haveI : Nonempty V := ⟨v⟩
  have hconn : G.Connected :=
    ⟨fun a b => (hreach a).symm.trans (hreach b)⟩
  obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
  have hTcard : Nat.card T.edgeSet + 1 = Nat.card V :=
    (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
  have hle_TG : Nat.card T.edgeSet ≤ Nat.card G.edgeSet := by
    apply Nat.card_le_card_of_injective (fun e : T.edgeSet =>
      (⟨e.1, by
        obtain ⟨x, y, hxy⟩ : ∃ x y : V, e.1 = s(x, y) := by
          obtain ⟨x, y⟩ := e.1
          exact ⟨x, y, rfl⟩
        have hadj : T.Adj x y := by
          have he := e.2
          rw [hxy] at he
          exact (SimpleGraph.mem_edgeSet T).mp he
        rw [hxy]
        exact (SimpleGraph.mem_edgeSet G).mpr (hTG hadj)⟩ : G.edgeSet))
    intro a b hab
    apply Subtype.ext
    simpa using congrArg Subtype.val hab
  have hcardV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hGtree : G.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    omega
  exact hfin (SimpleGraph.egirth_eq_top.mpr hGtree.isAcyclic)

theorem w62_robust_many {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) {c q : ℕ}
    (Ψ : (V → Fin c) → Fin c)
    (hprop : ExpProper (fun x y : V => G.Adj x y ∨ x = y) Ψ) (hsuit : Suited Ψ)
    (hn : 2 ≤ Fintype.card V) (hc3 : 3 * q ≤ c) (hc4 : c ≤ 4 * q)
    (hqB : (Fintype.card V) ^ 3 * 2 ^ (3 * Fintype.card V) < q) :
    ∃ v : V, ∃ s1 s2 : Fin c, s1 ≠ s2 ∧ 2 * q ≤ s1.val ∧ 2 * q ≤ s2.val ∧
      Robust (fun x y : V => G.Adj x y ∨ x = y) Ψ v s1 ∧
      Robust (fun x y : V => G.Adj x y ∨ x = y) Ψ v s2 := by
  classical
  set n := Fintype.card V with hn_def
  set R : V → V → Prop := fun x y : V => G.Adj x y ∨ x = y with hR_def
  have hRsymm : ∀ x y : V, R x y → R y x := by
    intro x y h
    rcases h with h | rfl
    · exact Or.inl h.symm
    · exact Or.inr rfl
  set L : V → Finset (Fin c) := fun w =>
    Finset.univ.filter (fun b => n ^ 2 * c ^ (n - 2) < (ClassSet Ψ w b).card) with hL_def
  set a : V → ℕ := fun w => c - (L w).card with ha_def
  have hq2 : 2 ≤ q := by
    have hpos : 1 ≤ n ^ 3 * 2 ^ (3 * n) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hprod_le : ∏ w : V, a w ≤ n ^ 3 * c ^ (n - 1) := by
    have hS : (Finset.univ.filter (fun φ : V → Fin c => ∀ w : V, φ w ∉ L w)).card ≤
        n * c * (n ^ 2 * c ^ (n - 2)) := by
      apply prove_claim_5 Ψ (n ^ 2 * c ^ (n - 2))
      intro φ hφ
      have hφ2 : ∀ w : V, φ w ∉ L w := (Finset.mem_filter.mp hφ).2
      obtain ⟨u, hu⟩ := prove_claim_1 R Ψ hprop hsuit φ
      refine ⟨u, hu, ?_⟩
      by_contra hgt
      push_neg at hgt
      apply hφ2 u
      rw [hu]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
    have hcardS : (Finset.univ.filter (fun φ : V → Fin c => ∀ w : V, φ w ∉ L w)).card =
        ∏ w : V, a w := by
      calc (Finset.univ.filter (fun φ : V → Fin c => ∀ w : V, φ w ∉ L w)).card
          = Fintype.card {φ : V → Fin c // ∀ w : V, φ w ∉ L w} :=
            (Fintype.card_subtype _).symm
        _ = ∏ w : V, a w := prove_claim_6 L
    rw [hcardS] at hS
    calc ∏ w : V, a w ≤ n * c * (n ^ 2 * c ^ (n - 2)) := hS
      _ = n ^ 3 * c ^ (n - 1) := by
          have hcc : c * c ^ (n - 2) = c ^ (n - 1) := by
            conv_rhs => rw [show n - 1 = (n - 2) + 1 by omega]
            rw [pow_succ']
          calc n * c * (n ^ 2 * c ^ (n - 2)) = n ^ 3 * (c * c ^ (n - 2)) := by ring
            _ = n ^ 3 * c ^ (n - 1) := by rw [hcc]
  have hex : ∃ v : V, (a v) ^ n ≤ n ^ 3 * c ^ (n - 1) := by
    by_contra hcon
    push_neg at hcon
    have hlt := prove_claim_7 a (n ^ 3 * c ^ (n - 1)) hcon
    omega
  obtain ⟨v, hv⟩ := hex
  have hav : a v ≤ q - 2 := by
    by_contra hcon
    push_neg at hcon
    have h1 : q ^ n ≤ 2 ^ n * (a v) ^ n := by
      have hqa : q ≤ 2 * a v := by omega
      calc q ^ n ≤ (2 * a v) ^ n := Nat.pow_le_pow_left hqa n
        _ = 2 ^ n * (a v) ^ n := mul_pow 2 (a v) n
    have h4 : 2 ^ n * (n ^ 3 * c ^ (n - 1)) ≤ (n ^ 3 * 2 ^ (3 * n)) * q ^ (n - 1) := by
      calc 2 ^ n * (n ^ 3 * c ^ (n - 1)) ≤ 2 ^ n * (n ^ 3 * (4 * q) ^ (n - 1)) := by
            apply Nat.mul_le_mul_left
            apply Nat.mul_le_mul_left
            exact Nat.pow_le_pow_left hc4 (n - 1)
        _ = (n ^ 3 * (2 ^ n * 4 ^ (n - 1))) * q ^ (n - 1) := by
            rw [mul_pow]
            ring
        _ ≤ (n ^ 3 * 2 ^ (3 * n)) * q ^ (n - 1) := by
            apply Nat.mul_le_mul_right
            apply Nat.mul_le_mul_left
            calc 2 ^ n * 4 ^ (n - 1) ≤ 2 ^ n * 4 ^ n :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
              _ = 2 ^ (3 * n) := by
                  calc 2 ^ n * 4 ^ n = 8 ^ n := by
                        rw [← mul_pow]
                        norm_num
                      _ = 2 ^ (3 * n) := by
                        rw [pow_mul]
                        norm_num
    have h5 : q ^ (n - 1) * q ≤ q ^ (n - 1) * (n ^ 3 * 2 ^ (3 * n)) := by
      calc q ^ (n - 1) * q = q ^ n := by
            conv_rhs => rw [show n = (n - 1) + 1 by omega]
            rw [pow_succ]
        _ ≤ 2 ^ n * (a v) ^ n := h1
        _ ≤ 2 ^ n * (n ^ 3 * c ^ (n - 1)) := Nat.mul_le_mul_left _ hv
        _ ≤ (n ^ 3 * 2 ^ (3 * n)) * q ^ (n - 1) := h4
        _ = q ^ (n - 1) * (n ^ 3 * 2 ^ (3 * n)) := by ring
    have hle := Nat.le_of_mul_le_mul_left h5 (pow_pos (show 0 < q by omega) (n - 1))
    omega
  set H : Finset (Fin c) := Finset.univ.filter (fun b : Fin c => 2 * q ≤ b.val) with hH_def
  have hHcard : q ≤ H.card := by
    have hinj : Function.Injective
        (fun i : Fin q => (⟨⟨2 * q + i.val, by have hi := i.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩ : {x : Fin c // x ∈ H})) := by
      intro i j hij
      apply Fin.ext
      have hval := congrArg (fun x : {x : Fin c // x ∈ H} => x.1.val) hij
      simp only [] at hval
      omega
    calc q = Fintype.card (Fin q) := (Fintype.card_fin q).symm
      _ ≤ Fintype.card {x : Fin c // x ∈ H} := Fintype.card_le_of_injective _ hinj
      _ = H.card := Fintype.card_coe H
  set Rset : Finset (Fin c) :=
    Finset.univ.filter (fun b : Fin c => Robust R Ψ v b) with hRset_def
  have hLR : L v ⊆ Rset := by
    intro b hb
    have hlarge : n ^ 2 * c ^ (n - 2) < (ClassSet Ψ v b).card :=
      (Finset.mem_filter.mp hb).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      robust_of_large R hRsymm Ψ hprop v b hlarge⟩
  have hdiff : (H \ Rset).card ≤ a v := by
    calc (H \ Rset).card ≤ (Finset.univ \ L v).card := by
          apply Finset.card_le_card
          intro b hb
          rw [Finset.mem_sdiff] at hb ⊢
          exact ⟨Finset.mem_univ b, fun hbL => hb.2 (hLR hbL)⟩
      _ = a v := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hinter : 2 ≤ (H ∩ Rset).card := by
    have hsum := Finset.card_sdiff_add_card_inter H Rset
    omega
  obtain ⟨s1, s2, hs1, hs2, hsne⟩ := Finset.one_lt_card_iff.mp hinter
  rw [Finset.mem_inter] at hs1 hs2
  have hs1H : 2 * q ≤ s1.val := (Finset.mem_filter.mp hs1.1).2
  have hs2H : 2 * q ≤ s2.val := (Finset.mem_filter.mp hs2.1).2
  have hs1R : Robust R Ψ v s1 := (Finset.mem_filter.mp hs1.2).2
  have hs2R : Robust R Ψ v s2 := (Finset.mem_filter.mp hs2.2).2
  exact ⟨v, s1, s2, hsne, hs1H, hs2H, hs1R, hs2R⟩

theorem w62_no_adj_near2 {V : Type*} {G : SimpleGraph V} (hg : (6 : ℕ∞) ≤ G.egirth)
    {v g h a b : V} (ha1 : G.Adj v a) (ha2 : G.Adj a g) (hgv : g ≠ v)
    (hgn : ¬ G.Adj v g) (hb1 : G.Adj v b) (hb2 : G.Adj b h) (hhv : h ≠ v)
    (hhn : ¬ G.Adj v h) (hgh : G.Adj g h) : False := by
  by_cases hab : a = b
  · subst hab
    exact w62_no3 hg ha2.ne hb2.ne hgh.ne ha2 hgh hb2.symm
  · have hgb : g ≠ b := by
      intro h
      apply hgn
      rw [h]
      exact hb1
    have hah : a ≠ h := by
      intro h
      apply hhn
      rw [← h]
      exact ha1
    exact w62_no5 hg ha2.symm.ne hgv hgb hgh.ne ha1.symm.ne hab hah hb1.ne
      (Ne.symm hhv) hb2.ne ha2.symm ha1.symm hb1 hb2 hgh.symm

theorem prove_claim_3 : Audit.A2868.claim_3 := by
  classical
  intro V _ _ _ G hg hfin
  have hn6 : 6 ≤ Fintype.card V := by
    have hnac : ¬ G.IsAcyclic := by
      intro h
      exact hfin (SimpleGraph.egirth_eq_top.mpr h)
    obtain ⟨a, w, hwc, hweg⟩ := SimpleGraph.exists_egirth_eq_length.mpr hnac
    have hlen := hwc.length_le_natCard
    rw [hweg] at hg
    have h6len : 6 ≤ w.length := by exact_mod_cast hg
    rw [Nat.card_eq_fintype_card] at hlen
    omega
  refine ⟨(Fintype.card V) ^ 3 * 2 ^ (3 * Fintype.card V) + 1, ?_⟩
  intro q hq hΛexists
  have hBpos : 1 ≤ (Fintype.card V) ^ 3 * 2 ^ (3 * Fintype.card V) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hq2 : 2 ≤ q := by omega
  have hqpos : 0 < q := by omega
  have hc3 : 3 * q ≤ cval31 q := by
    have hle := Nat.le_ceil (31 * (q : ℝ) / 10)
    have hreal : ((3 * q : ℕ) : ℝ) ≤ (cval31 q : ℝ) := by
      unfold cval31
      push_cast
      have hqnn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      linarith
    exact_mod_cast hreal
  have hc4 : cval31 q ≤ 4 * q := by
    unfold cval31
    rw [Nat.ceil_le]
    push_cast
    have hqnn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    linarith
  have hcgt : 3 * q < cval31 q := by
    unfold cval31
    apply Nat.lt_ceil.mpr
    push_cast
    have hqposR : (0 : ℝ) < q := by exact_mod_cast hqpos
    linarith
  set c := cval31 q with hc_def
  obtain ⟨Lam, hLamprop⟩ := hΛexists
  haveI : Nonempty (V × Fin q) := ⟨(Classical.choice inferInstance, ⟨0, hqpos⟩)⟩
  obtain ⟨Λ', hΛ'prop, hΛ'suit⟩ := prove_claim_4 (StrongAdj G q) Lam hLamprop
  set Ψ : (V → Fin c) → Fin c := fun φ => Λ' (fun p : V × Fin q => φ p.1) with hΨ_def
  have hΨprop : ExpProper (fun x y : V => G.Adj x y ∨ x = y) Ψ :=
    prove_claim_8 G q c hqpos Λ' hΛ'prop
  have hΨsuit : Suited Ψ := by
    intro i
    simpa using hΛ'suit i
  obtain ⟨v, s1, s2, hsne, hs1, hs2, hr1, hr2⟩ :=
    w62_robust_many G Ψ hΨprop hΨsuit (by omega) hc3 hc4 (by omega)
  obtain ⟨f, hfv, hfadj, hffar⟩ := w62_far hg hfin v
  have cat3 : ∀ g : V, G.Adj v g ∨
      (¬ G.Adj v g ∧ (g = v ∨ ∃ a : V, G.Adj v a ∧ G.Adj a g)) ∨
      (¬ G.Adj v g ∧ ¬ (g = v ∨ ∃ a : V, G.Adj v a ∧ G.Adj a g)) := by
    intro g
    by_cases h1 : G.Adj v g
    · exact Or.inl h1
    by_cases h2 : g = v ∨ ∃ a : V, G.Adj v a ∧ G.Adj a g
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
  set mu : Fin c → (V × Fin q) → Fin c := fun t p =>
    if G.Adj v p.1 then ⟨q + p.2.val, by have hi := p.2.isLt; omega⟩
    else if p.1 = v ∨ ∃ a : V, G.Adj v a ∧ G.Adj a p.1 then
      ⟨p.2.val, by have hi := p.2.isLt; omega⟩
    else t with hmu_def
  have mu_eq : ∀ t p, mu t p =
      if G.Adj v p.1 then ⟨q + p.2.val, by have hi := p.2.isLt; omega⟩
      else if p.1 = v ∨ ∃ a : V, G.Adj v a ∧ G.Adj a p.1 then
        ⟨p.2.val, by have hi := p.2.isLt; omega⟩
      else t := fun t p => rfl
  have mu_adj_val : ∀ (t : Fin c) (p : V × Fin q), G.Adj v p.1 →
      (mu t p).val = q + p.2.val := by
    intro t p hp
    rw [mu_eq, if_pos hp]
  have mu_near_val : ∀ (t : Fin c) (p : V × Fin q), ¬ G.Adj v p.1 →
      (p.1 = v ∨ ∃ a : V, G.Adj v a ∧ G.Adj a p.1) → (mu t p).val = p.2.val := by
    intro t p hp1 hp2
    rw [mu_eq, if_neg hp1, if_pos hp2]
  have mu_far : ∀ (t : Fin c) (p : V × Fin q), ¬ G.Adj v p.1 →
      ¬ (p.1 = v ∨ ∃ a : V, G.Adj v a ∧ G.Adj a p.1) → mu t p = t := by
    intro t p hp1 hp2
    rw [mu_eq, if_neg hp1, if_neg hp2]
  have mu_adj : ∀ t s : Fin c, q ≤ t.val → q ≤ s.val → t ≠ s →
      ExpAdj (StrongAdj G q) (mu t) (mu s) := by
    intro t s ht hs hts
    constructor
    · intro heq
      apply hts
      have hpoint := congrFun heq (f, ⟨0, hqpos⟩)
      rw [mu_far t (f, ⟨0, hqpos⟩) hfadj (by
        push_neg
        exact ⟨hfv, fun a ha1 ha2 => hffar ⟨a, ha1, ha2⟩⟩),
        mu_far s (f, ⟨0, hqpos⟩) hfadj (by
        push_neg
        exact ⟨hfv, fun a ha1 ha2 => hffar ⟨a, ha1, ha2⟩⟩)] at hpoint
      exact hpoint
    · intro p r hpr heq
      have hval := congrArg Fin.val heq
      rcases cat3 p.1 with hp | ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ <;>
        rcases cat3 r.1 with hr | ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
      · rw [mu_adj_val t p hp, mu_adj_val s r hr] at hval
        have hp2r2 : p.2 = r.2 := Fin.ext (by omega)
        rcases hpr with hadj | ⟨-, hne⟩
        · exact w62_no3 hg hp.ne hr.ne hadj.ne hp hadj hr.symm
        · exact hne hp2r2
      · rw [mu_adj_val t p hp, mu_near_val s r hr1 hr2] at hval
        have hi := r.2.isLt
        omega
      · rcases hpr with hadj | ⟨h1, -⟩
        · exact hr2 (Or.inr ⟨p.1, hp, hadj⟩)
        · exact hr1 (h1 ▸ hp)
      · rw [mu_near_val t p hp1 hp2, mu_adj_val s r hr] at hval
        have hi := p.2.isLt
        omega
      · rw [mu_near_val t p hp1 hp2, mu_near_val s r hr1 hr2] at hval
        rcases hpr with hadj | ⟨-, hne⟩
        · rcases hp2 with hpv | ⟨a, ha1, ha2⟩ <;> rcases hr2 with hrv | ⟨b, hb1, hb2⟩
          · rw [hpv, hrv] at hadj
            exact G.irrefl hadj
          · rw [hpv] at hadj
            exact hr1 hadj
          · rw [hrv] at hadj
            exact hp1 hadj.symm
          · have hpv : p.1 ≠ v := by
              intro h
              rw [h] at hadj
              exact hr1 hadj
            have hrv : r.1 ≠ v := by
              intro h
              rw [h] at hadj
              exact hp1 hadj.symm
            exact w62_no_adj_near2 hg ha1 ha2 hpv hp1 hb1 hb2 hrv hr1 hadj
        · exact hne (Fin.ext hval)
      · rw [mu_near_val t p hp1 hp2, mu_far s r hr1 hr2] at hval
        have hi := p.2.isLt
        omega
      · rcases hpr with hadj | ⟨h1, -⟩
        · exact hp2 (Or.inr ⟨r.1, hr, hadj.symm⟩)
        · exact hp1 (h1.symm ▸ hr)
      · rw [mu_far t p hp1 hp2, mu_near_val s r hr1 hr2] at hval
        have hi := r.2.isLt
        omega
      · rw [mu_far t p hp1 hp2, mu_far s r hr1 hr2] at heq
        exact hts heq
  set Tset : Finset (Fin c) := Finset.univ.filter (fun t : Fin c => q ≤ t.val) with hT_def
  have hex_tau : ∃ τ : Fin c, q ≤ τ.val ∧ 2 * q ≤ (Λ' (mu τ)).val := by
    by_contra hcon
    push_neg at hcon
    have hcard1 : 2 * q + 1 ≤ Tset.card := by
      have hinj : Function.Injective
          (fun i : Fin (2 * q + 1) => (⟨⟨q + i.val, by have hi := i.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩ :
            {x : Fin c // x ∈ Tset})) := by
        intro i j hij
        apply Fin.ext
        have hval := congrArg (fun x : {x : Fin c // x ∈ Tset} => x.1.val) hij
        simp only [] at hval
        omega
      calc 2 * q + 1 = Fintype.card (Fin (2 * q + 1)) := (Fintype.card_fin _).symm
        _ ≤ Fintype.card {x : Fin c // x ∈ Tset} := Fintype.card_le_of_injective _ hinj
        _ = Tset.card := Fintype.card_coe Tset
    have hcard2 : Tset.card ≤ 2 * q := by
      have hinj : Function.Injective
          (fun x : {x : Fin c // x ∈ Tset} =>
            (⟨(Λ' (mu x.1)).val, hcon x.1 (Finset.mem_filter.mp x.2).2⟩ : Fin (2 * q))) := by
        intro x y hij
        apply Subtype.ext
        by_contra hne
        have hval2 := congrArg Fin.val hij
        simp only [] at hval2
        have hΛeq : Λ' (mu x.1) = Λ' (mu y.1) := Fin.ext hval2
        have hadj := mu_adj x.1 y.1 (Finset.mem_filter.mp x.2).2
          (Finset.mem_filter.mp y.2).2 hne
        exact hΛ'prop (mu x.1) (mu y.1) hadj hΛeq
      calc Tset.card = Fintype.card {x : Fin c // x ∈ Tset} := (Fintype.card_coe Tset).symm
        _ ≤ Fintype.card (Fin (2 * q)) := Fintype.card_le_of_injective _ hinj
        _ = 2 * q := Fintype.card_fin _
    omega
  obtain ⟨τ, hτq, hτΛ⟩ := hex_tau
  haveI : Nonempty (V × Fin q) := ⟨(v, ⟨0, hqpos⟩)⟩
  have hΛτ : Λ' (mu τ) = τ ∧ 2 * q ≤ τ.val := by
    obtain ⟨p, hp⟩ := prove_claim_1 (StrongAdj G q) Λ' hΛ'prop hΛ'suit (mu τ)
    rcases cat3 p.1 with hp1 | ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · have hval := congrArg Fin.val hp
      rw [mu_adj_val τ p hp1] at hval
      have hi := p.2.isLt
      omega
    · have hval := congrArg Fin.val hp
      rw [mu_near_val τ p hp1 hp2] at hval
      have hi := p.2.isLt
      omega
    · rw [mu_far τ p hp1 hp2] at hp
      exact ⟨hp.symm, by rw [hp]; exact hτΛ⟩
  obtain ⟨σ, hσne, hσval, hσrob⟩ :
      ∃ σ : Fin c, σ ≠ τ ∧ 2 * q ≤ σ.val ∧
        Robust (fun x y : V => G.Adj x y ∨ x = y) Ψ v σ := by
    by_cases h : s1 = τ
    · exact ⟨s2, fun h2 => hsne (h.trans h2.symm), hs2, hr2⟩
    · exact ⟨s1, h, hs1, hr1⟩
  set phi : V → Fin c := fun g => if g = v ∨ G.Adj v g then τ else σ with hphi_def
  set nu : V × Fin q → Fin c := fun p => phi p.1 with hnu_def
  have hΨphi : Ψ phi = Λ' nu := rfl
  have hnu_cases : Λ' nu = τ ∨ Λ' nu = σ := by
    obtain ⟨p, hp⟩ := prove_claim_1 (StrongAdj G q) Λ' hΛ'prop hΛ'suit nu
    rw [← hp]
    by_cases h : p.1 = v ∨ G.Adj v p.1
    · left
      show phi p.1 = τ
      rw [hphi_def]
      simp [h]
    · right
      show phi p.1 = σ
      rw [hphi_def]
      simp [h]
  have hnu_ne_σ : Λ' nu ≠ σ := by
    intro hσeq
    obtain ⟨w, hw, hphiw⟩ := hσrob phi (by rw [hΨphi]; exact hσeq)
    have hw2 : w = v ∨ G.Adj v w := by
      rcases hw with rfl | h
      · exact Or.inl rfl
      · rcases h with h | h
        · exact Or.inr h.symm
        · exact Or.inl h
    have hphitau : phi w = τ := by
      rw [hphi_def]
      simp [hw2]
    rw [hphitau] at hphiw
    exact hσne hphiw.symm
  have hnu_eq_τ : Λ' nu = τ := by
    rcases hnu_cases with h | h
    · exact h
    · exact absurd h hnu_ne_σ
  have hnu_adj : ExpAdj (StrongAdj G q) nu (mu τ) := by
    constructor
    · intro heq
      have hpoint := congrFun heq (v, ⟨0, hqpos⟩)
      have hnu_v : nu (v, ⟨0, hqpos⟩) = τ := by
        show phi v = τ
        rw [hphi_def]
        simp
      have hmu_v : (mu τ (v, ⟨0, hqpos⟩)).val = 0 := by
        rw [mu_near_val τ (v, ⟨0, hqpos⟩) (by simp) (Or.inl rfl)]
      rw [hnu_v] at hpoint
      have hval := congrArg Fin.val hpoint
      rw [hmu_v] at hval
      omega
    · intro p r hpr heq
      have hval := congrArg Fin.val heq
      have hnu_val : 2 * q ≤ (nu p).val := by
        show 2 * q ≤ (phi p.1).val
        rw [hphi_def]
        by_cases h : p.1 = v ∨ G.Adj v p.1 <;> simp [h, hΛτ.2, hσval]
      rcases cat3 r.1 with hr | ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
      · rw [mu_adj_val τ r hr] at hval
        have hi := r.2.isLt
        omega
      · rw [mu_near_val τ r hr1 hr2] at hval
        have hi := r.2.isLt
        omega
      · rw [mu_far τ r hr1 hr2] at heq
        have hp_not : ¬ (p.1 = v ∨ G.Adj v p.1) := by
          intro hp
          rcases hp with hpv | hpa
          · rcases hpr with hadj | ⟨h1, -⟩
            · rw [hpv] at hadj
              exact hr1 hadj
            · exact hr2 (Or.inl (h1.symm.trans hpv))
          · rcases hpr with hadj | ⟨h1, -⟩
            · exact hr2 (Or.inr ⟨p.1, hpa, hadj⟩)
            · exact hr1 (h1 ▸ hpa)
        have hnu_σ : nu p = σ := by
          show phi p.1 = σ
          rw [hphi_def]
          simp [hp_not]
        rw [hnu_σ] at heq
        exact hσne heq
  exact hΛ'prop nu (mu τ) hnu_adj (by rw [hnu_eq_τ, hΛτ.1])

end Sub.S8604
