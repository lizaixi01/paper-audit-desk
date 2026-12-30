import Mathlib
import Audit.A7344

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11079

open Audit.A7344 Finset Filter Topology
open scoped Classical

noncomputable def kvHigh {n : ℕ} (D : Fin n → ℕ) (G : SimpleGraph (Fin n)) (u : Fin n) :=
  (G.neighborFinset u).filter fun v => 2 ≤ D v

noncomputable def kvSmall {n : ℕ} (D : Fin n → ℕ) (u : Fin n) (t : ℕ) :=
  (graphsOf D).filter fun G => (kvHigh D G u).card ≤ t

def kvRec {n : ℕ} (G H : SimpleGraph (Fin n)) (u a v b : Fin n) : Prop :=
  ∀ i j, G.Adj i j ↔
    (i = u ∧ j = a) ∨ (i = a ∧ j = u) ∨ (i = v ∧ j = b) ∨ (i = b ∧ j = v) ∨
    (H.Adj i j ∧ ¬ (i = u ∧ j = v) ∧ ¬ (i = v ∧ j = u) ∧
      ¬ (i = a ∧ j = b) ∧ ¬ (i = b ∧ j = a))

theorem kvSDeg {n : ℕ} {G H : SimpleGraph (Fin n)} {i x y : Fin n}
    (hx : G.Adj i x) (hy : ¬ G.Adj i y)
    (hr : ∀ j, H.Adj i j ↔ j = y ∨ G.Adj i j ∧ j ≠ x) :
    vertexDegree H i = vertexDegree G i := by
  have h : H.neighborFinset i = insert y ((G.neighborFinset i).erase x) := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, mem_insert, mem_erase, hr, and_comm]
  have hm : x ∈ G.neighborFinset i := (G.mem_neighborFinset i x).mpr hx
  have hn : y ∉ (G.neighborFinset i).erase x := by simp [hy]
  change (H.neighborFinset i).card = (G.neighborFinset i).card
  rw [h, card_insert_of_notMem hn, card_erase_add_one hm]

theorem kvSwap {n : ℕ} {D : Fin n → ℕ} {G : SimpleGraph (Fin n)} {u a v : Fin n}
    (hG : HasDegreeSequence G D) (ha : G.Adj u a) (hla : D a = 1)
    (hv : 2 ≤ D v) (hne : v ≠ u) (hn : ¬ G.Adj u v) :
    ∃ (H : SimpleGraph (Fin n)) (b : Fin n), HasDegreeSequence H D ∧ H.Adj a b ∧
    kvRec G H u a v b ∧ v ∈ kvHigh D H u ∧
    (kvHigh D H u).card ≤ (kvHigh D G u).card + 1 := by
  have hleaf : G.degree a = 1 := (hG a).trans hla
  have huniq := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hleaf
  have hpos : 0 < G.degree v := by
    change 0 < vertexDegree G v
    rw [hG v]
    omega
  obtain ⟨b,hb⟩ := (G.degree_pos_iff_exists_adj v).mp hpos
  have hua := ha.ne
  have hvb := hb.ne
  have huv := hne.symm
  have hav : a ≠ v := by intro h; rw [h] at hla; omega
  have hub : u ≠ b := fun h => hn (h.symm ▸ hb.symm)
  have hab : a ≠ b := by
    intro h
    have hva : G.Adj v a := h.symm ▸ hb
    exact hne (huniq.unique hva.symm ha.symm)
  have hna : ¬ G.Adj a b := fun h => hub (huniq.unique ha.symm h)
  let H : SimpleGraph (Fin n) := {
    Adj := fun i j =>
      (i = u ∧ j = v) ∨ (i = v ∧ j = u) ∨ (i = a ∧ j = b) ∨ (i = b ∧ j = a) ∨
      (G.Adj i j ∧ ¬ (i = u ∧ j = a) ∧ ¬ (i = a ∧ j = u) ∧
        ¬ (i = v ∧ j = b) ∧ ¬ (i = b ∧ j = v))
    symm := ⟨by
      intro i j h
      have h' : G.Adj i j → G.Adj j i := fun he => he.symm
      grind only⟩
    loopless := ⟨by
      intro i h
      have h' : ¬ G.Adj i i := G.loopless.irrefl i
      grind only⟩ }
  have hswap : kvRec H G u v a b := fun _ _ => Iff.rfl
  clear_value H
  have hrow : ∀ j, H.Adj u j ↔ j = v ∨ G.Adj u j ∧ j ≠ a := by
    intro j
    rw [hswap]
    grind only
  refine ⟨H,b,?_,?_,?_,?_,?_⟩
  · intro i
    rw [← hG i]
    by_cases hi : i = u
    · subst i
      exact kvSDeg ha hn hrow
    by_cases hj : i = v
    · subst i
      refine kvSDeg hb (show ¬ G.Adj v u from fun h => hn h.symm) ?_
      intro j
      rw [hswap]
      grind only
    by_cases hk : i = a
    · subst i
      refine kvSDeg ha.symm hna ?_
      intro j
      rw [hswap]
      grind only
    by_cases hl : i = b
    · subst i
      refine kvSDeg hb.symm (show ¬ G.Adj b a from fun h => hna h.symm) ?_
      intro j
      rw [hswap]
      grind only
    have hi' : H.neighborFinset i = G.neighborFinset i := by
      ext j
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, hswap]
      grind only
    exact congrArg Finset.card hi'
  · exact (hswap a b).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  · intro i j
    rw [hswap]
    have hau := ha.symm
    have hbv := hb.symm
    have hnv : ¬ G.Adj v u := fun h => hn h.symm
    have hnb : ¬ G.Adj b a := fun h => hna h.symm
    grind only
  · exact mem_filter.mpr ⟨(H.mem_neighborFinset u v).mpr ((hrow v).mpr (.inl rfl)), hv⟩
  · refine (card_le_card (t := insert v (kvHigh D G u)) ?_).trans (card_insert_le _ _)
    intro j hj
    obtain ⟨hj',hd⟩ := mem_filter.mp hj
    rcases (hrow j).mp ((H.mem_neighborFinset u j).mp hj') with he | ⟨hg,_⟩
    · exact mem_insert.mpr (.inl he)
    · exact mem_insert_of_mem (mem_filter.mpr ⟨(G.mem_neighborFinset u j).mpr hg,hd⟩)

theorem kvPack {n : ℕ} {D : Fin n → ℕ} (hd : ∀ v, 0 < D v) (u : Fin n) (t : ℕ) :
    (kvSmall D u t).card * ((D u - t) * (n - degCount D 1 - t - 1)) ≤
    (kvSmall D u (t+1)).card * (n * (t + 1)) := by
  let A (G : SimpleGraph (Fin n)) := (G.neighborFinset u).filter (fun a => ¬ 2 ≤ D a)
  let L := univ.filter (fun a => D a = 1)
  let V (G : SimpleGraph (Fin n)) := univ \ ((L ∪ kvHigh D G u) ∪ {u})
  let X := Σ _ : SimpleGraph (Fin n), Fin n × Fin n
  let S : Finset X := (kvSmall D u t).sigma (fun G => A G ×ˢ V G)
  let T : Finset X := (kvSmall D u (t+1)).sigma (fun H => univ ×ˢ kvHigh D H u)
  have hs : (kvSmall D u t).card * ((D u - t) * (n - degCount D 1 - t - 1)) ≤ S.card := by
    rw [show (kvSmall D u t).card * ((D u - t) * (n - degCount D 1 - t - 1)) =
      ∑ _G ∈ kvSmall D u t, ((D u - t) * (n - degCount D 1 - t - 1)) by simp]
    simp only [X, S, card_sigma]
    apply sum_le_sum
    intro G hG
    obtain ⟨hh, hhi⟩ := mem_filter.mp hG
    have hdu : (G.neighborFinset u).card = D u := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact (mem_filter.mp hh).2 u
    have hA : (kvHigh D G u).card + (A G).card = D u :=
      (card_filter_add_card_filter_not (s := G.neighborFinset u) (fun v => 2 ≤ D v)).trans hdu
    have hV : n ≤ (V G).card + (degCount D 1 + (kvHigh D G u).card + 1) := by
      conv_lhs => rw [← Fintype.card_fin n, ← card_univ]
      exact (card_le_card_sdiff_add_card (t:=(L ∪ kvHigh D G u) ∪ {u})).trans (Nat.add_le_add_left
        ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (card_singleton u).le)) _)
    rw [card_product]
    exact Nat.mul_le_mul (by omega) (by omega)
  have ht : T.card ≤ (kvSmall D u (t+1)).card * (n * (t+1)) := by
    rw [show (kvSmall D u (t+1)).card * (n * (t+1)) =
      ∑ _G ∈ kvSmall D u (t+1), n * (t+1) by simp]
    simp only [X, T, card_sigma]
    apply sum_le_sum
    intro H hH
    rw [card_product, card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_left n (mem_filter.mp hH).2
  refine hs.trans (le_trans ?_ ht)
  let r (p q : X) := p.2 = q.2 ∧ D p.2.1 = 1 ∧
    ∃ b, q.1.Adj p.2.1 b ∧ kvRec p.1 q.1 u p.2.1 p.2.2 b
  apply card_le_card_of_forall_subsingleton r
  · rintro ⟨G,a,v⟩ h
    obtain ⟨hG, hav⟩ := mem_sigma.mp h
    obtain ⟨ha, hv⟩ := mem_product.mp hav
    obtain ⟨hneigh, hla⟩ := mem_filter.mp ha
    have had : G.Adj u a := (G.mem_neighborFinset u a).mp hneigh
    have hda : D a = 1 := by
      change ¬2 ≤ D a at hla
      have := hd a
      omega
    have hv' : v ∉ ((L ∪ kvHigh D G u) ∪ {u}) := (mem_sdiff.mp hv).2
    have hne : v ≠ u := by
      intro he
      exact hv' (mem_union_right _ (mem_singleton.mpr he))
    have hdv : 2 ≤ D v := by
      have h : D v ≠ 1 := fun e =>
        hv' (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, e⟩)))
      have := hd v
      omega
    have hn : ¬G.Adj u v := fun e =>
      hv' (mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨(G.mem_neighborFinset u v).mpr e, hdv⟩)))
    obtain ⟨hg, ht⟩ := mem_filter.mp hG
    obtain ⟨H, b, hD, hab, hr, hhigh, hs⟩ :=
      kvSwap (mem_filter.mp hg).2 had hda hdv hne hn
    refine ⟨⟨H,a,v⟩, ?_, rfl, hda, b, hab, hr⟩
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hD⟩,
      hs.trans (Nat.add_le_add_right ht 1)⟩, mem_product.mpr ⟨mem_univ _, hhigh⟩⟩
  · rintro ⟨H,a,v⟩ hH ⟨G,p⟩ ⟨_, he, hd', b, hb, hr⟩ ⟨G',p'⟩ ⟨_, he', _, b', hb', hr'⟩
    change p = (a,v) at he
    change p' = (a,v) at he'
    subst p p'
    have hD : HasDegreeSequence H D := (mem_filter.mp (mem_filter.mp (mem_sigma.mp hH).1).1).2
    have hcard : (H.neighborFinset a).card ≤ 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact ((hD a).trans hd').le
    have heq : b = b' := card_le_one_iff.mp hcard
      ((H.mem_neighborFinset _ _).mpr hb) ((H.mem_neighborFinset _ _).mpr hb')
    subst b'
    have heG : G = G' := SimpleGraph.ext (funext fun i => funext fun j =>
      propext ((hr i j).trans (hr' i j).symm))
    subst G'
    rfl

theorem kvPower : ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, M ≤ m →
    8 ≤ Real.log m ∧ (8 / Real.log m) ^ (⌈60 * Real.log m⌉₊) ≤
      (m:ℝ) ^ (-49 * Real.log (Real.log m)) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (Real.exp (max 8 (Real.exp (6 * Real.log 8))))
  have hM' : 0 < (M:ℝ) := lt_trans (Real.exp_pos _) hM
  refine ⟨M, by exact_mod_cast hM', ?_⟩
  intro m hm
  have hm' : (M:ℝ) ≤ m := by exact_mod_cast hm
  have hp := hM'.trans_le hm'
  have h := Real.log_le_log (Real.exp_pos _) (hM.le.trans hm')
  rw [Real.log_exp] at h
  obtain ⟨h8, hh⟩ := max_le_iff.mp h
  have hx : 0 < Real.log m := by linarith
  have hy := Real.log_le_log (Real.exp_pos _) hh
  rw [Real.log_exp] at hy
  have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 8) h8
  have hlg : 60 * (Real.log 8 - Real.log (Real.log m)) ≤ -49 * Real.log (Real.log m) := by
    linarith only [hy, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 8)]
  refine ⟨h8, (Real.log_le_log_iff (by positivity) (by positivity)).mp ?_⟩
  rw [Real.log_pow, Real.log_div (by norm_num) hx.ne', Real.log_rpow hp]
  calc
    _ ≤ 60 * Real.log m * (Real.log 8 - Real.log (Real.log m)) :=
      mul_le_mul_of_nonpos_right (Nat.le_ceil _) (sub_nonpos.mpr hlog)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hlg hx.le]

theorem kvRatio {m n d l t : ℕ} (hl : 8 ≤ Real.log m) (hd : d ≤ n)
    (hu : 100 * (Real.log m)^3 ≤ (d:ℝ)) (hn : (l:ℝ) ≤ (n:ℝ) * (1 - 1 / Real.log m))
    (ht : t < ⌊(d:ℝ) / (2 * (Real.log m)^2)⌋₊ + ⌈60 * Real.log m⌉₊) :
    0 < (d - t) * (n - l - t - 1) ∧
    ((n * (t+1):ℕ):ℝ) ≤ 8 / Real.log m * (((d - t)*(n-l-t-1):ℕ):ℝ) := by
  set x := Real.log m
  have hx : 0 < x := by linarith only [hl]
  have hd' : (d:ℝ) ≤ n := by exact_mod_cast hd
  have hdp : 0 < (d:ℝ) := lt_of_lt_of_le (by positivity) hu
  have hnp := hdp.trans_le hd'
  have ha : (t:ℝ)+1 ≤ 2*d/x^2 := by
    have hi := Nat.cast_le (α:=ℝ) |>.mpr (Nat.succ_le_of_lt ht)
    push_cast at hi
    have hf := Nat.floor_le (by positivity : 0 ≤ (d:ℝ) / (2*x^2))
    have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ 60*x)
    have hb : 100*x ≤ d / x^2 := by
      rw [le_div_iff₀ (by positivity)]
      convert hu using 1
      ring
    rw [show (d:ℝ)/(2*x^2) = d/x^2/2 by ring] at hf hi
    rw [show 2*(d:ℝ)/x^2 = 2*(d/x^2) by ring]
    linarith only [hi, hf, hc, hb, hl]
  have hb : (t:ℝ)+1 ≤ n / (2*x) := by
    refine ha.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd'
      (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg x)).trans ?_)
    field_simp
    linarith only [hl]
  have hc : (d:ℝ)/2 ≤ (d:ℝ)-t := by
    have hq : 2*(d:ℝ)/x^2 ≤ d/2 := by
      field_simp
      nlinarith only [hl]
    linarith only [ha,hq]
  have hh : (n:ℝ)/(2*x) ≤ (n:ℝ)-l-t-1 := by
    rw [mul_sub, mul_one, mul_one_div] at hn
    rw [show (n:ℝ)/x = 2*(n/(2*x)) by ring] at hn
    linarith only [hn,hb]
  have htd : t < d := by
    have : (t:ℝ) < d := by linarith only [hc,hdp]
    exact_mod_cast this
  have hnt : l+t+1 < n := by
    have : (l:ℝ)+t+1 < n := by linarith only [hh, show 0 < (n:ℝ)/(2*x) by positivity]
    exact_mod_cast this
  refine ⟨Nat.mul_pos (by omega) (by omega), ?_⟩
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub htd.le,
    Nat.cast_sub (by omega : 1 ≤ n-l-t), Nat.cast_sub (by omega : t ≤ n-l),
    Nat.cast_sub (by omega : l ≤ n), Nat.cast_one]
  calc
    _ ≤ (n:ℝ) * (2*d/x^2) := mul_le_mul_of_nonneg_left ha hnp.le
    _ = 8/x * ((d/2)*(n/(2*x))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul hc hh (by positivity) (le_trans (by positivity) hc)) (by positivity)

theorem kvIter (f : ℕ → ℝ) (t r : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i < t + r, f i ≤ c * f (i+1)) :
    f t ≤ c^r * f (t+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    refine (ih (fun i hi => h i (by omega))).trans ?_
    rw [pow_succ,mul_assoc,Nat.add_succ]
    exact mul_le_mul_of_nonneg_left (h _ (by omega)) (pow_nonneg hc _)

theorem kvEstimate {n : ℕ} {D : Fin n → ℕ} (u : Fin n) (hd : ∀ v, 0 < D v)
    (hm : 8 ≤ Real.log (numEdges D)) (hu : 100 * (Real.log (numEdges D))^3 ≤ (D u:ℝ))
    (hl : (degCount D 1:ℝ) ≤ (n:ℝ) * (1 - 1 / Real.log (numEdges D)))
    (hn : D u ≤ n) :
    let l := Real.log (numEdges D)
    ((kvSmall D u ⌊(D u:ℝ)/(2*l^2)⌋₊).card:ℝ) ≤
    (8/l)^⌈60*l⌉₊ * (graphsOf D).card := by
  intro l
  have hlp : 0 < l := by unfold l; linarith
  let t := ⌊(D u:ℝ)/(2*l^2)⌋₊
  let r := ⌈60*l⌉₊
  let f := fun i => ((kvSmall D u i).card:ℝ)
  have hstep (i : ℕ) (hi : i < t + r) : f i ≤ (8/l)*f (i+1) := by
    obtain ⟨hp,hr⟩ := kvRatio (t:=i) hm hn hu hl hi
    let q : ℝ := (((D u - i) * (n - degCount D 1 - i - 1) : ℕ) : ℝ)
    have hq : 0 < q := by unfold q; exact_mod_cast hp
    apply le_of_mul_le_mul_right _ hq
    calc
      _ ≤ f (i+1) * ((n * (i+1):ℕ):ℝ) := by
        dsimp only [f,q]
        exact_mod_cast kvPack hd u i
      _ ≤ f (i+1) * (8/l * q) :=
        mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)
      _ = _ := by ring
  have hsub : kvSmall D u (t+r) ⊆ graphsOf D := filter_subset _ _
  have hlt : f (t+r) ≤ ((graphsOf D).card:ℝ) := by unfold f; exact_mod_cast card_le_card hsub
  exact (kvIter f t r _ (by positivity) hstep).trans
    (mul_le_mul_of_nonneg_left hlt (by positivity))

-- [REPAIR] L478-480 and L489: count v distinct from u even though u is not its own neighbor. The lower bound subtracts one more vertex. Choose just one neighbor b per eligible pair (a,v).
-- Instead of a separate probability for each exact count, we switch between cumulative events. We use the floor of the threshold and a ceiling for the number of iterations.
theorem prove_claim_5 : claim_5 := by
  obtain ⟨M,hM,hbound⟩ := kvPower
  refine ⟨M,hM,?_⟩
  intro n D hdeg hd hm hl u hu
  obtain ⟨G,hG⟩ := hdeg
  have hn : D u ≤ n := by
    rw [← hG u, vertexDegree, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact (card_le_univ _).trans_eq (Fintype.card_fin n)
  have hne : (graphsOf D).Nonempty := ⟨G,mem_filter.mpr ⟨mem_univ _,hG⟩⟩
  have hp : 0 < ((graphsOf D).card:ℝ) := by exact_mod_cast card_pos.mpr hne
  obtain ⟨hm',hpow⟩ := hbound _ hm
  have hb := kvEstimate u hd hm' hu hl hn
  let L := Real.log (numEdges D)
  let τ := (D u:ℝ)/(2*L^2)
  have he :
      ((graphsOf D).filter (fun H => (nonLeafNbhdCount H u:ℝ) ≤ τ)) = kvSmall D u ⌊τ⌋₊ := by
    unfold kvSmall
    apply filter_congr
    intro H hH
    have hs := (mem_filter.mp hH).2
    have he : nonLeafNbhdCount H u = (kvHigh D H u).card := by
      unfold nonLeafNbhdCount kvHigh
      congr 1
      apply filter_congr
      intro v _
      rw [← hs v]
      rfl
    rw [he,Nat.le_floor_iff (show 0 ≤ τ by unfold τ; positivity)]
  unfold eventProb
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, he]
  exact (div_le_iff₀ hp).mpr (hb.trans (mul_le_mul_of_nonneg_right hpow hp.le))

end Sub.S11079
