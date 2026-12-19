import Mathlib
import Audit.A3465

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8237

open Audit.A3465

open Finset
open scoped Classical

private lemma typical {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {U W X Y : Finset V} {ε β : ℝ} {n : ℕ}
    (hr : isEpsRegular G ε U W) (hd : β ≤ pairDensity G U W)
    (he : ε < β/100) (hu : U.card = n) (hw : W.card = n)
    (hX : X ⊆ U) (hY : Y ⊆ W) (hx : ε*n ≤ X.card) (hy : ε*n ≤ Y.card) :
    ∃ x ∈ X, (β/2)*Y.card ≤ (degIn G x Y : ℝ) := by
  have hb := fact1_strict G ε U W Y hr hY (by rw [hw]; exact hy)
  rw [hu] at hb
  by_contra! h
  have hs : X ⊆ U.filter (fun x => (degIn G x Y : ℝ) <
      (pairDensity G U W - ε)*Y.card) := by
    intro x hxm
    have hp := hr.1
    exact mem_filter.mpr ⟨hX hxm,(h x hxm).trans_le
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩
  exact hb.not_ge (hx.trans (Nat.cast_le.mpr (card_le_card hs)))

private lemma wide_enough {t β : ℝ} (ht : 0 < t) (hβ : 0 < β) (hβ' : β < 1)
    {s : ℕ} (hs : 2*t/β ≤ s) : t ≤ s ∧ t ≤ β/2*s := by
  have h := (div_le_iff₀ hβ).mp hs
  constructor
  · nlinarith [Nat.cast_nonneg (α := ℝ) s]
  · linarith

private lemma pick_next {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {U W A B : Finset V} {ε β : ℝ} {n : ℕ}
    (hr : isEpsRegular G ε U W) (hd : β ≤ pairDensity G U W)
    (he : ε < β/100) (hu : U.card = n) (hw : W.card = n)
    (hβ : 0 < β) (hβ' : β < 1) (ht : 0 < ε*n)
    (ha : A ⊆ U) (hb : B ⊆ W)
    (x : V) (hx : ε*n ≤ degIn G x A) (hy : 2*(ε*n)/β ≤ B.card) :
    ∃ v ∈ A, G.Adj x v ∧ ε*n ≤ degIn G v B := by
  have hwide := wide_enough ht hβ hβ' hy
  obtain ⟨v,hv,hdeg⟩ := typical hr hd he hu hw
    (show A.filter (G.Adj x) ⊆ U from (filter_subset _ _).trans ha) hb
    (by unfold degIn at hx; exact hx) hwide.1
  exact ⟨v,(mem_filter.mp hv).1,(mem_filter.mp hv).2,hwide.2.trans hdeg⟩

private lemma close_to_reserve {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {U W A R : Finset V} {ε β : ℝ} {n : ℕ}
    (hr : isEpsRegular G ε U W) (hd : β ≤ pairDensity G U W)
    (he : ε < β/100) (hu : U.card = n) (hw : W.card = n)
    (hβ : 0 < β) (ht : 0 < ε*n) (ha : A ⊆ U) (hR : R ⊆ W)
    (x : V) (hx : ε*n ≤ degIn G x A) (hy : ε*n ≤ R.card) :
    ∃ v ∈ A, ∃ z ∈ R, G.Adj x v ∧ G.Adj v z := by
  obtain ⟨v,hv,hdeg⟩ := typical hr hd he hu hw
    (show A.filter (G.Adj x) ⊆ U from (filter_subset _ _).trans ha) hR
    (by unfold degIn at hx; exact hx) hy
  have hp : 0 < (degIn G v R : ℝ) := lt_of_lt_of_le
    (mul_pos (by positivity) (ht.trans_le hy)) hdeg
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  exact ⟨v,(mem_filter.mp hv).1,z,(mem_filter.mp hz).1,(mem_filter.mp hv).2,(mem_filter.mp hz).2⟩

-- R is taken out of the available left vertices in advance. Its members
-- are neighbours of the prescribed right endpoint. Each step uses up
-- one ordinary vertex from either side, and the final step uses R.
private lemma alternating {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {U W R : Finset V} {ε β : ℝ} {n : ℕ}
    (hr : isEpsRegular G ε U W) (hd : β ≤ pairDensity G U W)
    (he : ε < β/100) (hu : U.card = n) (hw : W.card = n)
    (hβ : 0 < β) (hβ' : β < 1) (ht : 0 < ε*n)
    (hsep : Disjoint U W) (w : V) (hwv : w ∈ W)
    (hR : R ⊆ U) (hRw : ∀ z ∈ R, G.Adj z w) (hRc : ε*n ≤ R.card)
    (r : ℕ) (a : V) (A B : Finset V) (ha : a ∈ U) (haR : a ∉ R)
    (hA : A ⊆ U) (hB : B ⊆ W) (haA : a ∉ A) (hwB : w ∉ B)
    (hAR : Disjoint A R) (haB : ε*n ≤ degIn G a B)
    (hca : r+2*(ε*n)/β ≤ (A.card:ℝ)+1) (hcb : r+2*(ε*n)/β ≤ (B.card:ℝ)) :
    ∃ p : G.Walk a w, p.IsPath ∧ p.length = 2*(r+1)+1 ∧
      ∀ v ∈ p.support, v = a ∨ v = w ∨ v ∈ A ∨ v ∈ B ∨ v ∈ R := by
  have rev := isEpsRegular_symm G ε U W hr
  have drev : β ≤ pairDensity G W U := by rw [pairDensity_comm]; exact hd
  have sep {u v : V} (h₁ : u ∈ U) (h₂ : v ∈ W) : u ≠ v :=
    fun h => disjoint_left.mp hsep h₁ (h.symm ▸ h₂)
  induction r generalizing a A B with
  | zero =>
    obtain ⟨b,hb,z,hz,hab,hbz⟩ :=
      close_to_reserve rev drev he hw hu hβ ht hB hR a haB hRc
    have hzw := hRw z hz
    have hn : b ≠ w := by rintro rfl; contradiction
    have hn' : a ≠ z := by rintro rfl; contradiction
    refine ⟨.cons hab (.cons hbz (.cons hzw .nil)),?_,rfl,?_⟩
    · simp [SimpleGraph.Walk.cons_isPath_iff,hab.ne,hbz.ne,hzw.ne,hn,hn',sep ha hwv]
    intro v hv
    simp only [SimpleGraph.Walk.support_cons,SimpleGraph.Walk.support_nil,
      List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr (.inr (.inl hb)))
    · exact .inr (.inr (.inr (.inr hz)))
    · exact .inr (.inl rfl)
  | succ r ih =>
    push_cast at hca hcb
    obtain ⟨b,hb,hab,hba⟩ :=
      pick_next rev drev he hw hu hβ hβ' ht hB hA a haB (by linarith)
    have eb : ((B.erase b).card:ℝ)+1 = B.card := by
      exact_mod_cast card_erase_add_one hb
    obtain ⟨z,hz,hbz,hzb⟩ :=
      pick_next hr hd he hu hw hβ hβ' ht hA ((erase_subset b B).trans hB)
        b hba (by linarith)
    have ez : ((A.erase z).card:ℝ)+1 = A.card := by
      exact_mod_cast card_erase_add_one hz
    obtain ⟨p,hp,hl,hs⟩ := ih z (A.erase z) (B.erase b) (hA hz)
      (disjoint_left.mp hAR hz) ((erase_subset z A).trans hA) ((erase_subset b B).trans hB)
      (notMem_erase _ _) (fun h => hwB (mem_erase.mp h).2)
      (Disjoint.mono_left (erase_subset z A) hAR) hzb (by linarith) (by linarith)
    have bfree : b ∉ p.support := by
      intro h
      rcases hs b h with heq | heq | hm | hm | hm
      · exact hbz.ne heq
      · exact hwB (heq ▸ hb)
      · exact sep (hA (mem_erase.mp hm).2) (hB hb) rfl
      · exact (mem_erase.mp hm).1 rfl
      · exact sep (hR hm) (hB hb) rfl
    have afree : a ∉ p.support := by
      intro h
      rcases hs a h with heq | heq | hm | hm | hm
      · exact haA (heq.symm ▸ hz)
      · exact sep ha hwv heq
      · exact haA (mem_erase.mp hm).2
      · exact sep ha (hB (mem_erase.mp hm).2) rfl
      · exact haR hm
    refine ⟨.cons hab (.cons hbz p), (hp.cons bfree).cons (by simp [hab.ne,afree]),?_,?_⟩
    · simp only [SimpleGraph.Walk.length_cons,hl]
      omega
    intro v hv
    simp only [SimpleGraph.Walk.support_cons,List.mem_cons] at hv
    rcases hv with rfl | rfl | h
    · exact .inl rfl
    · exact .inr (.inr (.inr (.inl hb)))
    rcases hs v h with rfl | h | hm | hm | hm
    · exact .inr (.inr (.inl hz))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (mem_erase.mp hm).2))
    · exact .inr (.inr (.inr (.inl (mem_erase.mp hm).2)))
    · exact .inr (.inr (.inr (.inr hm)))

private lemma filtered_degree {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (S : Finset V) : degIn G v S = (S.filter (G.Adj v)).card := by
  unfold degIn
  apply congrArg Finset.card
  congr 1

private lemma endpoint_capacity {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε β : ℝ} {n : ℕ}
    (he : ε < β/100) (hn : 4 < β*n)
    (a z : V) (B : Finset V) (h : ∀ v, G.Adj a v → v ∈ B)
    (ha : 4*β*n/5 ≤ G.degree a) : ε*n ≤ degIn G a (B.erase z) := by
  have hc : G.degree a ≤ degIn G a (B.erase z)+1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    rw [filtered_degree]
    apply le_trans _ (card_insert_le z _)
    apply card_le_card
    intro v hv
    have had := G.mem_neighborFinset a v |>.mp hv
    by_cases hne : v = z
    · exact mem_insert.mpr (Or.inl hne)
    exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨hne,h v had⟩,had⟩))
  have hc' : (G.degree a : ℝ) ≤ degIn G a (B.erase z)+1 := by exact_mod_cast hc
  linarith [mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg (α := ℝ) n)]

theorem prove_claim_7 : Audit.A3465.claim_7 := by
  intro β hβ hβ'
  refine ⟨⌈4/β⌉₊,?_⟩
  intro n hn V _ _ G _ U W ε hd _ hb hu hw he hε hr hp l hl hl' u hU w hW hdu hdw
  have hn' : 4 < β*n := by
    rw [mul_comm]
    exact (div_lt_iff₀ hβ).mp ((Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hn))
  have ht : 0 < ε*n := mul_pos he (by exact_mod_cast (show 0 < n by omega))
  have hu' (v : V) (h : G.Adj u v) : v ∈ W :=
    ((hb _ _ h).resolve_right (fun h' => disjoint_left.mp hd hU h'.1)).2
  have hw' (v : V) (h : G.Adj w v) : v ∈ U :=
    ((hb _ _ h).resolve_left (fun h' => disjoint_left.mp hd h'.1 hW)).2
  have h1 := endpoint_capacity G hε hn' u w W hu' hdu
  have h2 := endpoint_capacity G hε hn' w u U hw' hdw
  have hR : ⌈ε*n⌉₊ ≤ ((U.erase u).filter (fun v => G.Adj w v)).card := by
    rw [Nat.ceil_le]
    rw [filtered_degree] at h2
    exact h2
  obtain ⟨R,hR,hc⟩ := exists_subset_card_eq hR
  have hrU : R ⊆ U.erase u := hR.trans (filter_subset _ _)
  have hz (z : V) (h : z ∈ R) : G.Adj z w := (mem_filter.mp (hR h)).2.symm
  have main : ((U.erase u \ R).card:ℝ) + R.card + 1 = n := by
    exact_mod_cast (show (U.erase u \ R).card + R.card + 1 = n by
      rw [card_sdiff_add_card_eq_card hrU,card_erase_add_one hU,hu])
  have other : ((W.erase w).card:ℝ)+1 = n := by
    exact_mod_cast (card_erase_add_one hW).trans hw
  have hceil : (R.card:ℝ) < ε*n+1 := by rw [hc]; exact Nat.ceil_lt_add_one ht.le
  have hRsize : ε*n ≤ R.card := by rw [hc]; exact Nat.le_ceil _
  have hfrac : ε*n ≤ 3*(ε*n)/β := by
    rw [le_div_iff₀ hβ]
    nlinarith
  obtain ⟨r,rfl⟩ : ∃ r, l = r+1 := ⟨l-1,by omega⟩
  push_cast at hl'
  have hslack : (r:ℝ)+1+5*(ε*n)/β ≤ n := by
    rw [← mul_assoc]
    linarith
  rw [show 5*(ε*n)/β = 2*(ε*n)/β + 3*(ε*n)/β by ring] at hslack
  have hca : (r:ℝ) + 2*(ε*n)/β ≤ ((U.erase u \ R).card:ℝ)+1 := by linarith
  have hcb : (r:ℝ) + 2*(ε*n)/β ≤ ((W.erase w).card:ℝ) := by linarith
  obtain ⟨p,hp',hlp,_⟩ := alternating hr hp hε hu hw hβ hβ' ht hd w hW
    (hrU.trans (erase_subset _ _)) hz hRsize r u (U.erase u \ R) (W.erase w) hU
    (fun h => (mem_erase.mp (hrU h)).1 rfl) (sdiff_subset.trans (erase_subset _ _))
    (erase_subset _ _) (fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl)
    (notMem_erase _ _) (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2) h1 hca hcb
  exact ⟨p,hp',hlp⟩

-- In the printed lemma only α > 2δ is required. This counterexample
-- concerns large α, not the smaller value used later in the paper.
theorem refute_claim_9 : ¬ Audit.A3465.claim_9 := by
  intro h
  let δ := (10 : ℝ)⁻¹ ^ 16
  let α := δ⁻¹ ^ 16
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ < (10:ℝ)⁻¹ ^ 15 := by norm_num [δ]
  have ha : 2*δ < α := by norm_num [α,δ]
  have ha' : 0 < α := by unfold α; positivity
  have hn : Real.exp (δ⁻¹ ^ 16 / α) ≤ (↑(3:ℕ):ℝ) := by
    change Real.exp (α/α) ≤ _
    rw [div_self ha'.ne']
    norm_num
    linarith [Real.exp_one_lt_d9]
  let G : SimpleGraph (Fin 3) := ⊥
  have hc (m : ℕ) (_ : Odd m) (hm : containsCycle G m) : (m : ℝ) ≤ α * (↑(3:ℕ):ℝ) := by
    have hh := cycle_length_le_card hm
    rw [Fintype.card_fin] at hh
    exact (show (m:ℝ) ≤ 3 by exact_mod_cast hh).trans (by norm_num [α,δ])
  obtain ⟨A,B,_,_,hu,_,hA,hB,_⟩ :=
    h δ α hd hd' ha 3 hn (Fin 3) G (Fintype.card_fin _) hc
  have zero (S : Finset (Fin 3))
      (hs : S = ∅ ∨ α*δ*(↑(3:ℕ):ℝ)/2 ≤ S.card) : S = ∅ := by
    refine hs.resolve_right fun hb => ?_
    have hh : (S.card:ℝ) ≤ 3 := by
      exact_mod_cast (card_le_univ S).trans (Fintype.card_fin 3).le
    exact (show (3:ℝ) < α*δ*(↑(3:ℕ):ℝ)/2 by norm_num [α,δ]).not_ge (hb.trans hh)
  have h0 : (0 : Fin 3) ∈ A ∪ B := hu.symm ▸ mem_univ _
  simp [zero A hA,zero B hB] at h0

open SimpleGraph Finset

variable {Z : Type} {H : SimpleGraph Z} {x y z : Z} {S T : Set Z}

private def strand (H : SimpleGraph Z) (x y : Z) (S : Set Z) : Prop :=
  ∃ p : H.Walk x y, p.IsPath ∧ ∀ w, w ∈ p.support ↔ w ∈ S

private def loopSet (H : SimpleGraph Z) (S : Set Z) : Prop :=
  ∃ x : Z, ∃ p : H.Walk x x, p.support.tail.Nodup ∧ ∀ w, w ∈ p.support.tail ↔ w ∈ S

private lemma tail_free {p : H.Walk x y} (hp : p.IsPath) : x ∉ p.support.tail :=
  (List.nodup_cons.mp (show (x :: p.support.tail).Nodup by
    rw [p.cons_tail_support]; exact hp.support_nodup)).1

private lemma in_tail {p : H.Walk x y} {w : Z} (h : w ∈ p.support) (hne : w ≠ x) :
    w ∈ p.support.tail := by
  have : w ∈ x :: p.support.tail := by rwa [p.cons_tail_support]
  exact (List.mem_cons.mp this).resolve_left hne

private lemma reverse_strand (h : strand H x y S) : strand H y x S := by
  obtain ⟨p,hp,hs⟩ := h
  exact ⟨p.reverse,hp.reverse,fun w => by rw [p.support_reverse,List.mem_reverse,hs]⟩

private lemma combine_strands (h : strand H x y S) (g : strand H y z T)
    (hd : ∀ v ∈ S, v ∈ T → v = y) : strand H x z (S ∪ T) := by
  obtain ⟨p,hp,hs⟩ := h
  obtain ⟨q,hq,ht⟩ := g
  refine ⟨p.append q,(Walk.isPath_append _ _).mpr ⟨hp,hq.tail,?_⟩,fun w => ?_⟩
  · intro v hv hq'
    have he := hd v ((hs v).mp hv) ((ht v).mp (List.mem_of_mem_tail hq'))
    exact tail_free hq (he ▸ hq')
  · rw [Walk.mem_support_append_iff,hs,ht,Set.mem_union]

private lemma bridge_edge {u : Z} (h : strand H x y S) (g : strand H z u T)
    (e : H.Adj y z) (hd : Disjoint S T) : strand H x u (S ∪ T) := by
  obtain ⟨p,hp,hs⟩ := h
  obtain ⟨q,hq,ht⟩ := g
  have hz := (ht z).mp q.start_mem_support
  have hn : z ∉ p.support := fun a => Set.disjoint_left.mp hd ((hs z).mp a) hz
  have ht' : strand H x z (S ∪ {z}) := by
    refine ⟨p.concat e,hp.concat hn e,?_⟩
    intro w
    simp [Walk.support_concat,hs,or_comm]
  have he : (S ∪ {z}) ∪ T = S ∪ T := by
    rw [Set.union_assoc,Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hz)]
  rw [←he]
  apply combine_strands ht' ⟨q,hq,ht⟩
  rintro v (hv | hv) hv'
  · exact (Set.disjoint_left.mp hd hv hv').elim
  · exact hv

private lemma close_strands (h : strand H x y S) (g : strand H y x T) (hne : x ≠ y)
    (hd : ∀ v ∈ S, v ∈ T → v = x ∨ v = y) : loopSet H (S ∪ T) := by
  obtain ⟨p,hp,hs⟩ := h
  obtain ⟨q,hq,ht⟩ := g
  refine ⟨x,p.append q,?_,?_⟩
  · rw [Walk.tail_support_append,List.nodup_append']
    refine ⟨hp.support_nodup.tail,hq.support_nodup.tail,?_⟩
    intro w hw hw'
    rcases hd w ((hs w).mp (List.mem_of_mem_tail hw))
      ((ht w).mp (List.mem_of_mem_tail hw')) with rfl | rfl
    · exact tail_free hp hw
    · exact tail_free hq hw'
  intro v
  rw [Walk.tail_support_append,List.mem_append,Set.mem_union,←hs,←ht]
  constructor
  · exact Or.imp List.mem_of_mem_tail List.mem_of_mem_tail
  · rintro (h | h)
    · by_cases hv : v = x
      · exact .inr (hv.symm ▸ in_tail q.end_mem_support hne)
      exact .inl (in_tail h hv)
    · by_cases hv : v = y
      · exact .inl (hv.symm ▸ in_tail p.end_mem_support hne.symm)
      exact .inr (in_tail h hv)

private lemma walk_boundary {U : Type} {G : SimpleGraph U} {a b : U}
    (p : G.Walk a b) (P : U → Prop) (ha : P a) (hb : ¬P b) :
    ∃ u v, P u ∧ ¬P v ∧ G.Adj u v := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons i j k e q ih =>
    by_cases h : P j
    · exact ih h hb
    exact ⟨i,j,ha,h,e⟩

private lemma bypass_vertex [Fintype Z] (h : isTwoConnected H) (P : Z → Prop)
    {r a b : Z} (ha : P a) (hb : ¬P b) (har : a ≠ r) (hbr : b ≠ r) :
    ∃ u v, P u ∧ ¬P v ∧ u ≠ r ∧ v ≠ r ∧ H.Adj u v := by
  let A : Set Z := {r}ᶜ
  let u : A := ⟨a,har⟩
  let v : A := ⟨b,hbr⟩
  obtain ⟨p⟩ := (h.2 r).preconnected u v
  obtain ⟨s,t,hs,ht,e⟩ := walk_boundary p (fun x => P x.1) ha hb
  exact ⟨s.1,t.1,hs,ht,s.2,t.2,e⟩

private lemma other_point [Fintype Z] (h : isTwoConnected H) (a b : Z) :
    ∃ r, a ≠ r ∧ b ≠ r := by
  classical
  have h1 : ({a,b} : Finset Z).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  obtain ⟨r,_,hr⟩ := exists_mem_notMem_of_card_lt_card (s := ({a,b} : Finset Z))
    (t := univ) (by rw [card_univ]; exact h1.trans_lt h.1)
  exact ⟨r,fun he => hr (by simp [he]),fun he => hr (by simp [he])⟩

private lemma two_nbrs [Fintype Z] (h : isTwoConnected H) (a : Z) :
    ∃ b c, H.Adj a b ∧ H.Adj a c ∧ b ≠ c := by
  obtain ⟨r,har,_⟩ := other_point h a a
  have next (r : Z) (har : a ≠ r) : ∃ b, b ≠ r ∧ H.Adj a b := by
    obtain ⟨z,haz,hrz⟩ := other_point h a r
    obtain ⟨u,v,hu,_,_,hv,e⟩ := bypass_vertex h (· = a) rfl haz.symm har hrz.symm
    exact ⟨v,hv,hu ▸ e⟩
  obtain ⟨b,_,hb⟩ := next r har
  obtain ⟨c,hc,e⟩ := next b hb.ne
  exact ⟨b,c,hb,e,hc.symm⟩

private def desired [Fintype Z] (H : SimpleGraph Z) [DecidableRel H.Adj] :=
  ∃ m, min (2 * H.minDegree) (Fintype.card Z) ≤ m ∧ containsCycle H m

private def maximalLength (H : SimpleGraph Z) (k : ℕ) :=
  ∀ {u v : Z} (p : H.Walk u v), p.IsPath → p.length ≤ k

private lemma longest [Fintype Z] (h : isTwoConnected H) :
    ∃ x y : Z, ∃ p : H.Walk x y, p.IsPath ∧ 2 ≤ p.length ∧ maximalLength H p.length := by
  classical
  have hc := h.1
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card Z)
  obtain ⟨b,c,hb,hc',hne⟩ := two_nbrs h a
  let P (l : ℕ) := ∃ x y, ∃ p : H.Walk x y, p.IsPath ∧ p.length = l
  have hp : P 2 := ⟨b,c,.cons hb.symm (.cons hc' .nil), by
    simp [Walk.cons_isPath_iff,hb.ne.symm,hc'.ne,hne],rfl⟩
  let m := Nat.findGreatest P (Fintype.card Z)
  have hm : 2 ≤ m := Nat.le_findGreatest (by omega : 2 ≤ Fintype.card Z) hp
  obtain ⟨x,y,p,hp',hl⟩ := Nat.findGreatest_spec (by omega : 2 ≤ Fintype.card Z) hp
  refine ⟨x,y,p,hp',hl.symm ▸ hm,?_⟩
  intro u v q hq
  rw [hl]
  apply Nat.le_findGreatest _ (show P q.length from ⟨u,v,q,hq,rfl⟩)
  have h1 := card_le_univ q.support.toFinset
  rw [List.toFinset_card_of_nodup hq.support_nodup,q.length_support] at h1
  omega

private structure LinePath (H : SimpleGraph Z) (k : ℕ) where
  f : Fin (k+1) → Z
  inj : Function.Injective f
  step : ∀ i j : Fin (k+1), i.val+1 = j.val → H.Adj (f i) (f j)
  ends : ∀ i, i = 0 ∨ i = Fin.last k → ∀ v, H.Adj (f i) v → ∃ j, f j = v

variable {k : ℕ}

private lemma as_line {p : H.Walk x y} (hp : p.IsPath) (hm : maximalLength H p.length) :
    Nonempty (LinePath H p.length) := by
  let f (i : Fin (p.length+1)) := p.getVert i.val
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · intro i j he
    exact Fin.ext (hp.getVert_injOn (show i.val ≤ p.length by omega)
      (show j.val ≤ p.length by omega) he)
  · intro i j h
    unfold f
    rw [←h]
    exact p.adj_getVert_succ (by omega)
  intro i hi v hv
  have hmem : v ∈ p.support := by
    by_contra hn
    rcases hi with rfl | rfl
    · have ha : H.Adj v x := by simpa [f] using hv.symm
      have := hm (.cons ha p) (hp.cons hn)
      rw [Walk.length_cons] at this
      omega
    · have ha : H.Adj y v := by simpa [f] using hv
      have := hm _ (hp.concat hn ha)
      rw [Walk.length_concat] at this
      omega
  obtain ⟨j,hj,hjl⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
  exact ⟨⟨j,by omega⟩,hj⟩

private def interval (P : LinePath H k) (i j : Fin (k+1)) : Set Z :=
  {v | ∃ r, i ≤ r ∧ r ≤ j ∧ P.f r = v}

private lemma segment (P : LinePath H k) (i j : Fin (k+1)) (h : i ≤ j) :
    strand H (P.f i) (P.f j) (interval P i j) := by
  have single (r : Fin (k+1)) : strand H (P.f r) (P.f r) (interval P r r) := by
    refine ⟨.nil,.nil,fun v => ?_⟩
    simp only [Walk.support_nil,List.mem_singleton,interval,Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      exact ⟨r,le_rfl,le_rfl,rfl⟩
    · rintro ⟨u,h1,h2,rfl⟩
      rw [le_antisymm h2 h1]
  induction j using Fin.induction with
  | zero =>
    have h0 : (0 : Fin (k+1)).val = 0 := rfl
    have : i = 0 := by omega
    subst i
    exact single _
  | succ j ih =>
    have hnext : j.castSucc.val + 1 = j.succ.val := rfl
    by_cases he : i = j.succ
    · subst i
      exact single _
    have hi : i ≤ j.castSucc := by omega
    obtain ⟨p,hp,hs⟩ := ih hi
    have hn : P.f j.succ ∉ p.support := by
      intro h'
      obtain ⟨r,_,hr,hr'⟩ := (hs _).mp h'
      have := P.inj hr'
      omega
    have e := P.step j.castSucc j.succ rfl
    refine ⟨p.concat e,hp.concat hn e,fun v => ?_⟩
    rw [Walk.support_concat,List.mem_append,List.mem_singleton,hs]
    constructor
    · rintro (⟨r,hr1,hr2,rfl⟩ | rfl)
      · exact ⟨r,hr1,by omega,rfl⟩
      · exact ⟨_,h,le_rfl,rfl⟩
    · rintro ⟨r,hr1,hr2,rfl⟩
      by_cases hl : r = j.succ
      · exact .inr (congrArg P.f hl)
      exact .inl ⟨r,hr1,by omega,rfl⟩

private noncomputable def nbr (P : LinePath H k) (i : Fin (k+1)) : Finset (Fin (k+1)) := by
  classical
  exact univ.filter fun j => H.Adj (P.f i) (P.f j)

private lemma index_adj {P : LinePath H k} {i j : Fin (k+1)} :
    j ∈ nbr P i ↔ H.Adj (P.f i) (P.f j) := by simp [nbr]

private lemma nbr_lower [Fintype Z] [DecidableRel H.Adj] (P : LinePath H k)
    (i : Fin (k+1)) (hi : i = 0 ∨ i = Fin.last k) : H.minDegree ≤ (nbr P i).card := by
  apply le_trans (H.minDegree_le_degree (P.f i))
  rw [← H.card_neighborFinset_eq_degree]
  apply le_of_eq
  symm
  apply card_bij (fun j _ => P.f j)
  · exact fun j hj => (H.mem_neighborFinset _ _).mpr (index_adj.mp hj)
  · exact fun _ _ _ _ he => P.inj he
  intro v hv
  obtain ⟨j,rfl⟩ := P.ends i hi v ((H.mem_neighborFinset _ _).mp hv)
  exact ⟨j,index_adj.mpr ((H.mem_neighborFinset _ _).mp hv),rfl⟩

private lemma min_two [Fintype Z] [DecidableEq Z] [DecidableRel H.Adj]
    (h : isTwoConnected H) : 2 ≤ H.minDegree := by
  have hn := h.1
  let _ : Nonempty Z := Fintype.card_pos_iff.mp (by omega)
  apply H.le_minDegree_of_forall_le_degree
  intro a
  obtain ⟨b,c,hb,hc,hne⟩ := two_nbrs h a
  rw [← H.card_neighborFinset_eq_degree]
  have hs : ({b,c} : Finset Z) ⊆ H.neighborFinset a :=
    insert_subset ((H.mem_neighborFinset _ _).mpr hb)
      (singleton_subset_iff.mpr ((H.mem_neighborFinset _ _).mpr hc))
  simpa [hne] using card_le_card hs

-- A cycle at least as long as the longest path's vertex set must span:
-- otherwise cut it at an edge leading to the outside.
private lemma achieves [Fintype Z] [DecidableEq Z] [DecidableRel H.Adj]
    (h : isTwoConnected H) (hk : 2 ≤ k) (hm : maximalLength H k)
    (hs : loopSet H S)
    (hc : ∀ D : Finset Z, (∀ v, v ∈ D ↔ v ∈ S) →
      2*H.minDegree ≤ D.card ∨ k+1 ≤ D.card) : desired H := by
  obtain ⟨a,p,hp,hs⟩ := hs
  let D := p.support.tail.toFinset
  have hd : D.card = p.length := by
    unfold D
    rw [List.toFinset_card_of_nodup hp,List.length_tail,p.length_support,Nat.add_sub_cancel]
  have hl := hc D (fun v => by simp [D,hs])
  have h3 : 3 ≤ p.length := by have := min_two h; omega
  have hp' : p.IsCycle := by
    refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' ?_,h3⟩
    rw [p.support_tail_of_not_nil (fun hn => by
      have := Walk.length_eq_zero_iff.mpr hn
      omega)]
    exact hp
  refine ⟨p.length,?_,a,p,hp',rfl⟩
  by_contra! hlt
  obtain ⟨u,hu⟩ := card_pos.mp (show D.card > 0 by omega)
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card
    (s := D) (t := univ) (by rw [card_univ]; omega)
  obtain ⟨r,hur,hwr⟩ := other_point h u w
  obtain ⟨v,z,hv,hz,_,_,e⟩ := bypass_vertex h (· ∈ D) hu hw hur hwr
  have hv' : v ∈ p.support := List.mem_of_mem_tail (List.mem_toFinset.mp hv)
  have ht := Walk.IsCycle.rotate hv' hp'
  have hz' : z ∉ (p.rotate v hv').tail.support := by
    rw [Walk.support_tail_of_not_nil _ ht.not_nil,(p.support_rotate v hv').mem_iff]
    exact fun he => hz (List.mem_toFinset.mpr he)
  have ht' := hm _ (ht.isPath_tail.concat hz' e)
  rw [Walk.length_concat,Walk.length_tail,Walk.length_rotate] at ht'
  omega

private lemma left_arc (P : LinePath H k) {j r a : Fin (k+1)}
    (hj : j < r) (ha : r ≤ a) (hr : r ∈ nbr P 0) :
    strand H (P.f a) (P.f j) (interval P r a ∪ interval P 0 j) := by
  apply bridge_edge (reverse_strand (segment P r a ha)) (segment P 0 j (Fin.zero_le j))
    (index_adj.mp hr).symm
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,hi,_,rfl⟩ ⟨l,_,hl,h⟩
  have := P.inj h
  omega

private lemma right_arc (P : LinePath H k) {b r t : Fin (k+1)}
    (hb : b ≤ r) (ht : r < t) (hr : r ∈ nbr P (Fin.last k)) :
    strand H (P.f b) (P.f t) (interval P b r ∪ interval P t (Fin.last k)) := by
  apply bridge_edge (segment P b r hb) (reverse_strand (segment P t _ (Fin.le_last t)))
    (index_adj.mp hr).symm
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,_,hi,rfl⟩ ⟨l,hl,_,h⟩
  have := P.inj h
  omega

private def outsideGap (P : LinePath H k) (j r : Fin (k+1)) : Set Z :=
  {v | ∃ i, (i ≤ j ∨ r ≤ i) ∧ P.f i = v}

private lemma cross_loop (P : LinePath H k) {j r : Fin (k+1)}
    (hj : j ∈ nbr P (Fin.last k)) (hr : r ∈ nbr P 0) (hjr : j < r) :
    loopSet H (outsideGap P j r) := by
  have h1 := left_arc P hjr le_rfl hr
  have h2 := right_arc P le_rfl hjr hj
  have heq : outsideGap P j r =
      (interval P r r ∪ interval P 0 j) ∪
      (interval P j j ∪ interval P r (Fin.last k)) := by
    ext v
    constructor
    · rintro ⟨i,hi,rfl⟩
      rcases hi with hi | hi
      · exact .inl (.inr ⟨i,Fin.zero_le i,hi,rfl⟩)
      · exact .inr (.inr ⟨i,hi,Fin.le_last i,rfl⟩)
    · rintro ((⟨i,hi,_,rfl⟩ | ⟨i,_,hi,rfl⟩) | (⟨i,_,hi,rfl⟩ | ⟨i,hi,_,rfl⟩))
      all_goals exact ⟨i,by omega,rfl⟩
  rw [heq]
  apply close_strands h1 h2 (P.inj.ne hjr.ne.symm)
  rintro v (⟨i,hi,hi',rfl⟩ | ⟨i,hi,hi',rfl⟩) (⟨l,hl,hl',e⟩ | ⟨l,hl,hl',e⟩)
  all_goals
    have := P.inj e
    exact Or.imp (congrArg P.f) (congrArg P.f) (show i = r ∨ i = j by omega)

private lemma gap_mem {P : LinePath H k} {j r i : Fin (k+1)} (h : i ≤ j ∨ r ≤ i) :
    P.f i ∈ outsideGap P j r := ⟨i,h,rfl⟩

private lemma no_consecutive [Fintype Z] [DecidableEq Z] [DecidableRel H.Adj]
    (h : isTwoConnected H) (hk : 2 ≤ k) (hm : maximalLength H k) (hn : ¬desired H)
    (P : LinePath H k) (j r : Fin (k+1))
    (hj : j ∈ nbr P (Fin.last k)) (hr : r ∈ nbr P 0) : j.val+1 ≠ r.val := by
  intro e
  apply hn
  apply achieves h hk hm (cross_loop P hj hr (by omega))
  intro D hd
  right
  have sub : univ.image P.f ⊆ D := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact (hd _).mpr (gap_mem (by omega))
  simpa only [card_image_of_injective _ P.inj,card_univ,Fintype.card_fin] using card_le_card sub

-- Shift the neighbours of the first vertex back by one position. The
-- first one after the gap is mapped instead to the last vertex. The
-- shifted set is disjoint from the neighbours of the last vertex.
private lemma separated_order [Fintype Z] [DecidableEq Z] [DecidableRel H.Adj]
    (h : isTwoConnected H) (hk : 2 ≤ k) (hm : maximalLength H k) (hn : ¬desired H)
    (P : LinePath H k) (a b : Fin (k+1))
    (ha : a ∈ nbr P 0) (hb : b ∈ nbr P (Fin.last k)) : a ≤ b := by
  by_contra! hba
  let A := nbr P 0
  let B := nbr P (Fin.last k)
  let Y := B.filter (· < a)
  have hy : Y.Nonempty := ⟨b,mem_filter.mpr ⟨hb,hba⟩⟩
  let j := Y.max' hy
  obtain ⟨hj,hja⟩ := mem_filter.mp (Y.max'_mem hy)
  let X := A.filter (j < ·)
  have hx : X.Nonempty := ⟨a,mem_filter.mpr ⟨ha,hja⟩⟩
  let r := X.min' hx
  have hr : r ∈ A := (mem_filter.mp (X.min'_mem hx)).1
  have hjr : j < r := (mem_filter.mp (X.min'_mem hx)).2
  have hra : r ≤ a := X.min'_le _ (mem_filter.mpr ⟨ha,hja⟩)
  have h0 : (0 : Fin (k+1)).val = 0 := rfl
  have hl : (Fin.last k).val = k := rfl
  let g (i : Fin (k+1)) : Fin (k+1) :=
    if i = r then Fin.last k else ⟨i.val-1,by omega⟩
  have pos (i : Fin (k+1)) (hi : i ∈ A) : i.val > 0 := by
    have he : i ≠ 0 := fun e => (index_adj.mp hi).ne (congrArg P.f e.symm)
    omega
  have gi : Set.InjOn g ↑A := by
    intro i hi l h' he
    have h1 := pos i hi
    have h2 := pos l h'
    have h3 := congrArg Fin.val he
    unfold g at h3
    split_ifs at h3 <;> simp only at h3 <;> omega
  have dis : Disjoint (A.image g) B := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    by_cases e : i = r
    · have hl' : g i = Fin.last k := by simp [g,e]
      exact (index_adj.mp hv').ne (congrArg P.f hl'.symm)
    have he := no_consecutive h hk hm hn P _ _ hv' hi
    have hi' := pos i hi
    have hu : (g i).val = i.val-1 := by simp [g,e]
    omega
  apply hn
  apply achieves h hk hm (cross_loop P (j := j) hj hr hjr)
  intro D hd
  have hs : (A.image g ∪ B).image P.f ⊆ D := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    apply (hd _).mpr
    apply gap_mem
    rcases mem_union.mp hi with hi | hi
    · obtain ⟨l,hli,rfl⟩ := mem_image.mp hi
      by_cases e : l = r
      · exact .inr (by simp [g,e,Fin.le_last])
      have ge : (g l).val = l.val-1 := by simp [g,e]
      by_cases he : j < l
      · have hr' : r ≤ l := X.min'_le _ (mem_filter.mpr ⟨hli,he⟩)
        omega
      omega
    by_cases hia : i < a
    · exact .inl (Y.le_max' _ (mem_filter.mpr ⟨hi,hia⟩))
    omega
  have hc := card_le_card hs
  rw [card_image_of_injective _ P.inj,card_union_of_disjoint dis,card_image_of_injOn gi] at hc
  exact .inl (by rw [two_mul]; exact (add_le_add (nbr_lower P _ (.inl rfl))
    (nbr_lower P _ (.inr rfl))).trans hc)

-- The frontier before i consists of vertices reachable from an earlier
-- path vertex without passing through a second vertex of the path.
private def frontOf (P : LinePath H k) (i : Fin (k+1)) (v : Z) : Prop :=
  ∃ s < i, ∃ p : H.Walk (P.f s) v, ∀ j, P.f j ∈ p.support → j = s

private lemma on_front (P : LinePath H k) (i j : Fin (k+1)) :
    frontOf P i (P.f j) ↔ j < i := by
  constructor
  · rintro ⟨s,hs,p,hp⟩
    rw [hp j p.end_mem_support]
    exact hs
  intro h
  exact ⟨j,h,.nil,fun t ht => P.inj (by simpa using ht)⟩

private lemma front_mono {P : LinePath H k} {i j : Fin (k+1)} {v : Z}
    (h : i ≤ j) (hv : frontOf P i v) : frontOf P j v := by
  obtain ⟨s,hs,p,hp⟩ := hv
  exact ⟨s,hs.trans_le h,p,hp⟩

private lemma lands {P : LinePath H k} {i : Fin (k+1)} {u v : Z}
    (hu : frontOf P i u) (e : H.Adj u v) (hv : ¬frontOf P i v) :
    ∃ j, P.f j = v := by
  by_contra! he
  obtain ⟨s,hs,p,hp⟩ := hu
  apply hv
  refine ⟨s,hs,p.concat e,?_⟩
  intro j hj
  rw [Walk.support_concat,List.mem_append,List.mem_singleton] at hj
  exact hp j (hj.resolve_right (he j))

private def passes (P : LinePath H k) (i t : Fin (k+1)) : Prop :=
  i < t ∧ ∃ v, frontOf P i v ∧ H.Adj v (P.f t)

private lemma furthest [Fintype Z] (h : isTwoConnected H) (P : LinePath H k)
    (i : Fin (k+1)) (hi : 0 < i) (hi' : i < Fin.last k) :
    ∃ t, passes P i t ∧ ∀ u, passes P i u → u ≤ t := by
  classical
  have h0 := (on_front P i 0).mpr hi
  have hl : ¬frontOf P i (P.f (Fin.last k)) := fun hv => hi'.not_ge ((on_front _ _ _).mp hv).le
  obtain ⟨u,v,hu,hv,_,hne,e⟩ :=
    bypass_vertex h (frontOf P i) h0 hl (P.inj.ne hi.ne) (P.inj.ne hi'.ne.symm)
  obtain ⟨j,rfl⟩ := lands hu e hv
  have hij : i < j := lt_of_le_of_ne
    (le_of_not_gt fun h' => hv ((on_front _ _ _).mpr h')) (fun h' => hne (congrArg P.f h'.symm))
  let B := univ.filter (passes P i)
  have hb : B.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hij,u,hu,e⟩⟩
  exact ⟨B.max' hb,(mem_filter.mp (B.max'_mem hb)).2,
    fun t ht => B.le_max' _ (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩

-- Extract the bypass itself, with all intermediate vertices off the path.
private lemma bypass_strand [DecidableEq Z] {P : LinePath H k} {i t : Fin (k+1)}
    (ht : passes P i t) :
    ∃ s < i, ∃ L : Set Z, strand H (P.f s) (P.f t) L ∧
      (∀ v ∈ L, frontOf P i v ∨ v = P.f t) ∧
      (∀ j, P.f j ∈ L → j = s ∨ j = t) := by
  obtain ⟨hlt,v,⟨s,hs,p,hp⟩,e⟩ := ht
  have hn : P.f t ∉ p.bypass.support :=
    fun h => (hs.trans hlt).ne (hp t (p.support_bypass_subset_support h)).symm
  let L : Set Z := {w | w ∈ (p.bypass.concat e).support}
  have splitL (w : Z) : w ∈ L ↔ w ∈ p.bypass.support ∨ w = P.f t := by
    simp [L,Walk.support_concat]
  refine ⟨s,hs,L,⟨_,p.bypass_isPath.concat hn e,fun _ => Iff.rfl⟩,?_,?_⟩
  · intro w hw
    rcases (splitL w).mp hw with h | h
    · exact .inl ⟨s,hs,p.bypass.takeUntil w h,fun j hj =>
        hp j (p.support_bypass_subset_support (p.bypass.support_takeUntil_subset_support h hj))⟩
    exact .inr h
  intro j hj
  rcases (splitL _).mp hj with he | he
  · exact .inl (hp j (p.support_bypass_subset_support he))
  exact .inr (P.inj he)

private lemma backward {x y : Z} (p : H.Walk x y) (A : Z → Prop)
    (hy : ¬A y) (hs : ∀ w ∈ p.support.tail, ∀ v, A v → H.Adj v w → A w) :
    ∀ v ∈ p.support, ¬A v := by
  induction p with
  | nil =>
    rintro v hv
    have he : v = _ := List.mem_singleton.mp hv
    exact he.symm ▸ hy
  | @cons a b c e p ih =>
    rw [Walk.support_cons,List.tail_cons] at hs
    have hn := ih hy (fun w hw => hs w (List.mem_of_mem_tail hw))
    intro v hv
    rw [Walk.support_cons,List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact fun h => hn b p.start_mem_support (hs b p.start_mem_support _ h e)
    exact hn v hv

-- The next bypass cannot hit the previous frontier, for it would then
-- give a reachable landing strictly farther than the previous maximum.
private lemma beyond {P : LinePath H k} {i t s u : Fin (k+1)}
    (hi : i < t) (hm : ∀ j, passes P i j → j ≤ t) (hu : t < u)
    (hL : strand H (P.f s) (P.f u) S)
    (hs : ∀ j, P.f j ∈ S → j = s ∨ j = u) :
    ∀ v ∈ S, ¬frontOf P i v := by
  obtain ⟨p,hp,he⟩ := hL
  have hnu : ¬frontOf P i (P.f u) := fun h =>
    (hi.trans hu).not_ge ((on_front _ _ _).mp h).le
  have ht : ∀ w ∈ p.support.tail, ∀ v, frontOf P i v → H.Adj v w → frontOf P i w := by
    intro w hw v hv e
    by_contra hn
    obtain ⟨j,rfl⟩ := lands hv e hn
    rcases hs j ((he _).mp (List.mem_of_mem_tail hw)) with rfl | rfl
    · exact tail_free hp hw
    exact hu.not_ge (hm _ ⟨hi.trans hu,v,hv,e⟩)
  exact fun v hv => backward p _ hnu ht v ((he _).mpr hv)

private def chainState (P : LinePath H k) (i t : Fin (k+1)) (S : Set Z) : Prop :=
  strand H (P.f i) (P.f t) S ∧ P.f 0 ∈ S ∧
    (∀ a ∈ nbr P 0, P.f a ∈ S) ∧
    ∀ v ∈ S, frontOf P i v ∨ v = P.f i ∨ v = P.f t

-- Open a path which already covers every neighbour of the first endpoint.
private lemma start_chain [DecidableEq Z] (P : LinePath H k) {a t : Fin (k+1)}
    (ha : a ∈ nbr P 0) (hmax : ∀ j ∈ nbr P 0, j ≤ a) (ht : passes P a t) :
    ∃ S, chainState P a t S := by
  obtain ⟨j,hj,L,hL,hfront,hline⟩ := bypass_strand ht
  let X := (nbr P 0).filter (j < ·)
  have hx : X.Nonempty := ⟨a,mem_filter.mpr ⟨ha,hj⟩⟩
  let r := X.min' hx
  obtain ⟨hr,hjr⟩ := mem_filter.mp (X.min'_mem hx)
  have hra : r ≤ a := hmax _ hr
  have hl := left_arc P (j := j) (r := r) hjr hra hr
  let U := interval P r a ∪ interval P 0 j
  have bounds (v : Z) (hv : v ∈ U) : ∃ b ≤ a, P.f b = v := by
    rcases hv with ⟨i,_,hi,rfl⟩ | ⟨i,_,hi,rfl⟩
    · exact ⟨_,hi,rfl⟩
    exact ⟨_,hi.trans hj.le,rfl⟩
  have only (v : Z) (hv : v ∈ U) (hv' : v ∈ L) : v = P.f j := by
    obtain ⟨b,hb,rfl⟩ := bounds _ hv
    rcases hline _ hv' with e | e
    · exact congrArg P.f e
    exact (ht.1.not_ge (e ▸ hb)).elim
  refine ⟨U ∪ L,combine_strands hl hL only,?_,?_,?_⟩
  · exact .inl (.inr ⟨0,le_rfl,Fin.zero_le _,rfl⟩)
  · intro i hi
    by_cases h : j < i
    · have hri : r ≤ i := X.min'_le _ (mem_filter.mpr ⟨hi,h⟩)
      exact .inl (.inl ⟨i,hri,hmax _ hi,rfl⟩)
    exact .inl (.inr ⟨i,Fin.zero_le _,le_of_not_gt h,rfl⟩)
  · rintro v (h | h)
    · obtain ⟨b,hb,rfl⟩ := bounds v h
      rcases hb.eq_or_lt with e | e
      · exact .inr (.inl (congrArg P.f e))
      exact .inl ((on_front _ _ _).mpr e)
    exact (hfront _ h).imp_right Or.inr

private lemma advance_chain [DecidableEq Z] {P : LinePath H k} {i t u : Fin (k+1)}
    (h : chainState P i t S) (hi : i < t) (hm : ∀ j, passes P i j → j ≤ t)
    (hu : passes P t u) : ∃ T, chainState P t u T := by
  obtain ⟨hp,h0,hn,hs⟩ := h
  obtain ⟨s,hst,L,hL,hfront,hline⟩ := bypass_strand hu
  have hout := beyond hi hm hu.1 hL hline
  have his : i ≤ s := by
    obtain ⟨p,_,he⟩ := hL
    exact le_of_not_gt fun h' => hout _ ((he _).mp p.start_mem_support)
      ((on_front _ _ _).mpr h')
  have meet (v : Z) (hv : v ∈ S) (hv' : v ∈ interval P i s) : v = P.f i := by
    obtain ⟨a,ha,ha',rfl⟩ := hv'
    rcases hs _ hv with h | h | h
    · exact (ha.not_gt ((on_front _ _ _).mp h)).elim
    · exact h
    · have := P.inj h
      omega
  have bridge := combine_strands (reverse_strand hp) (segment P i s his) meet
  have htu := hu.1
  have meet' (v : Z) (hv : v ∈ S ∪ interval P i s) (hv' : v ∈ L) : v = P.f s := by
    have bounded (a : Fin (k+1)) (ha : a ≤ t) (he : v = P.f a) : v = P.f s := by
      subst v
      rcases hline _ hv' with g | g
      · exact congrArg P.f g
      exact (htu.not_ge (g ▸ ha)).elim
    rcases hv with hv | ⟨a,_,ha,he⟩
    · rcases hs _ hv with f | e | e
      · exact (hout v hv' f).elim
      · exact bounded i hi.le e
      · exact bounded t le_rfl e
    exact bounded _ (ha.trans hst.le) he.symm
  refine ⟨_,combine_strands bridge hL meet',.inl (.inl h0),fun a ha =>
    .inl (.inl (hn a ha)),?_⟩
  rintro v ((h | ⟨a,_,ha,rfl⟩) | h)
  · rcases hs v h with f | e | e
    · exact .inl (front_mono hi.le f)
    · exact .inl (e.symm ▸ (on_front _ _ _).mpr hi)
    exact .inr (.inl e)
  · exact .inl ((on_front _ _ _).mpr (ha.trans_lt hst))
  exact (hfront _ h).imp_right Or.inr

private lemma end_chain {P : LinePath H k} {i b t : Fin (k+1)}
    (h : chainState P i t S) (hb : b ∈ nbr P (Fin.last k)) (hi : i ≤ b)
    (hmin : ∀ j ∈ nbr P (Fin.last k), b ≤ j) (ht : b < t) :
    ∃ T, loopSet H T ∧ P.f 0 ∈ T ∧ (∀ a ∈ nbr P 0, P.f a ∈ T) ∧
      ∀ a ∈ nbr P (Fin.last k), P.f a ∈ T := by
  obtain ⟨hp,h0,hn,hs⟩ := h
  let X := (nbr P (Fin.last k)).filter (· < t)
  have hx : X.Nonempty := ⟨b,mem_filter.mpr ⟨hb,ht⟩⟩
  let r := X.max' hx
  obtain ⟨hr,hrt⟩ := mem_filter.mp (X.max'_mem hx)
  have hbr : b ≤ r := hmin _ hr
  have harc := right_arc P (hi.trans hbr) (t := t) hrt hr
  have only (v : Z) (hv : v ∈ S) (hv' : v ∈ interval P i r ∪ interval P t (Fin.last k)) :
      v = P.f i ∨ v = P.f t := by
    rcases hs v hv with f | e
    · exfalso
      rcases hv' with ⟨a,ha,_,rfl⟩ | ⟨a,ha,_,rfl⟩
      · exact ha.not_gt ((on_front _ _ _).mp f)
      exact ((hi.trans ht.le).trans ha).not_gt ((on_front _ _ _).mp f)
    exact e
  refine ⟨_,close_strands hp (reverse_strand harc) (P.inj.ne (hi.trans_lt ht).ne) only,
    .inl h0,fun j hj => .inl (hn _ hj),?_⟩
  intro j hj
  by_cases hjt : j < t
  · have hjr : j ≤ r := X.le_max' _ (mem_filter.mpr ⟨hj,hjt⟩)
    exact .inr (.inl ⟨j,hi.trans (hmin _ hj),hjr,rfl⟩)
  exact .inr (.inr ⟨j,le_of_not_gt hjt,Fin.le_last _,rfl⟩)

-- A maximal trailing index i must have its opposite endpoint strictly
-- beyond the first neighbour of the last vertex.
private lemma surround [Fintype Z] [DecidableEq Z] (h : isTwoConnected H)
    (P : LinePath H k) {a b : Fin (k+1)} (ha : a ∈ nbr P 0)
    (hb : b ∈ nbr P (Fin.last k)) (hab : a ≤ b)
    (hmax : ∀ j ∈ nbr P 0, j ≤ a) (hmin : ∀ j ∈ nbr P (Fin.last k), b ≤ j) :
    ∃ T, loopSet H T ∧ P.f 0 ∈ T ∧ (∀ v ∈ nbr P 0, P.f v ∈ T) ∧
      ∀ v ∈ nbr P (Fin.last k), P.f v ∈ T := by
  classical
  have ha0 : 0 < a := lt_of_le_of_ne (Fin.zero_le _) (fun e =>
    (index_adj.mp ha).ne (congrArg P.f e))
  have hbl : b < Fin.last k := lt_of_le_of_ne (Fin.le_last _) (fun e =>
    (index_adj.mp hb).ne (congrArg P.f e.symm))
  let K := univ.filter (fun i : Fin (k+1) => a ≤ i ∧ i ≤ b ∧
    ∃ t, passes P i t ∧ (∀ j, passes P i j → j ≤ t) ∧ ∃ S, chainState P i t S)
  have hK : K.Nonempty := by
    obtain ⟨t,ht,hm⟩ := furthest h P a ha0 (hab.trans_lt hbl)
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,le_rfl,hab,t,ht,hm,start_chain P ha hmax ht⟩⟩
  let i := K.max' hK
  obtain ⟨hai,hib,t,ht,hm,S,hS⟩ := (mem_filter.mp (K.max'_mem hK)).2
  have hit : i < t := ht.1
  by_cases hbt : b < t
  · exact end_chain hS hb hib hmin hbt
  have htb := le_of_not_gt hbt
  obtain ⟨u,hu,hmu⟩ := furthest h P t ((ha0.trans_le hai).trans hit) (htb.trans_lt hbl)
  have hm' : t ∈ K := mem_filter.mpr ⟨mem_univ _,hai.trans hit.le,htb,u,hu,hmu,
    advance_chain hS hit hm hu⟩
  exact (hit.not_ge (K.le_max' _ hm')).elim

theorem prove_claim_10 : Audit.A3465.claim_10 := by
  intro V _ _ G _ h
  by_contra hn
  obtain ⟨x,y,p,hp,hk,hm⟩ := longest h
  obtain ⟨P⟩ := as_line hp hm
  let A := nbr P 0
  let B := nbr P (Fin.last p.length)
  have hA : G.minDegree ≤ A.card := nbr_lower P _ (.inl rfl)
  have hB : G.minDegree ≤ B.card := nbr_lower P _ (.inr rfl)
  have h2 := min_two h
  have hA' : A.Nonempty := card_pos.mp (by omega)
  have hB' : B.Nonempty := card_pos.mp (by omega)
  let a := A.max' hA'
  let b := B.min' hB'
  have ha : a ∈ A := A.max'_mem hA'
  have hb : b ∈ B := B.min'_mem hB'
  have hab := separated_order h hk hm hn P a b ha hb
  have hmax : ∀ j ∈ A, j ≤ a := fun j hj => A.le_max' j hj
  have hmin : ∀ j ∈ B, b ≤ j := fun j hj => B.min'_le j hj
  obtain ⟨T,hT,h0,hleft,hright⟩ := surround h P ha hb hab hmax hmin
  apply hn
  apply achieves h hk hm hT
  intro D hd
  have hs : (insert 0 (A ∪ B)).image P.f ⊆ D := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    apply (hd _).mpr
    rcases mem_insert.mp hj with rfl | hj
    · exact h0
    exact (mem_union.mp hj).elim (hleft _) (hright _)
  have hn0 : (0 : Fin (p.length+1)) ∉ A ∪ B := by
    intro h0'
    rcases mem_union.mp h0' with hi | hi
    · exact (index_adj.mp hi).ne rfl
    have hz := le_antisymm (hab.trans (hmin _ hi)) (Fin.zero_le a)
    exact (index_adj.mp ha).ne (congrArg P.f hz.symm)
  have hi : A ∩ B ⊆ {a} := by
    intro j hj
    obtain ⟨h1,h2'⟩ := mem_inter.mp hj
    exact mem_singleton.mpr (le_antisymm (hmax _ h1) (hab.trans (hmin _ h2')))
  have h1 := card_le_card hs
  rw [card_image_of_injective _ P.inj,card_insert_of_notMem hn0] at h1
  have h3 := card_le_card hi
  rw [card_singleton] at h3
  have h4 := card_union_add_card_inter A B
  exact .inl (by omega)

end Sub.S8237
