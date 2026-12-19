import Mathlib
import Audit.A7033

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8017

open Audit.A7033

open SimpleGraph Finset

variable {V : Type} [Fintype V] {K : Type}
  {G : SimpleGraph V} {S : Finset V} {c : Sym2 V → K}

private def onLinks (G : SimpleGraph V) (F : Set (Sym2 V)) : SimpleGraph V :=
  G ⊓ fromEdgeSet F

private lemma tree_on_links (F : Set (Sym2 V)) (h : Set.InjOn c F)
    (o : V) (hs : ∀ x ∈ S, (onLinks G F).Reachable x o) : rxSTree G c S := by
  classical
  let J := onLinks G F
  let W := (J.connectedComponentMk o).supp.toFinset
  have hw : (W : Set V) = (J.connectedComponentMk o).supp := Set.coe_toFinset _
  have hc : (J.induce (W : Set V)).Connected := by
    rw [hw]
    exact (J.connectedComponentMk o).maximal_connected_induce_supp.1
  obtain ⟨T, hT, ht⟩ := hc.exists_isTree_le
  have hsub : S ⊆ W := by
    intro x hx
    change x ∈ (W : Set V)
    rw [hw, ConnectedComponent.mem_supp_iff]
    exact ConnectedComponent.sound (hs x hx)
  have hm (e : Sym2 ↥(W : Set V)) (he : e ∈ T.edgeSet) :
      Sym2.map Subtype.val e ∈ F := by
    revert he
    refine Sym2.inductionOn e (fun i j hij => ?_)
    have had : J.Adj i.val j.val := induce_adj.mp (hT ((T.mem_edgeSet).mp hij))
    exact ((fromEdgeSet_adj _).mp had.2).1
  refine ⟨W, T, hsub, ?_, ht, ?_⟩
  · exact fun _ _ hxy => (induce_adj.mp (hT hxy)).1
  · exact fun e he f hf hef =>
      Sym2.map.injective Subtype.val_injective (h (hm e he) (hm f hf) hef)

omit [Fintype V] in
private lemma insert_link {F : Set (Sym2 V)} {a : Sym2 V}
    (hnew : ∀ b ∈ F, c a ≠ c b) (h : Set.InjOn c F) :
    Set.InjOn c (insert a F) := by
  intro x hx y hy hxy
  rcases hx with rfl|hx <;> rcases hy with rfl|hy
  · rfl
  · exact (hnew y hy hxy).elim
  · exact (hnew x hx hxy.symm).elim
  · exact h hx hy hxy

omit [Fintype V] in
private lemma use_link {F : Set (Sym2 V)} {x y : V}
    (he : s(x,y) ∈ F) (ha : G.Adj x y) : (onLinks G F).Reachable x y :=
  (show (onLinks G F).Adj x y from ⟨ha, (fromEdgeSet_adj F).mpr ⟨he, ha.ne⟩⟩).reachable

omit [Fintype V] in
private lemma recolor (hc : rxSTree G c S) {L : Type} {f : Sym2 V → L}
    (h : ∀ a b, f a = f b → c a = c b) : rxSTree G f S := by
  obtain ⟨W, T, hs, ht, htree, hi⟩ := hc
  exact ⟨W, T, hs, ht, htree, fun _ ha _ hb hab => hi ha hb (h _ _ hab)⟩

variable {n : ℕ} [NeZero n] {p : ℕ}

private def predVertex (x : Fin n) : Fin n := ⟨x.val - 1, by omega⟩

private def partner (p : ℕ) (x : Fin n) : Fin n :=
  ⟨(x.val + p) % n, Nat.mod_lt _ (NeZero.pos n)⟩

private def fanLinks (m p : ℕ) [NeZero m] : Finset (Sym2 (Fin m)) :=
  ((univ.erase 0).image (fun x => s(x, (0 : Fin m)))) ∪
    ((univ.filter (fun x : Fin m => 0 < x.val ∧ x.val ≤ p)).image (fun x => s(x, partner p x))) ∪
    ((univ.filter (fun x : Fin m => 2 * p + 1 < x.val)).image (fun x => s(x, predVertex x)))

private def fan (m p : ℕ) [NeZero m] : SimpleGraph (Fin m) :=
  fromEdgeSet (fanLinks m p : Set _)

private def spoke (p i : ℕ) : ℕ :=
  if 0 < i ∧ i ≤ p then 4 + i else if p < i ∧ i ≤ 2 * p then 5 + (i - p) else i % 5

private def fanInk (m p : ℕ) : Sym2 (Fin m) → ℕ :=
  Sym2.lift ⟨fun a b =>
    if min a.val b.val = 0 then spoke p (max a.val b.val)
    else if max a.val b.val ≤ 2 * p then p + 6 else (max a.val b.val + 2) % 5,
    by intro a b; dsimp; rw [min_comm, max_comm]⟩

omit [NeZero n] in
private lemma ink_small {l : ℕ} (hl : 5 ≤ l) (hp : p = 0 ∨ p + 7 ≤ l)
    (e : Sym2 (Fin n)) : fanInk n p e < l := by
  refine Sym2.inductionOn e fun x y => ?_
  simp only [fanInk, Sym2.lift_mk, spoke]
  split_ifs <;> omega

private lemma ink_spoke (p : ℕ) (x : Fin n) :
    fanInk n p s(x, (0 : Fin n)) = spoke p x.val := by
  simp [fanInk]

omit [NeZero n] in
private lemma ink_step (x y : Fin n) (hx : 2 * p < x.val) (hy : y.val = x.val + 1) :
    fanInk n p s(y, x) = (y.val + 2) % 5 := by
  simp only [fanInk, Sym2.lift_mk, min_eq_right (by omega : x.val ≤ y.val),
    max_eq_left (by omega : x.val ≤ y.val)]
  split_ifs <;> omega

omit [NeZero n] in
private lemma ink_pair (x y : Fin n) (hx : 0 < x.val) (hx' : x.val ≤ p)
    (hy : y.val = x.val + p) : fanInk n p s(x, y) = p + 6 := by
  simp only [fanInk, Sym2.lift_mk, min_eq_left (by omega : x.val ≤ y.val),
    max_eq_right (by omega : x.val ≤ y.val)]
  split_ifs <;> omega

private lemma fan_spoke (p : ℕ) (x : Fin n) (hx : x ≠ 0) : (fan n p).Adj x 0 := by
  apply (fromEdgeSet_adj _).mpr
  exact ⟨mem_union.mpr (.inl (mem_union.mpr (.inl
    (mem_image.mpr ⟨x, mem_erase.mpr ⟨hx, mem_univ _⟩, rfl⟩)))), hx⟩

private lemma fan_step (x y : Fin n) (hx : 2 * p < x.val) (hy : y.val = x.val + 1) :
    (fan n p).Adj y x := by
  have hpred : predVertex y = x := Fin.ext (by dsimp [predVertex]; omega)
  apply (fromEdgeSet_adj _).mpr
  exact ⟨mem_union.mpr (.inr (mem_image.mpr ⟨y, mem_filter.mpr
    ⟨mem_univ _, by omega⟩, by rw [hpred]⟩)), by omega⟩

private lemma fan_pair (x y : Fin n) (hx : 0 < x.val) (hx' : x.val ≤ p)
    (hy : y.val = x.val + p) : (fan n p).Adj x y := by
  have hpair : partner p x = y := by
    apply Fin.ext
    dsimp [partner]
    rw [← hy, Nat.mod_eq_of_lt y.isLt]
  apply (fromEdgeSet_adj _).mpr
  exact ⟨mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image.mpr ⟨x, mem_filter.mpr
    ⟨mem_univ _, hx, hx'⟩, by rw [hpair]⟩)))), by omega⟩

private lemma fan_connected (m p : ℕ) [NeZero m] : (fan m p).Connected := by
  have hr (x : Fin m) : (fan m p).Reachable x 0 := by
    rcases eq_or_ne x 0 with rfl|hx
    · exact Reachable.refl _
    exact (fan_spoke p x hx).reachable
  exact Connected.mk fun x y => (hr x).trans (hr y).symm

private lemma fan_count (hp : 2 * p + 2 ≤ n) [Fintype (fan n p).edgeSet] :
    (fan n p).edgeFinset.card ≤ 2 * n - 3 - p := by
  have hs : (univ.filter (fun x : Fin n => 0 < x.val ∧ x.val ≤ p)).card ≤ p := by
    calc
      _ ≤ (Ioc 0 p).card := card_le_card_of_injOn Fin.val
        (fun _ hx => mem_Ioc.mpr (mem_filter.mp hx).2) Fin.val_injective.injOn
      _ = p := Nat.card_Ioc _ _
  have hr : (univ.filter (fun x : Fin n => 2 * p + 1 < x.val)).card ≤ n - (2 * p + 1) - 1 := by
    calc
      _ ≤ (Ioo (2 * p + 1) n).card := card_le_card_of_injOn Fin.val
        (fun x hx => mem_Ioo.mpr ⟨(mem_filter.mp hx).2, x.isLt⟩) Fin.val_injective.injOn
      _ = _ := Nat.card_Ioo _ _
  have ht : (fan n p).edgeFinset ⊆ fanLinks n p := by
    intro e he
    rw [mem_edgeFinset, fan, edgeSet_fromEdgeSet] at he
    exact he.1
  refine le_trans (card_le_card ht) ?_
  unfold fanLinks
  refine (card_union_le _ _).trans ((Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le)) card_image_le).trans ?_)
  have h0 : (univ.erase (0 : Fin n)).card = n - 1 := by simp
  omega

private lemma go_spoke {F : Set (Sym2 (Fin n))} (x : Fin n) (hx : s(x, (0 : Fin n)) ∈ F) :
    (onLinks (fan n p) F).Reachable x 0 := by
  rcases eq_or_ne x 0 with rfl|hne
  · exact Reachable.refl _
  exact use_link hx (fan_spoke p x hne)

private lemma all_direct {T : Finset (Fin n)} (x y z : Fin n)
    (ht : ∀ t ∈ T, t = x ∨ t = y ∨ t = z)
    (hxy : spoke p x.val ≠ spoke p y.val) (hxz : spoke p x.val ≠ spoke p z.val)
    (hyz : spoke p y.val ≠ spoke p z.val) : rxSTree (fan n p) (fanInk n p) T := by
  let F : Set (Sym2 (Fin n)) := {s(x, 0), s(y, 0), s(z, 0)}
  have hi : Set.InjOn (fanInk n p) F := by
    apply insert_link
    · simp [ink_spoke, hxy, hxz]
    apply insert_link
    · simp [ink_spoke, hyz]
    exact Set.injOn_singleton _ _
  refine tree_on_links F hi 0 fun t h => ?_
  rcases ht t h with rfl|rfl|rfl <;> exact go_spoke _ (by simp [F])

private lemma one_detour {T : Finset (Fin n)} (x y z a : Fin n)
    (ht : ∀ t ∈ T, t = x ∨ t = y ∨ t = z) (ha : (fan n p).Adj x a)
    (hay : spoke p a.val ≠ spoke p y.val) (haz : spoke p a.val ≠ spoke p z.val)
    (hyz : spoke p y.val ≠ spoke p z.val)
    (hc : fanInk n p s(x,a) ≠ spoke p a.val ∧ fanInk n p s(x,a) ≠ spoke p y.val ∧
      fanInk n p s(x,a) ≠ spoke p z.val) : rxSTree (fan n p) (fanInk n p) T := by
  let F : Set (Sym2 (Fin n)) := {s(x,a), s(a, 0), s(y, 0), s(z, 0)}
  have hi : Set.InjOn (fanInk n p) F := by
    apply insert_link
    · simp [ink_spoke, hc.1, hc.2.1, hc.2.2]
    apply insert_link
    · simp [ink_spoke, hay, haz]
    apply insert_link
    · simp [ink_spoke, hyz]
    exact Set.injOn_singleton _ _
  refine tree_on_links F hi 0 fun t h => ?_
  rcases ht t h with rfl|rfl|rfl
  · exact (use_link (by simp [F]) ha).trans (go_spoke a (by simp [F]))
  · exact go_spoke _ (by simp [F])
  · exact go_spoke _ (by simp [F])

private lemma matching_pair {T : Finset (Fin n)} (x y z : Fin n)
    (ht : ∀ t ∈ T, t = x ∨ t = y ∨ t = z)
    (hx : 2 * p < x.val) (hxy : x < y) (hcol : spoke p x.val = spoke p y.val) :
    rxSTree (fan n p) (fanInk n p) T := by
  let a : Fin n := ⟨x.val + 1, by omega⟩
  let b := predVertex y
  have ha : a.val = x.val + 1 := rfl
  have hb : y.val = b.val + 1 := by dsimp [b, predVertex]; omega
  have hsx : spoke p x.val = x.val % 5 := by unfold spoke; split_ifs <;> omega
  have hsy : spoke p y.val = y.val % 5 := by unfold spoke; split_ifs <;> omega
  have hb' : 2 * p < b.val := by omega
  have hsa : spoke p a.val = a.val % 5 := by unfold spoke; split_ifs <;> omega
  have hsb : spoke p b.val = b.val % 5 := by unfold spoke; split_ifs <;> omega
  have hax := fan_step x a hx ha
  have hyb := fan_step b y hb' hb
  have hca : fanInk n p s(x,a) = (a.val + 2) % 5 := by
    rw [Sym2.eq_swap, ink_step x a hx ha]
  have hcb := ink_step b y hb' hb
  by_cases hz : spoke p y.val = spoke p z.val
  · let F : Set (Sym2 (Fin n)) := {s(x,a), s(y,b), s(a, 0), s(b, 0), s(z, 0)}
    have hi : Set.InjOn (fanInk n p) F := by
      apply insert_link
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro t (rfl|rfl|rfl|rfl) <;> simp only [hca, hcb, ink_spoke] <;> omega
      apply insert_link
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro t (rfl|rfl|rfl) <;> simp only [hcb, ink_spoke] <;> omega
      apply insert_link
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro t (rfl|rfl) <;> simp only [ink_spoke] <;> omega
      apply insert_link
      · simp only [Set.mem_singleton_iff]
        rintro t rfl
        rw [ink_spoke, ink_spoke]
        omega
      exact Set.injOn_singleton _ _
    refine tree_on_links F hi 0 fun t h => ?_
    rcases ht t h with rfl|rfl|rfl
    · exact (use_link (by simp [F]) hax.symm).trans (go_spoke a (by simp [F]))
    · exact (use_link (by simp [F]) hyb).trans (go_spoke b (by simp [F]))
    · exact go_spoke _ (by simp [F])
  by_cases hza : spoke p z.val = spoke p a.val ∨ spoke p z.val = (a.val + 2) % 5
  · have ht' : ∀ t ∈ T, t = y ∨ t = x ∨ t = z := by
      intro t h
      rcases ht t h with h|h|h <;> simp [h]
    refine one_detour y x z b ht' hyb (by omega) (by omega) (by omega) ?_
    rw [hcb]
    omega
  · refine one_detour x y z a ht hax.symm (by omega) (by omega) hz ?_
    rw [hca]
    omega

private lemma either_pair (hn : 2*p+2 ≤ n) {T : Finset (Fin n)} (x y z : Fin n)
    (ht : ∀ t ∈ T, t = x ∨ t = y ∨ t = z)
    (hx : 0 < x.val) (hxy : x < y) (hcol : spoke p x.val = spoke p y.val) :
    rxSTree (fan n p) (fanInk n p) T := by
  rcases le_or_gt x.val (2*p) with hlow|hhigh
  · have hh : 1 < x.val ∧ x.val ≤ p ∧ y.val + 1 = x.val + p := by
      unfold spoke at hcol
      split_ifs at hcol <;> omega
    let a := partner p x
    let b := predVertex x
    have ha : a.val = x.val + p := Nat.mod_eq_of_lt (by omega)
    have hb : b.val + 1 = x.val := by dsimp [b, predVertex]; omega
    have hc (i : ℕ) : spoke p i ≠ p + 6 := by unfold spoke; split_ifs <;> omega
    have hxa := fan_pair x a hx hh.2.1 ha
    have hby := fan_pair (p := p) b y (by omega) (by omega) (by omega)
    have hca := ink_pair x a hx hh.2.1 ha
    have hcb : fanInk n p s(y,b) = p + 6 := by
      rw [Sym2.eq_swap]
      exact ink_pair b y (by omega) (by omega) (by omega)
    have hsx : spoke p x.val = 4 + x.val := by unfold spoke; split_ifs <;> omega
    have hsa : spoke p a.val = 5 + x.val := by unfold spoke; split_ifs <;> omega
    have hsb : spoke p b.val = 3 + x.val := by unfold spoke; split_ifs <;> omega
    have hdz : spoke p y.val ≠ spoke p z.val ∨ z = x ∨ z = y := by
      by_cases h : spoke p y.val = spoke p z.val
      · right
        have h' : spoke p z.val = 4 + x.val := h.symm.trans (hcol.symm.trans hsx)
        unfold spoke at h'
        split_ifs at h' <;> omega
      exact .inl h
    rcases hdz with hdz | hz
    · by_cases hza : spoke p z.val = spoke p a.val
      · have ht' : ∀ t ∈ T, t = y ∨ t = x ∨ t = z := by
          intro t h
          rcases ht t h with h|h|h <;> simp [h]
        refine one_detour y x z b ht' hby.symm (by omega) (by omega) (by omega) ?_
        rw [hcb]
        exact ⟨(hc _).symm, (hc _).symm, (hc _).symm⟩
      refine one_detour x y z a ht hxa (by omega) (Ne.symm hza) hdz ?_
      rw [hca]
      exact ⟨(hc _).symm, (hc _).symm, (hc _).symm⟩
    · have ht' : ∀ t ∈ T, t = x ∨ t = y ∨ t = 0 := by
        intro t h
        rcases ht t h with h|h|h
        · exact .inl h
        · exact .inr (.inl h)
        · rw [h]
          exact hz.imp_right (fun hy => Or.inl hy)
      have h0 : spoke p 0 = 0 := by simp [spoke]
      refine one_detour x y 0 a ht' hxa (by omega) (by simp only [Fin.val_zero]; omega)
        (by simp only [Fin.val_zero]; omega) ?_
      rw [hca]
      exact ⟨(hc _).symm, (hc _).symm, (hc _).symm⟩
  exact matching_pair x y z ht hhigh hxy hcol

private lemma matching_distinct (hn : 2*p+2 ≤ n) {T : Finset (Fin n)} (x y z : Fin n)
    (ht : ∀ t ∈ T, t = x ∨ t = y ∨ t = z)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) (hcol : spoke p x.val = spoke p y.val) :
    rxSTree (fan n p) (fanInk n p) T := by
  have hx' : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx (Fin.ext h))
  have hy' : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy (Fin.ext h))
  rcases lt_or_gt_of_ne hxy with hl|hl
  · exact either_pair hn x y z ht hx' hl hcol
  apply either_pair hn y x z _ hy' hl hcol.symm
  intro t h
  rcases ht t h with h|h|h <;> simp [h]

private lemma through_center (hn : 2*p+2 ≤ n) {T : Finset (Fin n)} (x y : Fin n)
    (ht : ∀ t ∈ T, t = x ∨ t = y ∨ t = 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) : rxSTree (fan n p) (fanInk n p) T := by
  rcases eq_or_ne (spoke p x.val) (spoke p y.val) with hc|hc
  · exact matching_distinct hn x y 0 ht hx hy hxy hc
  let F : Set (Sym2 (Fin n)) := {s(x, 0), s(y, 0)}
  have hi : Set.InjOn (fanInk n p) F := by
    apply insert_link
    · simp [ink_spoke, hc]
    exact Set.injOn_singleton _ _
  refine tree_on_links F hi 0 fun t h => ?_
  rcases ht t h with rfl|rfl|rfl
  · exact go_spoke _ (by simp [F])
  · exact go_spoke _ (by simp [F])
  · exact Reachable.refl _

private lemma fan_three (hn : 2*p+2 ≤ n) (T : Finset (Fin n)) (ht : T.card = 3) :
    rxSTree (fan n p) (fanInk n p) T := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp ht
  by_cases hx : x = 0
  · subst x
    apply through_center hn y z _ hxy.symm hxz.symm hyz
    simp
  by_cases hy : y = 0
  · subst y
    apply through_center hn x z _ hx hyz.symm hxz
    simp
  by_cases hz : z = 0
  · subst z
    apply through_center hn x y _ hx hy hxy
    simp
  rcases eq_or_ne (spoke p x.val) (spoke p y.val) with h1|h1
  · exact matching_distinct hn x y z (by simp) hx hy hxy h1
  rcases eq_or_ne (spoke p x.val) (spoke p z.val) with h2|h2
  · exact matching_distinct hn x z y (by simp) hx hz hxz h2
  rcases eq_or_ne (spoke p y.val) (spoke p z.val) with h3|h3
  · exact matching_distinct hn y z x (by simp) hy hz hyz h3
  exact all_direct x y z (by simp) h1 h2 h3

private lemma hybrid_at_most (m l p : ℕ) (hm : 2*p+2 ≤ m) (hl : 5 ≤ l)
    (hp : p = 0 ∨ p + 7 ≤ l) : tMin m 3 l ≤ ((2 * m - 3 - p : ℕ) : ℕ∞) := by
  classical
  let : NeZero m := ⟨by omega⟩
  let color (e : Sym2 (Fin m)) : Fin l := ⟨fanInk m p e, ink_small hl hp e⟩
  have hcolor : rxIndexLe (fan m p) 3 l := by
    refine ⟨color, fun T ht => ?_⟩
    exact recolor (fan_three hm T ht) (fun a b h => congrArg Fin.val h)
  unfold tMin
  refine iInf_le_of_le (fan m p) (iInf_le_of_le (fan_connected m p) (iInf_le_of_le hcolor ?_))
  exact_mod_cast fan_count hm

theorem prove_claim_3 : Audit.A7033.claim_3 := by
  intro m hm
  exact (hybrid_at_most m 5 0 (by omega) le_rfl (.inl rfl)).trans
    (by exact_mod_cast (show 2*m-3-0 ≤ 2*m-2 by omega))

theorem prove_claim_4 : Audit.A7033.claim_4 := by
  intro m hm
  exact hybrid_at_most m 6 0 (by omega) (by decide) (.inl rfl)

private lemma rhs_sufficient (m l : ℕ) (hl : 7 ≤ l) (hm : 2*l ≤ m-1) :
    2*m-3-(l-7) ≤ thm211RHS m l := by
  let q := thm211Q m l
  let t := thm211T m l
  let d := l - 3
  let r := m - 2 - q * d
  have hd : 0 < d := by dsimp [d]; omega
  have hd' : d = l - 3 := rfl
  have hq : q = (m - 2) / d := rfl
  have ht : t = (m - 2 + d - 1) / d := rfl
  have hq2 : 2 ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le hd]
    dsimp [d]
    omega
  have ht3 : 3 ≤ t := by
    rw [ht, Nat.le_div_iff_mul_le hd]
    dsimp [d]
    omega
  have hle : q ≤ t := by
    rw [hq, ht]
    exact Nat.div_le_div_right (by omega)
  have hrem : q*d + r = m-2 := by
    dsimp [r]
    exact Nat.add_sub_of_le (by rw [hq]; exact Nat.div_mul_le_self _ _)
  have hr : r < d := by
    have hh := Nat.mod_add_div (m - 2) d
    rw [← hq, mul_comm d q] at hh
    have := Nat.mod_lt (m - 2) hd
    omega
  have he : m + t + t.choose 2 * r + q.choose 2 * (d-r) ≤ thm211RHS m l := by
    change _ ≤ m + t + t.choose 2 * r + (t + q - t).choose 2 * (l + 1 + q*d - m)
    rw [Nat.add_sub_cancel_left]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  refine le_trans ?_ he
  rcases eq_or_lt_of_le hq2 with h|h
  · have ht' : 3 ≤ t.choose 2 := Nat.choose_le_choose 2 ht3
    have hs := Nat.mul_le_mul_right r ht'
    rw [← h] at hrem ⊢
    norm_num [Nat.choose] at *
    omega
  have hqc : q ≤ q.choose 2 := by
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    exact Nat.mul_le_mul_left q (by omega)
  have htc := hqc.trans (Nat.choose_le_choose 2 hle)
  have hh : q*d ≤ t.choose 2 * r + q.choose 2 * (d-r) := calc
    _ = q * r + q * (d-r) := by rw [← mul_add, Nat.add_sub_of_le hr.le]
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ htc) (Nat.mul_le_mul_right _ hqc)
  omega

theorem prove_claim_5 : Audit.A7033.claim_5 := by
  intro m l hl hm
  exact (hybrid_at_most m l (l-7) (by omega) (by omega) (.inr (by omega))).trans
    (by exact_mod_cast rhs_sufficient m l hl hm)

omit [Fintype V] in
private lemma terminal_cut {W : Finset V} {T : SimpleGraph ↥(W : Set V)}
    (ht : T ≤ G.induce (W : Set V)) (hc : T.Connected)
    {u v : V} (hu : u ∈ W) (hv : v ∈ W) {e : Sym2 V}
    (hsep : ¬ (G.deleteEdges {e}).Reachable u v) :
    ∃ a ∈ T.edgeSet, Sym2.map Subtype.val a = e := by
  by_contra! hmiss
  let φ : T →g G.deleteEdges {e} := {
    toFun := Subtype.val
    map_rel' := by
      intro x y hxy
      refine deleteEdges_adj.mpr ⟨induce_adj.mp (ht hxy), ?_⟩
      exact hmiss s(x,y) ((T.mem_edgeSet).mpr hxy)
  }
  exact hsep ((hc ⟨u, hu⟩ ⟨v, hv⟩).map φ)

private lemma bridge_coloring (hn : 3 ≤ Fintype.card V) (ha : G.IsAcyclic)
    (h : ∀ T : Finset V, T.card = 3 → rxSTree G c T) : Set.InjOn c G.edgeSet := by
  classical
  intro e he f hf
  revert he hf
  refine Sym2.inductionOn₂ e f (fun u v x y he hf hcol => ?_)
  have hb := isAcyclic_iff_forall_isBridge.mp ha
  have h1 := isBridge_iff.mp (hb he)
  have h2 := isBridge_iff.mp (hb hf)
  obtain ⟨w, hw⟩ : ∃ w, ¬(G.deleteEdges {s(x,y)}).Reachable u w := by
    by_contra! hall
    exact h2 ((hall x).symm.trans (hall y))
  have hsmall : ({u, v, w} : Finset V).card ≤ 3 := by
    have h12 := card_insert_le v ({w} : Finset V)
    have h123 := card_insert_le u ({v,w} : Finset V)
    rw [card_singleton] at h12
    omega
  obtain ⟨S', hsub, _, hs⟩ := exists_subsuperset_card_eq (subset_univ _) hsmall
    (by rw [card_univ]; exact hn)
  obtain ⟨W, T, ht, htG, htree, hi⟩ := h S' hs
  have hu : u ∈ W := ht (hsub (by simp))
  have hv : v ∈ W := ht (hsub (by simp))
  have hw' : w ∈ W := ht (hsub (by simp))
  obtain ⟨a, ha', he'⟩ := terminal_cut htG htree.connected hu hv h1
  obtain ⟨b, hb', hf'⟩ := terminal_cut htG htree.connected hu hw' hw
  have hab : a = b := hi ha' hb' (by dsimp; rw [he', hf']; exact hcol)
  exact he'.symm.trans (hab ▸ hf')

private lemma min_edges (m l : ℕ) : ((m - 1 : ℕ) : ℕ∞) ≤ tMin m 3 l := by
  classical
  unfold tMin
  refine le_iInf fun H => le_iInf fun hc => le_iInf fun _ => ?_
  have h := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, Fintype.card_fin] at h
  exact_mod_cast (show m - 1 ≤ H.edgeFinset.card by omega)

private lemma min_edges_strict (m : ℕ) (hm : 4 ≤ m) :
    (m : ℕ∞) ≤ tMin m 3 (m - 2) := by
  classical
  unfold tMin
  refine le_iInf fun H => le_iInf fun hc => le_iInf fun hcol => ?_
  have h := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, Fintype.card_fin] at h
  suffices hh : m ≤ H.edgeFinset.card by exact_mod_cast hh
  by_contra! hlt
  have ht : H.IsTree := by
    apply isTree_iff_connected_and_card.mpr
    refine ⟨hc, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, Fintype.card_fin]
    omega
  obtain ⟨C, hC⟩ := hcol
  have hh := bridge_coloring (by simp; omega) ht.isAcyclic hC
  have hi := Fintype.card_le_of_injective (fun e : H.edgeSet => C e.val)
    (fun a b hab => Subtype.ext (hh a.property b.property hab))
  rw [Fintype.card_fin, ← edgeFinset_card] at hi
  omega

private lemma spanning_value (m : ℕ) (hm : 3 ≤ m) :
    tMin m 3 (m - 1) = ((m - 1 : ℕ) : ℕ∞) := by
  classical
  refine le_antisymm ?_ (min_edges _ _)
  let : NeZero m := ⟨by omega⟩
  let : NeZero (m - 1) := ⟨by omega⟩
  obtain ⟨T, _, ht⟩ := (fan_connected m 0).exists_isTree_le
  have hs := ht.card_edgeFinset
  rw [Fintype.card_fin] at hs
  have hc : Fintype.card T.edgeSet = m - 1 := by rw [← edgeFinset_card]; omega
  let φ := Fintype.equivFinOfCardEq hc
  let C (e : Sym2 (Fin m)) : Fin (m - 1) := if h : e ∈ T.edgeSet then φ ⟨e, h⟩ else 0
  have hi : Set.InjOn C T.edgeSet := by
    intro e he f hf h
    have h' : φ ⟨e, he⟩ = φ ⟨f, hf⟩ := by simpa [C, he, hf] using h
    exact congrArg Subtype.val (φ.injective h')
  have hx : rxIndexLe T 3 (m-1) := by
    refine ⟨C, fun S' _ => tree_on_links T.edgeSet hi 0 ?_⟩
    intro x _
    simpa only [onLinks, fromEdgeSet_edgeSet, inf_idem] using ht.connected x 0
  unfold tMin
  refine iInf_le_of_le T (iInf_le_of_le ht.connected (iInf_le_of_le hx ?_))
  exact_mod_cast (show T.edgeFinset.card ≤ m - 1 by omega)

private def spokesExcept (w : Fin n) :=
  (((univ.erase 0).erase w).image (fun x => s(x,(0 : Fin n))))

private def squareLinks (u v w : Fin n) := insert s(w,u) (insert s(w,v) (spokesExcept w))

private def squareGraph (u v w : Fin n) : SimpleGraph (Fin n) := fromEdgeSet (squareLinks u v w : Set _)

private def squareInk (m : ℕ) : Sym2 (Fin m) → ℕ :=
  Sym2.lift ⟨fun a b =>
    if max a.val b.val = m - 1 then
      (if min a.val b.val = 1 then 1 else 0)
    else max a.val b.val - 1, by intro a b; dsimp; rw [min_comm, max_comm]⟩

omit [NeZero n] in
private lemma square_range (hn : 4 ≤ n) (e : Sym2 (Fin n)) : squareInk n e < n - 2 := by
  refine Sym2.inductionOn e fun x y => ?_
  simp only [squareInk, Sym2.lift_mk]
  split_ifs <;> omega

private lemma square_color_spoke {x w : Fin n} (hw : w.val = n - 1) (hx : x ≠ w) :
    squareInk n s(x, (0 : Fin n)) = x.val - 1 := by
  simp [squareInk, show x.val ≠ n - 1 by omega]

private lemma square_injective {w : Fin n} (hw : w.val = n - 1) :
    Set.InjOn (squareInk n) (spokesExcept w : Set _) := by
  intro e he f hf h
  obtain ⟨x, hx, rfl⟩ := mem_image.mp he
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hf
  obtain ⟨hxw, hx0, _⟩ := show x ≠ w ∧ x ≠ 0 ∧ x ∈ univ by simpa only [mem_erase] using hx
  obtain ⟨hyw, hy0, _⟩ := show y ≠ w ∧ y ≠ 0 ∧ y ∈ univ by simpa only [mem_erase] using hy
  rw [square_color_spoke hw hxw, square_color_spoke hw hyw] at h
  have hx' : x.val ≠ 0 := fun he => hx0 (Fin.ext he)
  have hy' : y.val ≠ 0 := fun he => hy0 (Fin.ext he)
  rw [show x = y by omega]

private lemma spoke_member {x w : Fin n} (hx : x ≠ 0) (hy : x ≠ w) :
    s(x, (0 : Fin n)) ∈ spokesExcept w :=
  mem_image.mpr ⟨x, mem_erase.mpr ⟨hy, mem_erase.mpr ⟨hx, mem_univ _⟩⟩, rfl⟩

private lemma square_spoke {u v w x : Fin n} (hx : x ≠ 0) (hy : x ≠ w) :
    (squareGraph u v w).Adj x 0 :=
  (fromEdgeSet_adj _).mpr ⟨mem_insert_of_mem (mem_insert_of_mem (spoke_member hx hy)), hx⟩

private lemma square_leaf {u v w x : Fin n} (hy : x ≠ w) :
    (onLinks (squareGraph u v w) (spokesExcept w : Set _)).Reachable x 0 := by
  rcases eq_or_ne x 0 with rfl|hx
  · exact Reachable.refl _
  exact use_link (spoke_member hx hy) (square_spoke hx hy)

private lemma square_branch {u v w a b : Fin n} (hw : w.val = n - 1)
    (haw : a ≠ w) (hab : a ≠ b) (hb0 : b ≠ 0) (hbw : b ≠ w)
    (hstep : (squareGraph u v w).Adj w a) (hc : squareInk n s(w,a) = b.val - 1)
    {T : Finset (Fin n)} (hT : b ∉ T) : rxSTree (squareGraph u v w) (squareInk n) T := by
  let H : Set (Sym2 (Fin n)) := (spokesExcept w : Set _) \ {s(b,0)}
  let F := insert s(w,a) H
  have hi : Set.InjOn (squareInk n) F := by
    apply insert_link
    · intro e he heq
      have hh : squareInk n e = squareInk n s(b,0) :=
        heq.symm.trans (hc.trans (square_color_spoke hw hbw).symm)
      exact he.2 (square_injective hw he.1 (spoke_member hb0 hbw) hh)
    exact (square_injective hw).mono Set.sdiff_subset
  have hsp (x : Fin n) (hx : x ≠ w) (hxb : x ≠ b) :
      (onLinks (squareGraph u v w) F).Reachable x 0 := by
    rcases eq_or_ne x 0 with rfl|hx0
    · exact Reachable.refl _
    have hm : s(x,0) ∈ H := by
      refine ⟨spoke_member hx0 hx, ?_⟩
      simp [hxb, hx0]
    exact use_link (Set.mem_insert_of_mem _ hm) (square_spoke hx0 hx)
  refine tree_on_links F hi 0 fun x hx => ?_
  rcases eq_or_ne x w with rfl|h
  · exact (use_link (F := F) (by simp [F]) hstep).trans (hsp _ haw hab)
  exact hsp _ h (by rintro rfl; contradiction)

private lemma square_value (m : ℕ) (hm : 4 ≤ m) : tMin m 3 (m-2) ≤ (m : ℕ∞) := by
  classical
  let : NeZero m := ⟨by omega⟩
  let u : Fin m := ⟨1, by omega⟩
  let v : Fin m := ⟨2, by omega⟩
  let w : Fin m := ⟨m-1, by omega⟩
  have hu : u.val = 1 := rfl
  have hv : v.val = 2 := rfl
  have hw : w.val = m-1 := rfl
  have h0 : (0 : Fin m).val = 0 := rfl
  have hwu : (squareGraph u v w).Adj w u :=
    (fromEdgeSet_adj _).mpr ⟨mem_insert_self _ _, by omega⟩
  have hwv : (squareGraph u v w).Adj w v :=
    (fromEdgeSet_adj _).mpr ⟨mem_insert_of_mem (mem_insert_self _ _), by omega⟩
  have hcu : squareInk m s(w,u) = v.val - 1 := by
    simp only [squareInk, Sym2.lift_mk, hw, hu, hv]
    split_ifs <;> omega
  have hcv : squareInk m s(w,v) = u.val - 1 := by
    simp only [squareInk, Sym2.lift_mk, hw, hu, hv]
    split_ifs <;> omega
  have hconn : (squareGraph u v w).Connected := by
    have hreach (x : Fin m) : (squareGraph u v w).Reachable x 0 := by
      rcases eq_or_ne x 0 with rfl|hx
      · exact Reachable.refl _
      rcases eq_or_ne x w with rfl|hy
      · exact hwu.reachable.trans (square_spoke (by omega) (by omega)).reachable
      exact (square_spoke hx hy).reachable
    exact Connected.mk fun x y => (hreach x).trans (hreach y).symm
  have hr (T : Finset (Fin m)) (ht : T.card = 3) :
      rxSTree (squareGraph u v w) (squareInk m) T := by
    by_cases hw' : w ∈ T
    · by_cases hu' : u ∈ T
      · by_cases hv' : v ∈ T
        · have hsmall : ({u,v,w} : Finset (Fin m)).card = 3 :=
            card_eq_three.mpr ⟨u, v, w, by omega, by omega, by omega, rfl⟩
          have hsub : ({u,v,w} : Finset (Fin m)) ⊆ T := by
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl|rfl|rfl <;> assumption
          have he : ({u,v,w} : Finset (Fin m)) = T :=
            eq_of_subset_of_card_le hsub (by omega)
          let F : Set (Sym2 (Fin m)) := {s(w,u), s(w,v)}
          have hi : Set.InjOn (squareInk m) F :=
            Set.injOn_pair.mpr fun h => False.elim (by omega)
          refine tree_on_links F hi w fun x hx => ?_
          rw [← he] at hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl|rfl|rfl
          · exact (use_link (F := F) (by simp [F]) hwu).symm
          · exact (use_link (F := F) (by simp [F]) hwv).symm
          · exact Reachable.refl _
        exact square_branch hw (by omega) (by omega) (by omega) (by omega) hwu hcu hv'
      exact square_branch hw (by omega) (by omega) (by omega) (by omega) hwv hcv hu'
    exact tree_on_links _ (square_injective hw) 0 fun x hx =>
      square_leaf (by rintro rfl; contradiction)
  have hx : rxIndexLe (squareGraph u v w) 3 (m - 2) := by
    let C (e : Sym2 (Fin m)) : Fin (m - 2) := ⟨squareInk m e, square_range hm e⟩
    exact ⟨C, fun T ht => recolor (hr T ht) (fun _ _ h => congrArg Fin.val h)⟩
  have hsize : (squareGraph u v w).edgeFinset.card ≤ m := by
    have hsub : (squareGraph u v w).edgeFinset ⊆ squareLinks u v w := by
      intro e he
      rw [mem_edgeFinset, squareGraph, edgeSet_fromEdgeSet] at he
      exact he.1
    have hw' : w ∈ univ.erase (0 : Fin m) := by simp; omega
    have hb : (spokesExcept w).card ≤ m - 2 := by
      refine card_image_le.trans ?_
      rw [card_erase_of_mem hw', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
    refine (card_le_card hsub).trans ?_
    unfold squareLinks
    have ha := card_insert_le s(w,v) (spokesExcept w)
    have hc := card_insert_le s(w,u) (insert s(w,v) (spokesExcept w))
    omega
  unfold tMin
  refine iInf_le_of_le (squareGraph u v w) (iInf_le_of_le hconn (iInf_le_of_le hx ?_))
  exact_mod_cast hsize

theorem prove_claim_7 : Audit.A7033.claim_7 := by
  intro m hm
  exact ⟨le_antisymm (square_value m hm) (min_edges_strict m hm), spanning_value m (by omega)⟩

private def coloredEdge (H : SimpleGraph V) (C : Sym2 V → Fin 2) (i : Fin 2)
    (x y : V) : Prop := H.Adj x y ∧ C s(x,y) = i

omit [Fintype V] in
private lemma flip_colored {C : Sym2 V → Fin 2} {i : Fin 2} {x y : V}
    (h : coloredEdge G C i x y) : coloredEdge G C i y x :=
  ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩

omit [Fintype V] in
private lemma both_colors {C : Sym2 V → Fin 2}
    (hr : ∀ S : Finset V, S.card = 3 → rxSTree G C S)
    (x y z : V) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (i : Fin 2) :
    coloredEdge G C i x y ∨ coloredEdge G C i x z ∨ coloredEdge G C i y z := by
  classical
  let D : Finset V := {x, y, z}
  have hd : D.card = 3 := card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  obtain ⟨W, T, hsub, ht, htree, hi⟩ := hr D hd
  let f : T.edgeSet → Fin 2 := fun b => C (Sym2.map Subtype.val b.val)
  have hin : Function.Injective f := fun a b h => Subtype.ext (hi a.property b.property h)
  have hsize := htree.card_edgeFinset
  have hCW : Fintype.card ↥(W : Set V) = W.card := by simp
  rw [edgeFinset_card, hCW] at hsize
  have hle := Fintype.card_le_of_injective _ hin
  rw [Fintype.card_fin] at hle
  have hs := card_le_card hsub
  have he : W = D := (eq_of_subset_of_card_le hsub (by omega)).symm
  have hbij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hin, by rw [Fintype.card_fin]; omega⟩
  obtain ⟨⟨a, ha⟩, hac⟩ := hbij.2 i
  change C (Sym2.map Subtype.val a) = i at hac
  revert ha hac
  refine Sym2.inductionOn a fun b d hb hbd => ?_
  have he' : coloredEdge G C i b.val d.val := ⟨induce_adj.mp (ht ((T.mem_edgeSet).mp hb)), hbd⟩
  have hmem (v : ↥(W : Set V)) : v.val = x ∨ v.val = y ∨ v.val = z := by
    have h : v.val ∈ W := v.property
    have h' : v.val ∈ D := (show W ⊆ D by rw [he]) h
    simpa [D] using h'
  have hne := he'.1.ne
  rcases hmem b with h|h|h <;> rcases hmem d with h'|h'|h' <;>
    rw [h, h'] at he' hne <;> first
    | exact (hne rfl).elim
    | exact .inl he'
    | exact .inr (.inl he')
    | exact .inr (.inr he')
    | exact .inl (flip_colored he')
    | exact .inr (.inl (flip_colored he'))
    | exact .inr (.inr (flip_colored he'))

omit [Fintype V] in
private lemma missing_bound {C : Sym2 V → Fin 2}
    (hr : ∀ S : Finset V, S.card = 3 → rxSTree G C S)
    (x : V) (i : Fin 2) (B : Finset V) (hB : ∀ y ∈ B, x ≠ y ∧ ¬coloredEdge G C i x y) :
    B.card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨T, _, hT, hc⟩ := exists_subsuperset_card_eq (empty_subset B) (n := 3)
    (by simp) (by omega)
  obtain ⟨u,v,w,huv,huw,hvw,rfl⟩ := card_eq_three.mp hc
  have hh {a b : V} (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b) : C s(a,b) = i :=
    (((both_colors hr x a b (hB a ha).1 (hB b hb).1 hab i).resolve_left
      (hB a ha).2).resolve_left (hB b hb).2).2
  have hu : u ∈ B := hT (by simp)
  have hv : v ∈ B := hT (by simp)
  have hw : w ∈ B := hT (by simp)
  let j : Fin 2 := if i = 0 then 1 else 0
  have hj : i ≠ j := by dsimp [j]; split <;> omega
  rcases both_colors hr u v w huv huw hvw j with h'|h'|h'
  · exact hj ((hh hu hv huv).symm.trans h'.2)
  · exact hj ((hh hu hw huw).symm.trans h'.2)
  · exact hj ((hh hv hw hvw).symm.trans h'.2)

private lemma two_color_limit (h : rxIndexLe G 3 2) (x : V) :
    Fintype.card V ≤ 5 ∧ (Fintype.card V = 5 → ∀ y, x ≠ y → G.Adj x y) := by
  classical
  obtain ⟨C, hr⟩ := h
  let B (i : Fin 2) := univ.filter (fun y => x ≠ y ∧ ¬coloredEdge G C i x y)
  have hb (i : Fin 2) : (B i).card ≤ 2 := missing_bound hr x i _ (fun y hy => (mem_filter.mp hy).2)
  have hs : univ.erase x ⊆ B 0 ∪ B 1 := by
    intro y hy
    have hxy := (mem_erase.mp hy).1.symm
    by_cases h0 : coloredEdge G C 0 x y
    · refine mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _, hxy, ?_⟩))
      intro h1
      exact zero_ne_one (h0.2.symm.trans h1.2)
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _, hxy, h0⟩))
  have hsize := card_le_card hs
  rw [card_erase_of_mem (mem_univ _), card_univ] at hsize
  have hd := card_union_add_card_inter (B 0) (B 1)
  have h0 := hb 0
  have h1 := hb 1
  refine ⟨by omega, fun hn y hy => ?_⟩
  by_contra hne
  have hm (i : Fin 2) : y ∈ B i :=
    mem_filter.mpr ⟨mem_univ _, hy, fun h => hne h.1⟩
  have hp := card_pos.mpr (show (B 0 ∩ B 1).Nonempty from ⟨y, mem_inter.mpr ⟨hm 0, hm 1⟩⟩)
  omega

private lemma hub_two {x y r : V} (ht : ∀ t ∈ S, t = x ∨ t = y ∨ t = r)
    (hx : G.Adj x r) (hy : G.Adj y r) (hcol : c s(x,r) ≠ c s(y,r)) :
    rxSTree G c S := by
  let F : Set (Sym2 V) := {s(x,r), s(y,r)}
  have hi : Set.InjOn c F := Set.injOn_pair.mpr fun h => (hcol h).elim
  refine tree_on_links F hi r fun t h => ?_
  rcases ht t h with rfl|rfl|rfl
  · exact use_link (by simp [F]) hx
  · exact use_link (by simp [F]) hy
  · exact Reachable.refl _

private lemma hub_three {x y z r : V} (ht : ∀ t ∈ S, t = x ∨ t = y ∨ t = z)
    (hx : G.Adj x r) (hy : G.Adj y r) (hz : G.Adj z r)
    (hcol : c s(x,r) ≠ c s(y,r) ∧ c s(x,r) ≠ c s(z,r) ∧ c s(y,r) ≠ c s(z,r)) :
    rxSTree G c S := by
  let F : Set (Sym2 V) := {s(x,r), s(y,r), s(z,r)}
  have hi : Set.InjOn c F := by
    apply insert_link
    · simp [hcol.1, hcol.2.1]
    exact Set.injOn_pair.mpr fun h => (hcol.2.2 h).elim
  refine tree_on_links F hi r fun t h => ?_
  rcases ht t h with rfl|rfl|rfl
  · exact use_link (by simp [F]) hx
  · exact use_link (by simp [F]) hy
  · exact use_link (by simp [F]) hz

private lemma path_three {x y z a : V} (ht : ∀ t ∈ S, t = x ∨ t = y ∨ t = z)
    (hx : G.Adj x a) (hy : G.Adj y a) (hz : G.Adj y z)
    (hcol : c s(x,a) ≠ c s(y,a) ∧ c s(x,a) ≠ c s(y,z) ∧ c s(y,a) ≠ c s(y,z)) :
    rxSTree G c S := by
  let F : Set (Sym2 V) := {s(x,a), s(y,a), s(y,z)}
  have hi : Set.InjOn c F := by
    apply insert_link
    · simp [hcol.1, hcol.2.1]
    exact Set.injOn_pair.mpr fun h => (hcol.2.2 h).elim
  refine tree_on_links F hi a fun t h => ?_
  rcases ht t h with rfl|rfl|rfl
  · exact use_link (by simp [F]) hx
  · exact use_link (by simp [F]) hy
  · exact (use_link (F := F) (by simp [F]) hz).symm.trans (use_link (by simp [F]) hy)

private def pentagon : Sym2 (Fin 5) → Fin 2 :=
  Sym2.lift ⟨fun x y => if Nat.dist x.val y.val = 1 ∨ Nat.dist x.val y.val = 4 then 0 else 1,
    by intro a b; dsimp; rw [Nat.dist_comm]⟩

private lemma five_rainbow : rxIndexLe (⊤ : SimpleGraph (Fin 5)) 3 2 := by
  have hp : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z →
      pentagon s(x,z) ≠ pentagon s(y,z) ∨ pentagon s(x,y) ≠ pentagon s(z,y) := by decide
  refine ⟨pentagon, fun T hT => ?_⟩
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hT
  rcases hp x y z hxy hxz hyz with h|h
  · exact hub_two (by simp) ((top_adj _ _).mpr hxz) ((top_adj _ _).mpr hyz) h
  exact hub_two (by simp) ((top_adj _ _).mpr hxy) ((top_adj _ _).mpr hyz.symm) h

private lemma min_upper {m l : ℕ} (H : SimpleGraph (Fin m)) (hc : H.Connected)
    (hr : rxIndexLe H 3 l) : tMin m 3 l ≤ (Nat.card H.edgeSet : ℕ∞) := by
  classical
  unfold tMin
  refine iInf_le_of_le H (iInf_le_of_le hc (iInf_le_of_le hr ?_))
  rw [edgeFinset_card, Nat.card_eq_fintype_card]

private lemma five_value : tMin 5 3 2 = (Nat.choose 5 2 : ℕ∞) := by
  classical
  have hconn : (⊤ : SimpleGraph (Fin 5)).Connected := by
    apply Connected.mk
    intro x y
    rcases eq_or_ne x y with rfl|h
    · exact Reachable.refl _
    exact ((top_adj _ _).mpr h).reachable
  have he : (⊤ : SimpleGraph (Fin 5)).edgeFinset.card = Nat.choose 5 2 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  rw [edgeFinset_card, ← Nat.card_eq_fintype_card] at he
  apply le_antisymm
  · exact (min_upper ⊤ hconn five_rainbow).trans (by exact_mod_cast he.le)
  · unfold tMin
    refine le_iInf fun H => le_iInf fun _ => le_iInf fun hr => ?_
    have hh : H = ⊤ := eq_top_iff.mpr fun x y hxy =>
      (two_color_limit hr x).2 (by simp) y ((top_adj _ _).mp hxy)
    rw [edgeFinset_card, ← Nat.card_eq_fintype_card, hh]
    exact_mod_cast he.ge

private def pairInk (flip : Bool) (i j : ℕ) : Fin 3 :=
  if i = j then 0 else if i < j then (if flip then 1 else 2) else (if flip then 2 else 1)

variable {m : ℕ} {C : Sym2 V → Fin 3}
  {a b : Fin m → V} {f : Bool}

private lemma on_one_side
    (h : ∀ i j, G.Adj (a i) (b j))
    (hc : ∀ i j, C s(a i, b j) = pairInk f i.val j.val)
    (i j k : Fin m) (hij : a i ≠ a j) (hik : a i ≠ a k) (hjk : a j ≠ a k)
    (ht : ∀ t ∈ S, t = a i ∨ t = a j ∨ t = a k) : rxSTree G C S := by
  have h1 : i ≠ j := fun h => hij (congrArg a h)
  have h2 : i ≠ k := fun h => hik (congrArg a h)
  have h3 : j ≠ k := fun h => hjk (congrArg a h)
  have step (x y z : Fin m) (hx : x < y) (hy : y < z)
      (hh : ∀ t ∈ S, t = a x ∨ t = a y ∨ t = a z) : rxSTree G C S := by
    refine hub_three hh (h x y) (h y y) (h z y) ?_
    have hxy : x.val < y.val := hx
    have hyz : y.val < z.val := hy
    cases f <;> simp [hc, pairInk, hxy.ne, hxy, hyz.ne', not_lt.mpr hyz.le]
  rcases lt_or_gt_of_ne h1 with h1|h1
  · rcases lt_or_gt_of_ne h3 with h3|h3
    · exact step i j k h1 h3 ht
    rcases lt_or_gt_of_ne h2 with h2|h2
    · exact step i k j h2 h3 (by grind)
    exact step k i j h2 h1 (by grind)
  rcases lt_or_gt_of_ne h2 with h2|h2
  · exact step j i k h1 h2 (by grind)
  rcases lt_or_gt_of_ne h3 with h3|h3
  · exact step j k i h3 h2 (by grind)
  exact step k j i h3 h1 (by grind)

private lemma on_both_sides
    (h : ∀ i j, G.Adj (a i) (b j))
    (hc : ∀ i j, C s(a i, b j) = pairInk f i.val j.val)
    (i j k : Fin m) (hij : a i ≠ a j)
    (ht : ∀ t ∈ S, t = a i ∨ t = a j ∨ t = b k) : rxSTree G C S := by
  have h1 : i ≠ j := fun h => hij (congrArg a h)
  by_cases hd : C s(a i,b k) ≠ C s(a j,b k)
  · exact hub_two ht (h i k) (h j k) hd
  have he := not_not.mp hd
  rw [hc, hc] at he
  have hor : (i.val < k.val ∧ j.val < k.val) ∨ (k.val < i.val ∧ k.val < j.val) := by
    cases f <;> simp only [pairInk] at he <;> split_ifs at he <;> omega
  rcases hor with hor|hor
  · rcases lt_or_gt_of_ne h1 with hlt|hlt
    · refine path_three ht (h i i) (h j i) (h j k) ?_
      have hlt' : i.val < j.val := hlt
      cases f <;> simp [hc, pairInk, hor.2, hor.2.ne, hlt'.ne', not_lt.mpr hlt'.le]
    refine path_three (x := a j) (y := a i) (z := b k) (by grind) (h j j) (h i j) (h i k) ?_
    have hlt' : j.val < i.val := hlt
    cases f <;> simp [hc, pairInk, hor.1, hor.1.ne, hlt'.ne', not_lt.mpr hlt'.le]
  rcases lt_or_gt_of_ne h1 with hlt|hlt
  · refine path_three (x := a j) (y := a i) (z := b k) (by grind) (h j j) (h i j) (h i k) ?_
    have hlt' : i.val < j.val := hlt
    cases f <;> simp [hc, pairInk, hlt', hlt'.ne, hor.1.ne', not_lt.mpr hor.1.le]
  refine path_three ht (h i i) (h j i) (h j k) ?_
  have hlt' : j.val < i.val := hlt
  cases f <;> simp [hc, pairInk, hlt', hlt'.ne, hor.2.ne', not_lt.mpr hor.2.le]

private def inPair (a b : Fin m → V) (x : V) :=
  (∃ i, x = a i) ∨ (∃ i, x = b i)

private lemma cover_pair
    (h : ∀ i j, G.Adj (a i) (b j))
    (hc : ∀ i j, C s(a i, b j) = pairInk true i.val j.val)
    (he : ∀ x, ¬ inPair a b x →
      (∀ i, G.Adj x (a i) ∧ C s(x,a i) = 1) ∧
      (∀ i, G.Adj x (b i) ∧ C s(x,b i) = 2) ∧ ∀ y, y ≠ x → inPair a b y)
    (ht : S.card = 3) : rxSTree G C S := by
  classical
  by_cases hall : ∀ x ∈ S, inPair a b x
  · have h' (i j : Fin m) : G.Adj (b i) (a j) := (h j i).symm
    have hc' (i j : Fin m) : C s(b i,a j) = pairInk false i.val j.val := by
      rw [Sym2.eq_swap, hc]
      rcases lt_trichotomy i.val j.val with hlt|heq|hgt
      · simp [pairInk, hlt, hlt.ne, hlt.ne', not_lt.mpr hlt.le]
      · simp [pairInk, heq]
      · simp [pairInk, hgt, hgt.ne, hgt.ne', not_lt.mpr hgt.le]
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp ht
    have hx := hall x (by simp)
    have hy := hall y (by simp)
    have hz := hall z (by simp)
    rcases hx with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases hy with ⟨j,rfl⟩|⟨j,rfl⟩ <;>
      rcases hz with ⟨k,rfl⟩|⟨k,rfl⟩
    · exact on_one_side h hc i j k hxy hxz hyz (by simp)
    · exact on_both_sides h hc i j k hxy (by simp)
    · exact on_both_sides h hc i k j hxz (by simp)
    · exact on_both_sides h' hc' j k i hyz (by simp)
    · exact on_both_sides h hc j k i hyz (by simp)
    · exact on_both_sides h' hc' i k j hxz (by simp)
    · exact on_both_sides h' hc' i j k hxy (by simp)
    exact on_one_side h' hc' i j k hxy hxz hyz (by simp)
  push Not at hall
  obtain ⟨x, hx, hx'⟩ := hall
  obtain ⟨ha, hb, hrest⟩ := he x hx'
  have hsize : (S.erase x).card = 2 := by rw [card_erase_of_mem hx, ht]
  obtain ⟨y,z,_,he'⟩ := card_eq_two.mp hsize
  have hy := hrest y (mem_erase.mp (show y ∈ S.erase x by rw [he']; simp)).1
  have hz := hrest z (mem_erase.mp (show z ∈ S.erase x by rw [he']; simp)).1
  have ht' (t : V) (hts : t ∈ S) : t = x ∨ t = y ∨ t = z := by
    rcases eq_or_ne t x with h|h
    · exact .inl h
    have := mem_erase.mpr ⟨h, hts⟩
    rw [he'] at this
    exact .inr (by simpa using this)
  rcases hy with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases hz with ⟨j,rfl⟩|⟨j,rfl⟩
  · refine path_three (by grind) (h i i) (hb i).1 (ha j).1 ?_
    simp [hc, pairInk, (hb i).2, (ha j).2]
  · refine hub_two (by grind) (ha i).1.symm (hb j).1.symm ?_
    rw [show s(a i,x) = s(x,a i) from Sym2.eq_swap, show s(b j,x) = s(x,b j) from Sym2.eq_swap, (ha i).2, (hb j).2]
    decide
  · refine hub_two (by grind) (hb i).1.symm (ha j).1.symm ?_
    rw [show s(b i,x) = s(x,b i) from Sym2.eq_swap, show s(a j,x) = s(x,a j) from Sym2.eq_swap, (hb i).2, (ha j).2]
    decide
  refine path_three (by grind) (h i i).symm (ha i).1 (hb j).1 ?_
  rw [show s(b i,a i) = s(a i,b i) from Sym2.eq_swap]
  simp [hc, pairInk, (ha i).2, (hb j).2]

private def orderedInk (n m : ℕ) : Sym2 (Fin n) → Fin 3 :=
  Sym2.lift ⟨fun x y =>
    if 2 * m ≤ max x.val y.val then
      (if min x.val y.val < m then 1 else 2)
    else pairInk true (min x.val y.val) (max x.val y.val - m),
    by intro x y; dsimp; rw [min_comm, max_comm]⟩

private lemma pair_graph_bound (n m : ℕ) (hm : 3 ≤ m) (hn : 2*m ≤ n) (hn' : n ≤ 2*m+1) :
    tMin n 3 3 ≤ ((m*m + (if n = 2*m then 0 else n-1) : ℕ) : ℕ∞) := by
  classical
  let a (i : Fin m) : Fin n := ⟨i.val, by omega⟩
  let b (i : Fin m) : Fin n := ⟨m + i.val, by omega⟩
  let o : Fin n := ⟨n-1, by omega⟩
  let Q : Finset (Fin n) := if n = 2*m then ∅ else univ.erase o
  let F := (univ.image (fun ij : Fin m × Fin m => s(a ij.1,b ij.2))) ∪
    Q.image (fun x => s(o,x))
  let H : SimpleGraph (Fin n) := fromEdgeSet (F : Set _)
  have ha (i : Fin m) : (a i).val = i.val := rfl
  have hb (i : Fin m) : (b i).val = m + i.val := rfl
  have h (i j : Fin m) : H.Adj (a i) (b j) := by
    refine (fromEdgeSet_adj _).mpr ⟨mem_union.mpr (.inl ?_), ?_⟩
    · exact mem_image.mpr ⟨(i,j), mem_univ _, rfl⟩
    · have := ha i
      have := hb j
      omega
  have hc (i j : Fin m) : orderedInk n m s(a i,b j) = pairInk true i.val j.val := by
    simp only [orderedInk, Sym2.lift_mk, ha, hb, min_eq_left (by omega : i.val ≤ m + j.val),
      max_eq_right (by omega : i.val ≤ m + j.val), ite_eq_right (by omega : ¬2*m ≤ m + j.val),
      Nat.add_sub_cancel_left]
  have hmem (x : Fin n) (hx : x.val < 2*m) : inPair a b x := by
    by_cases hl : x.val < m
    · exact .inl ⟨⟨x.val, hl⟩, rfl⟩
    exact .inr ⟨⟨x.val-m, by omega⟩, Fin.ext (Nat.add_sub_of_le (le_of_not_gt hl)).symm⟩
  have he (x : Fin n) (hx : ¬inPair a b x) :
      (∀ i, H.Adj x (a i) ∧ orderedInk n m s(x,a i) = 1) ∧
      (∀ i, H.Adj x (b i) ∧ orderedInk n m s(x,b i) = 2) ∧
      ∀ y, y ≠ x → inPair a b y := by
    have hlarge := not_lt.mp (mt (hmem x) hx)
    have hxo : x = o := Fin.ext (by dsimp [o]; omega)
    have hadj (y : Fin n) (hy : y.val < 2*m) : H.Adj x y := by
      have hq : y ∈ Q := by
        dsimp [Q]
        rw [ite_eq_right (by omega : n ≠ 2*m)]
        exact mem_erase.mpr ⟨by omega, mem_univ _⟩
      refine (fromEdgeSet_adj _).mpr ⟨mem_union.mpr (.inr ?_), by omega⟩
      exact mem_image.mpr ⟨y, hq, by rw [hxo]⟩
    refine ⟨fun i => ⟨hadj _ (by rw [ha]; omega), ?_⟩, fun i =>
      ⟨hadj _ (by rw [hb]; omega), ?_⟩, fun y hy => hmem y (by omega)⟩
    · simp only [orderedInk, Sym2.lift_mk, ha, max_eq_left (by omega : i.val ≤ x.val),
        min_eq_right (by omega : i.val ≤ x.val), ite_eq_left hlarge, ite_eq_left i.isLt]
    · simp only [orderedInk, Sym2.lift_mk, hb, max_eq_left (by omega : m + i.val ≤ x.val),
        min_eq_right (by omega : m + i.val ≤ x.val), ite_eq_left hlarge,
        ite_eq_right (by omega : ¬m + i.val < m)]
  have hconn : H.Connected := by
    let t : Fin m := ⟨0, hm.trans' (by decide)⟩
    have hreach (x : Fin n) : H.Reachable x (a t) := by
      by_cases hx : inPair a b x
      · rcases hx with ⟨i,rfl⟩|⟨i,rfl⟩
        · exact (h i t).reachable.trans (h t t).symm.reachable
        exact (h t i).symm.reachable
      exact ((he x hx).1 t).1.reachable
    have : Nonempty (Fin n) := ⟨o⟩
    exact Connected.mk fun x y => (hreach x).trans (hreach y).symm
  have hcol : rxIndexLe H 3 3 :=
    ⟨orderedInk n m, fun _ ht => cover_pair h hc he ht⟩
  have hsize : Nat.card H.edgeSet ≤ m*m + (if n = 2*m then 0 else n-1) := by
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
    have hsub : H.edgeFinset ⊆ F := by
      intro e he'
      rw [mem_edgeFinset, show H = fromEdgeSet (F : Set _) from rfl, edgeSet_fromEdgeSet] at he'
      exact he'.1
    refine (card_le_card hsub).trans ((card_union_le _ _).trans
      ((Nat.add_le_add card_image_le card_image_le).trans ?_))
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
    by_cases he' : n = 2*m <;> simp [Q, he']
  exact (min_upper H hconn hcol).trans (by exact_mod_cast hsize)

private lemma more_colors (n l t : ℕ) (hl : l ≤ t) :
    tMin n 3 t ≤ tMin n 3 l := by
  classical
  unfold tMin
  refine le_iInf fun H => le_iInf fun hconn => le_iInf fun h => ?_
  have h' : rxIndexLe H 3 t := by
    obtain ⟨C', hc⟩ := h
    refine ⟨fun e => Fin.castLE hl (C' e), fun S' hs => ?_⟩
    exact recolor (hc S' hs) fun _ _ he => Fin.ext (congrArg (fun x : Fin t => x.val) he)
  exact iInf_le_of_le H (iInf_le_of_le hconn (iInf_le_of_le h' le_rfl))

theorem prove_claim_1 : Audit.A7033.claim_1 := by
  have h3 : tMin 3 3 2 = 2 := by simpa using spanning_value 3 (by decide)
  have h4 : tMin 4 3 2 = 4 := by
    simpa using le_antisymm (square_value 4 (by decide)) (min_edges_strict 4 (by decide))
  have h5 : tMin 5 3 3 = 5 := by
    simpa using le_antisymm (square_value 5 (by decide)) (min_edges_strict 5 (by decide))
  have h33 : tMin 3 3 3 = 2 := by
    refine le_antisymm ((more_colors 3 2 3 (by decide)).trans h3.le) ?_
    simpa using min_edges 3 3
  have h43 : tMin 4 3 3 = 3 := by simpa using spanning_value 4 (by decide)
  refine ⟨⟨h3, h4, five_value, ?_⟩, ⟨h33, h43, h5, ?_⟩, ?_⟩
  · rintro n hn ⟨H, _, hr⟩
    have hh := (two_color_limit hr ⟨0, by omega⟩).1
    rw [Fintype.card_fin] at hh
    omega
  · rintro n hn ⟨m, he⟩
    refine (pair_graph_bound n m (by omega) (by omega) (by omega)).trans ?_
    rw [ite_eq_left (by omega : n = 2*m)]
    have heq : n * n / 4 = m * m := by
      rw [he, show (m+m)*(m+m) = 4*(m*m) by ring]
      omega
    rw [heq, add_zero]
  · rintro n hn ⟨m, he⟩
    refine (pair_graph_bound n m (by omega) (by omega) (by omega)).trans ?_
    rw [ite_eq_right (by omega : n ≠ 2*m)]
    have heq : (n+3)*(n-1)/4 = m*m + (n-1) := by
      rw [he, show 2*m+1-1 = 2*m by omega,
        show (2*m+1+3)*(2*m) = 4*(m*m+2*m) by ring]
      omega
    rw [heq]

end Sub.S8017
