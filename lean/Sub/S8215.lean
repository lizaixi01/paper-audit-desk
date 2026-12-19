import Mathlib
import Audit.A2897

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8215

open Audit.A2897

open Finset Function
open scoped Classical

variable {V : Type*} {k n : ℕ}

private def rainbow {V : Type*} {n : ℕ} (G : Fin n → SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (_ : NeZero k), ∃ x : Fin k → V, ∃ c : Fin k → Fin n, CycleTrans G x c

-- A cut is an ordering with one unconstrained edge.  Its color is spare.
private def cut [NeZero k] (G : Fin n → SimpleGraph V)
    (x : Fin k → V) (c : Fin k → Fin n) (d : Fin k) : Prop :=
  Injective x ∧ Injective c ∧ ∀ i, i ≠ d → (G (c i)).Adj (x i) (x (i+1))

private lemma last_eq (m : ℕ) : Fin.last m = (-1 : Fin (m+1)) :=
  eq_neg_iff_add_eq_zero.mpr (Fin.last_add_one m)

private lemma last_val [NeZero k] : (-1 : Fin k).val = k-1 := by
  cases k with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => rw [←last_eq]; rfl

private lemma val_next [NeZero k] (i : Fin k) (h : i ≠ -1) :
    (i+1).val = i.val+1 := by
  cases k with
  | zero => exact (Fin.elim0 i)
  | succ m => rw [Fin.val_add_one,last_eq,ite_eq_right h]

private def turn [NeZero k] (d : Fin k) : Equiv.Perm (Fin k) := Equiv.addRight (d+1)

private lemma turn_last [NeZero k] (d : Fin k) : turn d (-1) = d := by
  change -1+(d+1) = d
  abel

private lemma turn_next [NeZero k] (d i : Fin k) : turn d (i+1) = turn d i + 1 := by
  change (i+1)+(d+1) = i+(d+1)+1
  abel

private lemma rotate_cut [NeZero k] {G : Fin n → SimpleGraph V} {x : Fin k → V}
    {c : Fin k → Fin n} {d : Fin k} (h : cut G x c d) :
    cut G (x ∘ turn d) (c ∘ turn d) (-1) := by
  refine ⟨h.1.comp (turn d).injective,h.2.1.comp (turn d).injective,?_⟩
  intro i hi
  simp only [comp_apply,turn_next]
  exact h.2.2 _ (fun he => hi ((turn d).injective (he.trans (turn_last d).symm)))

-- The new last vertex is inserted between d and d+1.  Old indices are
-- embedded in their cyclic order via slot.
private def slot [NeZero k] (d i : Fin k) : Fin (k+1) := ((turn d).symm i).castSucc

private def extendAt [NeZero k] (d : Fin k) (x : Fin k → V) (y : V) : Fin (k+1) → V :=
  Fin.snoc (α := fun _ => V) (x ∘ turn d) y

private lemma slot_inj [NeZero k] (d : Fin k) : Injective (slot d) :=
  (Fin.castSucc_injective k).comp (turn d).symm.injective

private lemma slot_ne [NeZero k] (d i : Fin k) : slot d i ≠ Fin.last k :=
  Fin.castSucc_ne_last _

private lemma slot_cases [NeZero k] (d : Fin k) (j : Fin (k+1)) :
    j = Fin.last k ∨ ∃ i, j = slot d i := by
  induction j using Fin.lastCases with
  | last => exact Or.inl rfl
  | cast j => exact Or.inr ⟨turn d j,by simp [slot]⟩

private lemma ext_old [NeZero k] (d i : Fin k) (x : Fin k → V) (y : V) :
    extendAt d x y (slot d i) = x i := by simp [extendAt,slot]

private lemma ext_last [NeZero k] (d : Fin k) (x : Fin k → V) (y : V) :
    extendAt d x y (Fin.last k) = y := by simp [extendAt]

private lemma extend_inj [NeZero k] (d : Fin k) {x : Fin k → V} {y : V}
    (hx : Injective x) (hy : ∀ i, x i ≠ y) :
    Injective (extendAt d x y) := by
  intro a b he
  rcases slot_cases d a with rfl | ⟨i,rfl⟩ <;>
    rcases slot_cases d b with rfl | ⟨j,rfl⟩ <;> simp only [ext_old,ext_last] at he
  · rfl
  · exact (hy j he.symm).elim
  · exact (hy i he).elim
  · rw [hx he]

private lemma slot_cut [NeZero k] (d : Fin k) : slot d d + 1 = Fin.last k := by
  have he : (turn d).symm d = -1 := (turn d).symm_apply_eq.mpr (turn_last d).symm
  apply Fin.ext
  rw [Fin.val_add_one,ite_eq_right (slot_ne _ _),slot,he,Fin.val_castSucc,last_val,Fin.val_last]
  have := NeZero.pos k
  omega

private lemma slot_first [NeZero k] (d : Fin k) :
    Fin.last k + 1 = slot d (d+1) := by
  have ht : turn d 0 = d+1 := by change 0+(d+1) = _; simp
  rw [Fin.last_add_one,slot,(turn d).symm_apply_eq.mpr ht.symm]
  rfl

private lemma slot_next [NeZero k] (d i : Fin k) (hi : i ≠ d) :
    slot d i + 1 = slot d (i+1) := by
  have hn : (turn d).symm i ≠ -1 :=
    fun h => hi (((turn d).symm_apply_eq.mp h).trans (turn_last d))
  have hs : (turn d).symm (i+1) = (turn d).symm i + 1 := by
    apply (turn d).injective
    rw [turn_next,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  apply Fin.ext
  rw [Fin.val_add_one,ite_eq_right (slot_ne _ _),slot,slot,hs,Fin.val_castSucc,
    Fin.val_castSucc,val_next _ hn]

-- Reverse the part strictly after i.  Interior edges are read backwards,
-- while colors i and -1 are used for the two joining edges.
private def revVertex (i j : Fin k) : Fin k :=
  if h : i.val < j.val then ⟨k+i.val-j.val,by omega⟩ else j

private def revEdge [NeZero k] (i j : Fin k) : Fin k :=
  if h : i.val < j.val ∧ j ≠ -1 then ⟨k+i.val-1-j.val,by omega⟩ else j

private lemma rv_inj (i : Fin k) : Injective (revVertex i) := by
  intro a b he
  apply Fin.ext
  have hv := congrArg Fin.val he
  unfold revVertex at hv
  split_ifs at hv <;> (try simp only at hv) <;> omega

private lemma re_inj [NeZero k] (i : Fin k) : Injective (revEdge i) := by
  intro a b he
  apply Fin.ext
  have hv := congrArg Fin.val he
  have hl := last_val (k := k)
  unfold revEdge at hv
  split_ifs at hv <;> (try simp only at hv) <;> omega

private lemma reverse_join [NeZero k] {G : Fin n → SimpleGraph V}
    {x : Fin k → V} {c : Fin k → Fin n} {i : Fin k}
    (hx : Injective x) (hc : Injective c) (hi : i ≠ -1)
    (hp : ∀ j, j ≠ -1 → j ≠ i → (G (c j)).Adj (x j) (x (j+1)))
    (he : (G (c i)).Adj (x i) (x (-1)))
    (hs : (G (c (-1))).Adj (x 0) (x (i+1))) : rainbow G k := by
  refine ⟨inferInstance,x ∘ revVertex i,c ∘ revEdge i,hx.comp (rv_inj i),
    hc.comp (re_inj i),?_⟩
  intro j
  have hl := last_val (k := k)
  have hi' := val_next i hi
  simp only [comp_apply]
  by_cases hlast : j = -1
  · subst j
    have e : revVertex i (-1) = i+1 := by
      apply Fin.ext
      unfold revVertex
      split <;> (try simp only) <;> omega
    rw [neg_add_cancel,e,show revVertex i 0 = 0 by simp [revVertex],
      show revEdge i (-1) = -1 by simp [revEdge]]
    exact hs.symm
  have hj := val_next j hlast
  by_cases hij : j = i
  · subst j
    have e : revVertex i (i+1) = -1 := by
      apply Fin.ext
      unfold revVertex
      split <;> (try simp only) <;> omega
    rw [e,show revVertex i i = i by simp [revVertex],show revEdge i i = i by simp [revEdge]]
    exact he
  by_cases hji : j.val < i.val
  · rw [show revVertex i j = j from dite_eq_right (by omega),
      show revVertex i (j+1) = j+1 from dite_eq_right (by omega),
      show revEdge i j = j from dite_eq_right (by omega)]
    exact hp j hlast hij
  have hr : (revEdge i j).val = k+i.val-1-j.val := by
    unfold revEdge
    rw [dite_eq_left (by omega)]
  have hn : revEdge i j ≠ -1 := by omega
  have h1 : revVertex i j = revEdge i j + 1 := by
    apply Fin.ext
    rw [val_next _ hn,revVertex,dite_eq_left (by omega)]
    simp only
    omega
  have h2 : revVertex i (j+1) = revEdge i j := by
    apply Fin.ext
    rw [revVertex,dite_eq_left (by omega)]
    simp only
    omega
  rw [h1,h2]
  exact (hp _ hn (by omega)).symm

private lemma outside {U : Type*} [Fintype U] (x : Fin k → U)
    (h : k < Fintype.card U) : ∃ y, ∀ i, x i ≠ y := by
  by_contra! he
  have hs := Fintype.card_le_of_surjective x he
  rw [Fintype.card_fin] at hs
  omega

private lemma full_image {U : Type*} [Fintype U] {x : Fin k → U}
    (hx : Injective x) (h : Fintype.card U = k) : Bijective x :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨hx,by rw [Fintype.card_fin,h]⟩

private lemma count_neighbours {U : Type*} [Fintype U] [Fintype V]
    (G : Fin n → SimpleGraph V) (a : Fin n) (v : V) (f : U → V) (hf : Injective f)
    (hc : ∀ w, (G a).Adj v w → ∃ i, f i = w) :
    (univ.filter fun i => (G a).Adj v (f i)).card = degOf G a v := by
  rw [degOf,Nat.card_eq_fintype_card,Fintype.card_subtype]
  apply card_bij (fun i _ => f i)
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ he => hf he
  intro w hw
  have ha := (mem_filter.mp hw).2
  obtain ⟨i,rfl⟩ := hc w ha
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩

private lemma too_small {U : Type*} [Fintype U] (s t : Finset U)
    (u : U) (hs : u ∉ s) (ht : u ∉ t) (h : ∀ i, i ∈ s → i ∈ t → False) :
    s.card + t.card < Fintype.card U := by
  have hd : Disjoint s t := disjoint_left.mpr (fun {v} => h v)
  rw [←card_union_of_disjoint hd]
  have hl := card_le_univ (insert u (s ∪ t))
  rw [card_insert_of_notMem (by simp [hs,ht])] at hl
  exact hl

private lemma strict_size [Fintype V] (G : Fin n → SimpleGraph V)
    (a : Fin n) (v : V) (S : Finset V) (hv : v ∈ S)
    (h : ∀ w, (G a).Adj v w → w ∈ S) : degOf G a v < S.card := by
  rw [degOf,Nat.card_eq_fintype_card,Fintype.card_subtype]
  apply card_lt_card
  refine ⟨fun w hw => h w (mem_filter.mp hw).2,?_⟩
  intro hi
  exact (mem_filter.mp (hi hv)).2.ne rfl

private lemma crossing [Fintype V] {G : Fin n → SimpleGraph V} [NeZero k]
    (hn : Fintype.card V = n) (hd : MinDegHalf (n := n) G) (hk : k < n)
    (x : Fin k → V) (a : Fin n) :
    ∃ i y, (∀ j, x j ≠ y) ∧ (G a).Adj (x i) y := by
  let S := univ.image x
  obtain ⟨z,hz⟩ := outside x (hn.symm ▸ hk)
  by_contra! he
  have h1 : degOf G a (x 0) < S.card := by
    apply strict_size _ _ _ _ (mem_image.mpr ⟨0,mem_univ _,rfl⟩)
    intro w hw
    by_contra hnw
    exact he 0 w (fun j h => hnw (mem_image.mpr ⟨j,mem_univ _,h⟩)) hw
  have h2 : degOf G a z < Sᶜ.card := by
    apply strict_size
    · exact mem_compl.mpr (fun h => by
        obtain ⟨i,_,hi⟩ := mem_image.mp h
        exact hz i hi)
    intro w hw
    apply mem_compl.mpr
    intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact he i z hz hw.symm
  rw [card_compl,hn] at h2
  have := hd a (x 0)
  have := hd a z
  omega

private lemma update_inj {U W : Type*} [DecidableEq U] {x : U → W}
    (hx : Injective x) {z : W} (hz : ∀ i, x i ≠ z) (d : U) :
    Injective (update x d z) := by
  intro i j he
  by_cases hi : i = d <;> by_cases hj : j = d
  · exact hi.trans hj.symm
  · rw [hi,update_self,update_of_ne hj] at he
    exact (hz j he.symm).elim
  · rw [hj,update_self,update_of_ne hi] at he
    exact (hz i he).elim
  · rw [update_of_ne hi,update_of_ne hj] at he
    exact hx he

private lemma spare [NeZero k] {G : Fin n → SimpleGraph V}
    {x : Fin k → V} {c : Fin k → Fin n} {d : Fin k} (h : cut G x c d)
    {b : Fin n} (hb : ∀ i, c i ≠ b) :
    cut G x (update c d b) d ∧ ∀ i, update c d b i ≠ c d := by
  refine ⟨⟨h.1,update_inj h.2.1 hb d,?_⟩,?_⟩
  · intro i hi
    rw [update_of_ne hi]
    exact h.2.2 _ hi
  intro i
  by_cases he : i = d
  · rw [he,update_self]
    exact (hb d).symm
  · rw [update_of_ne he]
    exact h.2.1.ne he

private lemma through [NeZero k] {G : Fin n → SimpleGraph V}
    {x : Fin k → V} {c : Fin k → Fin n} {d : Fin k} (h : cut G x c d)
    {y : V} (hy : ∀ i, x i ≠ y) {m : Fin n} (hm : ∀ i, c i ≠ m)
    (e : (G (c d)).Adj (x d) y) :
    cut G (extendAt d x y) (extendAt d c m) (Fin.last k) := by
  refine ⟨extend_inj d h.1 hy,extend_inj d h.2.1 hm,?_⟩
  intro j hj
  obtain ⟨i,rfl⟩ := (slot_cases d j).resolve_left hj
  rw [ext_old,ext_old]
  by_cases hi : i = d
  · rw [hi,slot_cut,ext_last]
    exact e
  rw [slot_next d i hi,ext_old]
  exact h.2.2 i hi

private lemma close_extra [NeZero k] {G : Fin n → SimpleGraph V}
    {x : Fin k → V} {c : Fin k → Fin n} {d : Fin k} (h : cut G x c d)
    {y : V} (hy : ∀ i, x i ≠ y) {m : Fin n} (hm : ∀ i, c i ≠ m)
    (e : (G (c d)).Adj (x d) y) (f : (G m).Adj y (x (d+1))) :
    rainbow G (k+1) := by
  have hp := through h hy hm e
  refine ⟨inferInstance,_,_,hp.1,hp.2.1,?_⟩
  intro j
  by_cases hj : j = Fin.last k
  · rw [hj,ext_last,ext_last,slot_first,ext_old]
    exact f
  exact hp.2.2 _ hj

-- Extend the cyclic shift to all of V by fixing every unused vertex.
-- A common point for two neighbourhoods either supplies an outside
-- closing vertex or determines where to reverse the suffix.
private lemma close_short [Fintype V] [NeZero k] {G : Fin n → SimpleGraph V}
    {x : Fin k → V} {c : Fin k → Fin n} (h : cut G x c (-1))
    (hn : Fintype.card V = n) (hd : MinDegHalf (n := n) G) (hk : k < n) :
    rainbow G k ∨ rainbow G (k+1) := by
  obtain ⟨b,hb⟩ := outside c (by rw [Fintype.card_fin]; exact hk)
  let R := Function.extend x (fun i => x (i+1)) id
  have hr (i : Fin k) : R (x i) = x (i+1) := h.1.extend_apply _ _ i
  have fix (z : V) (hz : ¬∃ i, x i = z) : R z = z := Function.extend_apply' _ _ _ hz
  have hs : Surjective R := by
    intro z
    by_cases he : ∃ i, x i = z
    · obtain ⟨i,rfl⟩ := he
      exact ⟨x (i-1),by rw [hr,sub_add_cancel]⟩
    exact ⟨z,fix z he⟩
  let A := univ.filter fun z => (G (c (-1))).Adj (x 0) (R z)
  let B := univ.filter fun z => (G b).Adj (x (-1)) z
  have ha : A.card = degOf G (c (-1)) (x 0) :=
    count_neighbours _ _ _ R (Finite.injective_iff_surjective.mpr hs) (fun z _ => hs z)
  have hb' : B.card = degOf G b (x (-1)) :=
    count_neighbours _ _ _ id injective_id (fun z _ => ⟨z,rfl⟩)
  obtain ⟨z,hz,hz'⟩ : ∃ z ∈ A, z ∈ B := by
    by_contra! he
    have hu : x (-1) ∉ A := by
      intro hm
      have hh := (mem_filter.mp hm).2
      rw [hr,neg_add_cancel] at hh
      exact hh.ne rfl
    have hv : x (-1) ∉ B := fun hm => (mem_filter.mp hm).2.ne rfl
    have lt := too_small A B _ hu hv he
    rw [ha,hb',hn] at lt
    have h1 := hd (c (-1)) (x 0)
    have h2 := hd b (x (-1))
    omega
  have h1 := (mem_filter.mp hz).2
  have h2 := (mem_filter.mp hz').2
  by_cases hi : ∃ i, x i = z
  · obtain ⟨i,rfl⟩ := hi
    rw [hr] at h1
    have hi' : i ≠ -1 := fun he => h2.ne (congrArg x he.symm)
    refine Or.inl (reverse_join h.1 (update_inj h.2.1 hb i) hi' ?_ ?_ ?_)
    · intro j hj hj'
      rw [update_of_ne hj']
      exact h.2.2 j hj
    · rw [update_self]
      exact h2.symm
    · rw [update_of_ne hi'.symm]
      exact h1
  · rw [fix z hi] at h1
    obtain ⟨hp,hm⟩ := spare h hb
    exact Or.inr (close_extra hp (fun i he => hi ⟨i,he⟩) hm
      (by rw [update_self]; exact h2) (by rw [neg_add_cancel]; exact h1.symm))

private lemma one_more [Fintype V] [NeZero k] {G : Fin n → SimpleGraph V}
    (hn : Fintype.card V = n) (hd : MinDegHalf (n := n) G)
    (hk : k+1 < n) {x : Fin k → V} {c : Fin k → Fin n}
    (h : ∀ d, cut G x c d) :
    rainbow G (k+1) ∨ rainbow G (k+2) := by
  obtain ⟨b,hb⟩ := outside c (by rw [Fintype.card_fin]; omega)
  obtain ⟨d,y,hy,e⟩ := crossing hn hd (by omega : k < n) x b
  obtain ⟨hp,hm⟩ := spare (h d) hb
  have he : (G (update c d b d)).Adj (x d) y := by rw [update_self]; exact e
  exact close_short (rotate_cut (through hp hy hm he)) hn hd hk

private lemma reach [Fintype V] {G : Fin n → SimpleGraph V}
    (hn : Fintype.card V = n) (hd : MinDegHalf (n := n) G)
    (k : ℕ) (hk : k+2 < n) :
    rainbow G (k+2) ∨ rainbow G (k+3) := by
  induction k with
  | zero =>
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
    let x : Fin 1 → V := fun _ => v
    let c : Fin 1 → Fin n := fun _ => ⟨0,by omega⟩
    apply one_more hn hd (by omega : 1+1 < n) (x := x) (c := c)
    exact fun d => ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _,
      fun i hi => (hi (Subsingleton.elim i d)).elim⟩
  | succ k ih =>
    rcases ih (by omega) with ⟨_,x,c,hx,hc,he⟩ | h
    · exact one_more hn hd hk (x := x) (c := c) (fun _ => ⟨hx,hc,fun i _ => he i⟩)
    exact Or.inl h

private lemma near_cycle [Fintype V] {G : Fin (k+1) → SimpleGraph V}
    (hn : Fintype.card V = k+1) (hd : MinDegHalf (n := k+1) G)
    (hk : 2 ≤ k) : rainbow G k ∨ rainbow G (k+1) := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
  exact reach hn hd j (by omega)

private lemma full_cycle [Fintype V] [NeZero n] {G : Fin n → SimpleGraph V}
    (hn : Fintype.card V = n) (h : rainbow G n) :
    ∃ x : Fin n → V, ∃ c : Fin n → Fin n, CycleTrans G x c ∧ Bijective x ∧ Bijective c := by
  obtain ⟨_,x,c,hx,hc,he⟩ := h
  exact ⟨x,c,⟨hx,hc,he⟩,full_image hx hn,full_image hc (Fintype.card_fin n)⟩

theorem prove_claim_3 : Audit.A2897.claim_3 := by
  intro k _ V _ _ hn G hk hd hno
  rcases near_cycle hn hd (by omega) with ⟨_,x,c,hc⟩ | h
  · exact ⟨x,c,hc⟩
  obtain ⟨x,c,hc⟩ := full_cycle hn h
  exact False.elim (hno x c hc)

-- Count all usable outgoing colors into a given endpoint, including
-- the predecessor edge.  This convention will also work for a cut.
private noncomputable def into (G : Fin n → SimpleGraph V) (x : Fin k → V)
    (c : Fin k → Fin n) (v : V) :=
  univ.filter fun i => (G (c i)).Adj (x i) v

private lemma mem_into {G : Fin n → SimpleGraph V} {x : Fin k → V}
    {c : Fin k → Fin n} {v : V} {i : Fin k} :
    i ∈ into G x c v ↔ (G (c i)).Adj (x i) v := by simp [into]

private lemma end_small [Fintype V] [NeZero n] {G : Fin n → SimpleGraph V}
    (hn : Fintype.card V = n) (hd : MinDegHalf (n := n) G) (hno : ¬rainbow G n)
    {x : Fin n → V} {c : Fin n → Fin n} {d : Fin n} (h : cut G x c d) :
    (into G x c (x d)).card < n/2 := by
  let A := univ.filter fun i => (G (c d)).Adj (x (d+1)) (x (i+1))
  let B := into G x c (x d)
  have hbij : Bijective (fun i => x (i+1)) :=
    (full_image h.1 hn).comp (Equiv.addRight (1 : Fin n)).bijective
  have ha : A.card = degOf G (c d) (x (d+1)) :=
    count_neighbours _ _ _ _ hbij.1 (fun v _ => hbij.2 v)
  have hda : d ∉ A := fun hm => (mem_filter.mp hm).2.ne rfl
  have hdb : d ∉ B := fun hm => (mem_into.mp hm).ne rfl
  have dis (i : Fin n) (hi : i ∈ A) (hi' : i ∈ B) : False := by
    let j := (turn d).symm i
    have hj : turn d j = i := Equiv.apply_symm_apply _ _
    have hne : j ≠ -1 := fun e => hda (by rwa [←hj,e,turn_last] at hi)
    have hp := rotate_cut h
    apply hno
    refine reverse_join hp.1 hp.2.1 hne (fun l hl _ => hp.2.2 l hl) ?_ ?_
    · simp only [comp_apply,hj,turn_last]
      exact mem_into.mp hi'
    · have h0 : turn d 0 = d+1 := by change 0+(d+1) = _; simp
      simp only [comp_apply,turn_last,h0,turn_next,hj]
      exact (mem_filter.mp hi).2
  have hlt := too_small A B d hda hdb dis
  rw [Fintype.card_fin,ha] at hlt
  have hdeg := hd (c d) (x (d+1))
  change B.card < n/2
  omega

private lemma all_but_one [Fintype V] [NeZero k]
    (hn : Fintype.card V = k+1) {x : Fin k → V} {y : V}
    (hx : Injective x) (hy : ∀ i, x i ≠ y) (v : V) (hv : v ≠ y) :
    ∃ i, x i = v := by
  obtain ⟨j,rfl⟩ := (full_image (extend_inj 0 hx hy) hn).2 v
  rcases slot_cases 0 j with rfl | ⟨i,rfl⟩
  · exact (hv (ext_last _ _ _)).elim
  exact ⟨i,(ext_old _ _ _ _).symm⟩

private noncomputable def targets [NeZero k] (G : Fin n → SimpleGraph V)
    (x : Fin k → V) (m : Fin n) (y : V) :=
  univ.filter fun i => (G m).Adj y (x (i+1))

private lemma target_card [Fintype V] [NeZero k]
    (hn : Fintype.card V = k+1) (G : Fin n → SimpleGraph V)
    {x : Fin k → V} {y : V} (hx : Injective x) (hy : ∀ i, x i ≠ y) (m : Fin n) :
    (targets G x m y).card = degOf G m y := by
  apply count_neighbours _ _ _ (fun i => x (i+1))
  · exact hx.comp (Equiv.addRight (1 : Fin k)).injective
  · intro v hv
    obtain ⟨i,rfl⟩ := all_but_one hn hx hy v hv.ne.symm
    exact ⟨i-1,by rw [sub_add_cancel]⟩

private lemma both_sides [Fintype V] [NeZero k]
    (hn : Fintype.card V = k+1) {G : Fin (k+1) → SimpleGraph V}
    (hd : MinDegHalf (n := k+1) G)
    {x : Fin k → V} {y : V} (hx : Injective x) (hy : ∀ i, x i ≠ y)
    (b m : Fin (k+1)) : ∃ j, (G b).Adj (x j) y ∧ (G m).Adj y (x (j+1)) := by
  let A := univ.filter fun i => (G b).Adj y (x i)
  have ha : A.card = degOf G b y :=
    count_neighbours _ _ _ _ hx (fun v h => all_but_one hn hx hy v h.ne.symm)
  by_contra! he
  have hdis : Disjoint A (targets G x m y) := disjoint_left.mpr (fun {i} hi hj =>
    he i (mem_filter.mp hi).2.symm (mem_filter.mp hj).2)
  have hu := card_le_univ (A ∪ targets G x m y)
  rw [card_union_of_disjoint hdis,ha,target_card hn G hx hy m,Fintype.card_fin] at hu
  have h1 := hd b y
  have h2 := hd m y
  omega

-- Insert y after j; the edge out of a is now the only possible gap.
private lemma broken_insert [NeZero k] {G : Fin n → SimpleGraph V}
    {x : Fin k → V} (hx : Injective x) {y : V} (hy : ∀ i, x i ≠ y)
    {d : Fin k → Fin n} (hd : Injective d) {m : Fin n} (hm : ∀ i, d i ≠ m)
    (j a : Fin k) (he : (G m).Adj y (x (j+1)))
    (hj : j ≠ a → (G (d j)).Adj (x j) y)
    (ha : ∀ i, i ≠ j → i ≠ a → (G (d i)).Adj (x i) (x (i+1))) :
    cut G (extendAt j x y) (extendAt j d m) (slot j a) := by
  refine ⟨extend_inj j hx hy,extend_inj j hd hm,?_⟩
  intro t ht
  rcases slot_cases j t with rfl | ⟨i,rfl⟩
  · rw [ext_last,ext_last,slot_first,ext_old]
    exact he
  have hia : i ≠ a := fun h => ht (congrArg _ h)
  by_cases hij : i = j
  · subst i
    rw [ext_old,ext_old,slot_cut,ext_last]
    exact hj hia
  rw [ext_old,ext_old,slot_next _ _ hij,ext_old]
  exact ha i hij hia

private lemma retained [Fintype V] [NeZero k] {G : Fin (k+1) → SimpleGraph V}
    (hn : Fintype.card V = k+1) (hd : MinDegHalf (n := k+1) G)
    (hno : ¬rainbow G (k+1))
    {x : Fin k → V} {d : Fin k → Fin (k+1)} {y : V} {m : Fin (k+1)} {j a : Fin k}
    (hp : cut G (extendAt j x y) (extendAt j d m) (slot j a))
    (U : Finset (Fin k)) (hu : ∀ i ∈ U, (G (d i)).Adj (x i) (x a)) :
    U.card < (k+1)/2 := by
  have hb := end_small hn hd hno hp
  rw [ext_old] at hb
  have hs : U.image (slot j) ⊆ into G (extendAt j x y) (extendAt j d m) (x a) := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    rw [mem_into,ext_old,ext_old]
    exact hu i hi
  have hc := card_le_card hs
  rw [card_image_of_injective _ (slot_inj j)] at hc
  exact hc.trans_lt hb

private lemma at_target [Fintype V] [NeZero k] {G : Fin (k+1) → SimpleGraph V}
    (hn : Fintype.card V = k+1) (hd : MinDegHalf (n := k+1) G)
    (hno : ¬rainbow G (k+1)) {x : Fin k → V} {c : Fin k → Fin (k+1)}
    (h : CycleTrans G x c) {y : V} (hy : ∀ i, x i ≠ y)
    {m : Fin (k+1)} (hm : ∀ i, c i ≠ m) {a : Fin k} (ha : a ∈ targets G x m y) :
    (into G x c (x a)).card < (k+1)/2 := by
  have hp := broken_insert h.1 hy h.2.1 hm a a (mem_filter.mp ha).2
    (fun h' => (h' rfl).elim) (fun i _ _ => h.2.2 i)
  exact retained hn hd hno hp _ (fun _ hi => mem_into.mp hi)

private lemma at_vertex [Fintype V] [NeZero k] {G : Fin (k+1) → SimpleGraph V}
    (hn : Fintype.card V = k+1) (hd : MinDegHalf (n := k+1) G)
    (hno : ¬rainbow G (k+1)) {x : Fin k → V} {c : Fin k → Fin (k+1)}
    (h : CycleTrans G x c) {y : V} (hy : ∀ i, x i ≠ y)
    {m : Fin (k+1)} (hm : ∀ i, c i ≠ m) (a : Fin k) :
    (into G x c (x a)).card ≤ (k+1)/2 := by
  obtain ⟨j,hj,he⟩ := both_sides hn hd h.1 hy (c a) m
  let d := c ∘ Equiv.swap a j
  have hs (i : Fin k) (hij : i ≠ j) (hia : i ≠ a) : d i = c i := by
    simp [d,Equiv.swap_apply_of_ne_of_ne hia hij]
  have h1 : Injective d := h.2.1.comp (Equiv.swap a j).injective
  have h2 : ∀ i, d i ≠ m := fun _ => hm _
  have hp := broken_insert h.1 hy h1 h2 j a he (fun _ => by simpa [d] using hj)
    (fun i hij hia => by rw [hs i hij hia]; exact h.2.2 i)
  let U := into G x c (x a)
  have h3 : (U.erase j).card < (k+1)/2 := by
    apply retained hn hd hno hp
    intro i hi
    obtain ⟨hij,hmem⟩ := mem_erase.mp hi
    have he' := mem_into.mp hmem
    rw [hs i hij (fun e => he'.ne (congrArg x e))]
    exact he'
  by_cases hmem : j ∈ U
  · rw [card_erase_of_mem hmem] at h3
    change U.card ≤ _
    omega
  rw [erase_eq_of_notMem hmem] at h3
  exact h3.le

private lemma at_outside [Fintype V] [NeZero k] {G : Fin (k+1) → SimpleGraph V}
    (hn : Fintype.card V = k+1) (hno : ¬rainbow G (k+1))
    {x : Fin k → V} {c : Fin k → Fin (k+1)} (h : CycleTrans G x c)
    {y : V} (hy : ∀ i, x i ≠ y) {m : Fin (k+1)} (hm : ∀ i, c i ≠ m) :
    (into G x c y).card + degOf G m y ≤ k := by
  have hdis : Disjoint (into G x c y) (targets G x m y) := by
    apply disjoint_left.mpr
    intro i hi hj
    have hp : cut G x c i := ⟨h.1,h.2.1,fun j _ => h.2.2 j⟩
    exact hno (close_extra hp hy hm (mem_into.mp hi) (mem_filter.mp hj).2)
  have hle := card_le_univ (into G x c y ∪ targets G x m y)
  rwa [card_union_of_disjoint hdis,target_card hn G h.1 hy m,Fintype.card_fin] at hle

private lemma double_count [Fintype V] (G : Fin n → SimpleGraph V)
    (x : Fin k → V) (c : Fin k → Fin n) :
    (∑ v, (into G x c v).card) = ∑ i, degOf G (c i) (x i) := by
  calc
    _ = ∑ v, ∑ i, if (G (c i)).Adj (x i) v then 1 else 0 := by
      exact sum_congr rfl fun v _ => by rw [sum_boole]; rfl
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by
        rw [sum_boole,degOf,Nat.card_eq_fintype_card,Fintype.card_subtype]
        rfl

private lemma separate_last [Fintype V] [NeZero k] (hn : Fintype.card V = k+1)
    {x : Fin k → V} {y : V} (hx : Injective x) (hy : ∀ i, x i ≠ y) (f : V → ℕ) :
    (∑ v, f v) = (∑ i, f (x i)) + f y := by
  let e := Equiv.ofBijective _ (full_image (extend_inj 0 hx hy) hn)
  rw [←e.sum_comp f,Fin.sum_univ_castSucc]
  change (∑ i : Fin k, f (extendAt 0 x y i.castSucc)) + f (extendAt 0 x y (Fin.last k)) = _
  rw [ext_last]
  congr 1
  simpa only [extendAt,Fin.snoc_castSucc,comp_apply] using
    Equiv.sum_comp (turn (0 : Fin k)) (fun i => f (x i))

private lemma force_cycle [Fintype V] [NeZero k] {G : Fin (k+1) → SimpleGraph V}
    (hn : Fintype.card V = k+1) (hd : MinDegHalf (n := k+1) G)
    (hr : rainbow G k) : rainbow G (k+1) := by
  by_contra hno
  obtain ⟨_,x,c,h⟩ := hr
  obtain ⟨y,hy⟩ := outside x (by rw [hn]; omega)
  obtain ⟨m,hm⟩ := outside c (by rw [Fintype.card_fin]; omega)
  let M := targets G x m y
  let f := fun v => (into G x c v).card
  have upper : (∑ i, f (x i)) + degOf G m y ≤ k * ((k+1)/2) := by
    have hu : (∑ i, (f (x i) + if i ∈ M then 1 else 0)) ≤ ∑ _i : Fin k, (k+1)/2 := by
      apply sum_le_sum
      intro i _
      split
      next hi => exact at_target hn hd hno h hy hm hi
      next =>
        rw [add_zero]
        exact at_vertex hn hd hno h hy hm i
    rw [sum_add_distrib,sum_boole,Nat.cast_id,
      show univ.filter (fun i => i ∈ M) = M by ext; simp,show M.card = degOf G m y from
      target_card hn G h.1 hy m,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hu
    exact hu
  have lower : k*(k+1) ≤ 2 * ((∑ i, f (x i)) + f y) := by
    rw [←separate_last hn h.1 hy,show (∑ v, f v) = _ from double_count G x c,mul_sum]
    have hh := sum_le_sum (s := univ) (fun i (_ : i ∈ (@univ (Fin k) _)) => hd (c i) (x i))
    rwa [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
  have last : f y + degOf G m y ≤ k := at_outside hn hno h hy hm
  have hm' := hd m y
  have hround := Nat.mul_le_mul_left k (show 2*((k+1)/2) ≤ k+1 by omega)
  nlinarith

theorem prove_claim_1 : Audit.A2897.claim_1 := by
  intro n _ V _ _ hn G hk hd
  apply full_cycle hn
  cases n with
  | zero => omega
  | succ k =>
    let _ : NeZero k := ⟨by omega⟩
    exact (near_cycle hn hd (by omega)).elim (force_cycle hn hd) id

end Sub.S8215
