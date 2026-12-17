import Mathlib
import Audit.A5831

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6195

open Equiv Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

def luoC3D_OddOnly (f : Perm α) : Prop := ∀ n ∈ f.cycleType, Odd n

def luoC3D_del (f : Perm α) (x : α) : Perm α := swap x (f x) * f

theorem luoC3D_odd_mul {f g : Perm α} (h : Perm.Disjoint f g) :
    luoC3D_OddOnly (f*g) ↔ luoC3D_OddOnly f ∧ luoC3D_OddOnly g := by
  simp only [luoC3D_OddOnly, h.cycleType_mul, Multiset.mem_add]
  constructor
  · intro H
    exact ⟨fun n hn => H n (Or.inl hn), fun n hn => H n (Or.inr hn)⟩
  · rintro ⟨H,K⟩ n (hn|hn)
    · exact H n hn
    · exact K n hn

theorem luoC3D_odd_cycle {f : Perm α} (h : IsCycle f) :
    luoC3D_OddOnly f ↔ Odd f.support.card := by simp [luoC3D_OddOnly, h.cycleType]

theorem luoC3D_del_support_sub (f : Perm α) (x : α) : (luoC3D_del f x).support ≤ f.support := by
  intro y hy
  exact (mem_support_swap_mul_imp_mem_support_ne hy).1

theorem luoC3D_del_card (f : Perm α) (x : α) (hx : f x ≠ x) (h : f (f x) ≠ x) :
    (luoC3D_del f x).support.card + 1 = f.support.card := by
  rw [luoC3D_del, support_swap_mul_eq _ _ h, Finset.sdiff_singleton_eq_erase]
  exact Finset.card_erase_add_one (mem_support.mpr hx)

theorem luoC3D_del_mul {c r : Perm α} {x : α} (hr : r x = x) :
    luoC3D_del (c*r) x = luoC3D_del c x * r := by simp [luoC3D_del, mul_apply, hr, mul_assoc]

theorem luoC3D_odd_cycle_del_two {c : Perm α} {x : α} (hc : IsCycle c)
    (hx : c x ≠ x) (hxx : c (c x) ≠ x) :
    luoC3D_OddOnly (luoC3D_del (luoC3D_del c x) (c x)) ↔ luoC3D_OddOnly c := by
  let y := c x
  let g := luoC3D_del c x
  have hg : IsCycle g := hc.swap_mul hx hxx
  have hgy : g y ≠ y := by
    change swap x (c x) (c (c x)) ≠ c x
    have hne : c (c x) ≠ c x := c.injective.ne hx
    rw [swap_apply_of_ne_of_ne hxx hne]
    exact hne
  have hcnt : g.support.card + 1 = c.support.card := luoC3D_del_card c x hx hxx
  by_cases hh : g (g y) = y
  · have hg_swap := hg.eq_swap_of_apply_apply_eq_self hgy hh
    have hd : luoC3D_del g y = 1 := by
      unfold luoC3D_del
      nth_rw 2 [hg_swap]
      simp
    have hg_card : g.support.card = 2 := by
      rw [hg_swap, card_support_swap hgy.symm]
    change luoC3D_OddOnly (luoC3D_del g y) ↔ luoC3D_OddOnly c
    rw [hd, luoC3D_odd_cycle hc]
    have h3 : c.support.card = 3 := by omega
    simp [luoC3D_OddOnly, h3, show Odd (3 : ℕ) by decide]
  · have hg2 : IsCycle (luoC3D_del g y) := hg.swap_mul hgy hh
    change luoC3D_OddOnly (luoC3D_del g y) ↔ luoC3D_OddOnly c
    have hcnt2 := luoC3D_del_card g y hgy hh
    rw [luoC3D_odd_cycle hg2, luoC3D_odd_cycle hc]
    rw [Nat.odd_iff, Nat.odd_iff]
    omega

theorem luoC3D_odd_del_two (f : Perm α) (x : α) (hx : f x ≠ x)
    (hxx : f (f x) ≠ x) :
    luoC3D_OddOnly (swap (f x) (f (f x)) * (swap x (f x) * f)) ↔ luoC3D_OddOnly f := by
  classical
  let c := f.cycleOf x
  let r := f * c⁻¹
  have hcMem : c ∈ f.cycleFactorsFinset := cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hx)
  have hc : IsCycle c := (mem_cycleFactorsFinset_iff.mp hcMem).1
  have hdis : Perm.Disjoint r c := disjoint_mul_inv_of_mem_cycleFactorsFinset hcMem
  have hf : f = c*r := by rw [← hdis.commute.eq]; simp [r, mul_assoc]
  have hcx : c x = f x := cycleOf_apply_self f x
  have hxm : x ∈ c.support := mem_support.mpr (hcx.trans_ne hx)
  have hym : f x ∈ c.support := by
    apply mem_support.mpr
    rw [← hcx]
    exact c.injective.ne (hcx.trans_ne hx)
  have hcy : c (f x) = f (f x) := (mem_cycleFactorsFinset_iff.mp hcMem).2 _ hym
  have hrx : r x = x := (hdis x).resolve_right (mem_support.mp hxm)
  have hry : r (f x) = f x := (hdis (f x)).resolve_right (mem_support.mp hym)
  have hd₁ : luoC3D_del f x = luoC3D_del c x * r := by rw [hf, luoC3D_del_mul hrx]
  have hd₂ : luoC3D_del (luoC3D_del f x) (f x) = luoC3D_del (luoC3D_del c x) (c x) * r := by
    conv_lhs => rw [hd₁, luoC3D_del_mul hry]
    rw [hcx]
  have hval : luoC3D_del f x (f x) = f (f x) := by
    change swap x (f x) (f (f x)) = _
    exact swap_apply_of_ne_of_ne hxx (f.injective.ne hx)
  have hs : (luoC3D_del (luoC3D_del c x) (c x)).support ≤ c.support :=
    (luoC3D_del_support_sub (luoC3D_del c x) (c x)).trans (luoC3D_del_support_sub c x)
  have hds : Perm.Disjoint (luoC3D_del (luoC3D_del c x) (c x)) r := hdis.symm.mono hs le_rfl
  have H :
      luoC3D_OddOnly (luoC3D_del (luoC3D_del f x) (f x)) ↔ luoC3D_OddOnly f := by
    rw [hd₂, hf, luoC3D_odd_mul hds, luoC3D_odd_mul hdis.symm,
      luoC3D_odd_cycle_del_two hc (hcx.trans_ne hx) (by rw [hcx,hcy]; exact hxx)]
  change luoC3D_OddOnly (swap (f x) (luoC3D_del f x (f x)) * luoC3D_del f x) ↔ luoC3D_OddOnly f at H
  rw [hval] at H
  exact H






open Equiv Equiv.Perm

def luoC3R_oddOnly {α : Type*} [Fintype α] [DecidableEq α] (w : Perm α) : Prop :=
  ∀ d ∈ w.cycleType, Odd d

def luoC3R_fixAway {α : Type*} (p : α → Prop) (w : Perm α) : Prop :=
  ∀ x, ¬p x → w x = x

theorem luoC3R_fixAway_mem_iff {α : Type*} {p : α → Prop} {w : Perm α}
    (h : luoC3R_fixAway p w) (x : α) : p (w x) ↔ p x := by
  classical
  constructor
  · intro hx
    by_contra hn
    exact hn (h x hn ▸ hx)
  · intro hx
    by_contra hn
    have he : w x = x := w.injective (h (w x) hn)
    exact hn (he.symm ▸ hx)

def luoC3R_fixedAwayEquiv {α : Type*} (p : α → Prop) [DecidablePred p] :
    {w : Perm α // luoC3R_fixAway p w} ≃ Perm (Subtype p) where
  toFun w := w.1.subtypePerm (luoC3R_fixAway_mem_iff w.2)
  invFun v := ⟨ofSubtype v, fun x hx => ofSubtype_apply_of_not_mem v hx⟩
  left_inv w := Subtype.ext (ofSubtype_subtypePerm _ (fun x hx => by
    by_contra hp
    exact hx (w.2 x hp)))
  right_inv v := by
    ext x
    exact ofSubtype_apply_coe v x

theorem luoC3R_oddOnly_restrict {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Prop) [DecidablePred p] (w : {w : Perm α // luoC3R_fixAway p w}) :
    luoC3R_oddOnly (luoC3R_fixedAwayEquiv p w) ↔ luoC3R_oddOnly w.1 := by
  have hw : ofSubtype (luoC3R_fixedAwayEquiv p w) = w.1 :=
    congrArg Subtype.val ((luoC3R_fixedAwayEquiv p).left_inv w)
  unfold luoC3R_oddOnly
  rw [← cycleType_ofSubtype (g := luoC3R_fixedAwayEquiv p w), hw]

theorem luoC3R_no_two_cycle {α : Type*} [Fintype α] [DecidableEq α]
    {w : Perm α} (hw : luoC3R_oddOnly w) {a : α} (ha : w a ≠ a) :
    w (w a) ≠ a := by
  intro hab
  have hc := isCycle_cycleOf w ha
  have hca : w.cycleOf a a ≠ a := by simpa using ha
  have hp : (w.cycleOf a)^2 = 1 := by
    rw [hc.pow_eq_one_iff' hca, cycleOf_pow_apply_self, pow_two, mul_apply]
    exact hab
  have hd : orderOf (w.cycleOf a) ∣ 2 := orderOf_dvd_of_pow_eq_one hp
  rw [hc.orderOf] at hd
  have he : (w.cycleOf a).support.card = 2 :=
    Nat.le_antisymm (Nat.le_of_dvd (by decide) hd) hc.two_le_card_support
  have hm : 2 ∈ w.cycleType := by
    rw [← he, cycleType_def]
    exact Multiset.mem_map.mpr ⟨w.cycleOf a, by
      simpa using cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr ha), rfl⟩
  exact (by decide : ¬ Odd (2:ℕ)) (hw 2 hm)

def luoC3R_eraseTwo {α : Type*} [DecidableEq α] (a : α) (w : Perm α) : Perm α :=
  swap (w a) (w (w a)) * (swap a (w a) * w)

theorem luoC3R_eraseTwo_fixes {α : Type*} [DecidableEq α]
    (a : α) (w : Perm α) (hab : w a ≠ a) (hac : w (w a) ≠ a) :
    luoC3R_fixAway (fun x => x ≠ a ∧ x ≠ w a) (luoC3R_eraseTwo a w) := by
  intro x hx
  have hbc : w (w a) ≠ w a := fun he => hab (w.injective he)
  have hxa : x = a ∨ x = w a := by by_contra! hn; exact hx hn
  rcases hxa with rfl | rfl
  · simp [luoC3R_eraseTwo, mul_apply, swap_apply_of_ne_of_ne, hab.symm, hac.symm]
  · simp only [luoC3R_eraseTwo, mul_apply]
    rw [swap_apply_of_ne_of_ne hac hbc, swap_apply_right]

def luoC3R_insertTwo {α : Type*} [DecidableEq α]
    (a b c : α) (w : Perm α) := swap a b * (swap b c * w)

theorem luoC3R_insertTwo_apply_a {α : Type*} [DecidableEq α] {a b c : α} {w : Perm α}
    (ha : w a = a) (hab : b ≠ a) (hac : c ≠ a) :
    luoC3R_insertTwo a b c w a = b := by
  simp [luoC3R_insertTwo, mul_apply, ha, swap_apply_of_ne_of_ne, hab.symm, hac.symm]

theorem luoC3R_insertTwo_apply_b {α : Type*} [DecidableEq α] {a b c : α} {w : Perm α}
    (hb : w b = b) (hac : c ≠ a) (hbc : c ≠ b) :
    luoC3R_insertTwo a b c w b = c := by
  simp [luoC3R_insertTwo, mul_apply, hb, swap_apply_of_ne_of_ne, hac, hbc]

theorem luoC3R_eraseTwo_insertTwo {α : Type*} [DecidableEq α] {a b c : α} {w : Perm α}
    (ha : w a = a) (hb : w b = b) (hab : b ≠ a) (hac : c ≠ a) (hbc : c ≠ b) :
    luoC3R_eraseTwo a (luoC3R_insertTwo a b c w) = w := by
  unfold luoC3R_eraseTwo
  rw [luoC3R_insertTwo_apply_a ha hab hac, luoC3R_insertTwo_apply_b hb hac hbc]
  simp [luoC3R_insertTwo, ← mul_assoc]

theorem luoC3R_insertTwo_eraseTwo {α : Type*} [DecidableEq α] {a : α} {w : Perm α} :
    luoC3R_insertTwo a (w a) (w (w a)) (luoC3R_eraseTwo a w) = w := by
  simp [luoC3R_eraseTwo, luoC3R_insertTwo, ← mul_assoc]





abbrev luoC3R_OddPerm (α : Type*) [Fintype α] [DecidableEq α] :=
  {w : Perm α // luoC3R_oddOnly w}

abbrev luoC3R_Rest (a : α) := {x : α // x ≠ a}
abbrev luoC3R_Rest2 (a b : α) := {x : α // x ≠ a ∧ x ≠ b}

noncomputable def luoC3R_fixedOddEquiv (a : α) :
    {w : luoC3R_OddPerm α // w.1 a = a} ≃ luoC3R_OddPerm (luoC3R_Rest a) where
  toFun w := by
    let b : {v : Perm α // luoC3R_fixAway (· ≠ a) v} :=
      ⟨w.1.1, fun x hx => (not_ne_iff.mp hx).symm ▸ w.2⟩
    exact ⟨luoC3R_fixedAwayEquiv _ b, (luoC3R_oddOnly_restrict _ b).mpr w.1.2⟩
  invFun v := by
    let b := (luoC3R_fixedAwayEquiv (· ≠ a)).symm v.1
    exact ⟨⟨b.1, (luoC3R_oddOnly_restrict _ b).mp (by simpa [b] using v.2)⟩, b.2 a (by simp)⟩
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    change (((luoC3R_fixedAwayEquiv (· ≠ a)).symm ((luoC3R_fixedAwayEquiv (· ≠ a)) _)).1) = w.1.1
    rw [Equiv.symm_apply_apply]
  right_inv v := by
    apply Subtype.ext
    change ((luoC3R_fixedAwayEquiv (· ≠ a)) ((luoC3R_fixedAwayEquiv (· ≠ a)).symm v.1)) = v.1
    exact Equiv.apply_symm_apply _ _

abbrev luoC3R_MovedData (a : α) :=
  Σ b : luoC3R_Rest a, luoC3R_Rest2 a b.val × luoC3R_OddPerm (luoC3R_Rest2 a b.val)

variable (delOdd : ∀ (w : Perm α) (a : α), w a ≠ a → w (w a) ≠ a →
    (luoC3R_oddOnly (luoC3R_eraseTwo a w) ↔ luoC3R_oddOnly w))

noncomputable def luoC3R_movedOddInsert (a : α) :
    luoC3R_MovedData a → {w : luoC3R_OddPerm α // w.1 a ≠ a} := by
  rintro ⟨b, c, v⟩
  let p (x : α) := x ≠ a ∧ x ≠ b.val
  let h := (luoC3R_fixedAwayEquiv p).symm v.1
  let w := luoC3R_insertTwo a b.val c.val h.1
  have hha : h.1 a = a := h.2 a (by simp [p])
  have hhb : h.1 b.val = b.val := h.2 _ (by simp [p])
  have hwa : w a = b.val := luoC3R_insertTwo_apply_a hha b.property c.property.1
  have hwb : w (w a) = c.val := by
    rw [hwa]
    exact luoC3R_insertTwo_apply_b hhb c.property.1 c.property.2
  have hne : w a ≠ a := hwa ▸ b.property
  have hne' : w (w a) ≠ a := hwb ▸ c.property.1
  have hodd : luoC3R_oddOnly h.1 := (luoC3R_oddOnly_restrict p h).mp (by simpa [h] using v.2)
  have he : luoC3R_eraseTwo a w = h.1 :=
    luoC3R_eraseTwo_insertTwo hha hhb b.property c.property.1 c.property.2
  exact ⟨⟨w, (delOdd _ _ hne hne').mp (he.symm ▸ hodd)⟩, hne⟩

theorem luoC3R_movedOddInsert_val (a : α) (b : luoC3R_Rest a) (c : luoC3R_Rest2 a b.1)
    (v : luoC3R_OddPerm (luoC3R_Rest2 a b.1)) :
    (luoC3R_movedOddInsert delOdd a ⟨b,c,v⟩).1.1 =
      luoC3R_insertTwo a b.1 c.1 ((luoC3R_fixedAwayEquiv (fun x => x ≠ a ∧ x ≠ b.1)).symm v.1).1 := rfl

theorem luoC3R_movedOddInsert_a (a : α) (b : luoC3R_Rest a) (c : luoC3R_Rest2 a b.1)
    (v : luoC3R_OddPerm (luoC3R_Rest2 a b.1)) :
    (luoC3R_movedOddInsert delOdd a ⟨b,c,v⟩).1.1 a = b.1 := by
  rw [luoC3R_movedOddInsert_val]
  apply luoC3R_insertTwo_apply_a
  · exact ((luoC3R_fixedAwayEquiv _).symm v.1).2 _ (by simp)
  · exact b.2
  · exact c.2.1

theorem luoC3R_movedOddInsert_b (a : α) (b : luoC3R_Rest a) (c : luoC3R_Rest2 a b.1)
    (v : luoC3R_OddPerm (luoC3R_Rest2 a b.1)) :
    (luoC3R_movedOddInsert delOdd a ⟨b,c,v⟩).1.1 b.1 = c.1 := by
  rw [luoC3R_movedOddInsert_val]
  apply luoC3R_insertTwo_apply_b
  · exact ((luoC3R_fixedAwayEquiv _).symm v.1).2 _ (by simp)
  · exact c.2.1
  · exact c.2.2

theorem luoC3R_movedOddInsert_erase (a : α) (b : luoC3R_Rest a) (c : luoC3R_Rest2 a b.1)
    (v : luoC3R_OddPerm (luoC3R_Rest2 a b.1)) :
    luoC3R_eraseTwo a (luoC3R_movedOddInsert delOdd a ⟨b,c,v⟩).1.1 =
      ((luoC3R_fixedAwayEquiv (fun x => x ≠ a ∧ x ≠ b.1)).symm v.1).1 := by
  rw [luoC3R_movedOddInsert_val]
  apply luoC3R_eraseTwo_insertTwo
  · exact ((luoC3R_fixedAwayEquiv _).symm v.1).2 _ (by simp)
  · exact ((luoC3R_fixedAwayEquiv _).symm v.1).2 _ (by simp)
  · exact b.2
  · exact c.2.1
  · exact c.2.2

noncomputable def luoC3R_movedOddEquiv (a : α) :
    luoC3R_MovedData a ≃ {w : luoC3R_OddPerm α // w.1 a ≠ a} := by
  apply Equiv.ofBijective (luoC3R_movedOddInsert delOdd a)
  constructor
  · rintro ⟨b,c,v⟩ ⟨b',c',v'⟩ h
    have hA : b = b' := by
      apply Subtype.ext
      simpa only [luoC3R_movedOddInsert_a] using congrArg (fun w => w.1.1 a) h
    subst b'
    have hB : c = c' := by
      apply Subtype.ext
      simpa only [luoC3R_movedOddInsert_b] using congrArg (fun w => w.1.1 b.1) h
    subst c'
    have hV : v = v' := by
      apply Subtype.ext
      apply (luoC3R_fixedAwayEquiv (fun x => x ≠ a ∧ x ≠ b.1)).symm.injective
      apply Subtype.ext
      simpa only [luoC3R_movedOddInsert_erase] using congrArg (fun w => luoC3R_eraseTwo a w.1.1) h
    subst v'
    rfl
  · intro z
    let w := z.1.1
    have haz : w a ≠ a := z.2
    have hcz : w (w a) ≠ a := luoC3R_no_two_cycle z.1.2 haz
    have hcb : w (w a) ≠ w a := fun h => haz (w.injective h)
    let b : luoC3R_Rest a := ⟨w a, haz⟩
    let c : luoC3R_Rest2 a b.1 := ⟨w (w a), hcz, hcb⟩
    let p (x : α) := x ≠ a ∧ x ≠ b.1
    let h : {u : Perm α // luoC3R_fixAway p u} := ⟨luoC3R_eraseTwo a w, luoC3R_eraseTwo_fixes a w haz hcz⟩
    let v : luoC3R_OddPerm (luoC3R_Rest2 a b.1) :=
      ⟨luoC3R_fixedAwayEquiv p h, (luoC3R_oddOnly_restrict p h).mpr ((delOdd w a haz hcz).mpr z.1.2)⟩
    refine ⟨⟨b,c,v⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    rw [luoC3R_movedOddInsert_val]
    change luoC3R_insertTwo a b.1 c.1 (((luoC3R_fixedAwayEquiv p).symm ((luoC3R_fixedAwayEquiv p) h)).1) = w
    rw [Equiv.symm_apply_apply]
    exact luoC3R_insertTwo_eraseTwo
theorem luoC3R_cycleType_reindex {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (w : Perm α) : (e.permCongr w).cycleType = w.cycleType := by
  let j : α ≃ {b : β // True} := e.trans (Equiv.subtypeUnivEquiv (fun _ => trivial)).symm
  have hj : w.extendDomain j = e.permCongr w := by
    ext x
    rw [extendDomain_apply_subtype _ _ (by trivial)]
    rfl
  rw [← hj, cycleType_extendDomain]

noncomputable def luoC3R_oddRelabel {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) : luoC3R_OddPerm α ≃ luoC3R_OddPerm β :=
  e.permCongr.subtypeEquiv fun w => by unfold luoC3R_oddOnly; rw [luoC3R_cycleType_reindex]

theorem luoC3R_rest_card (a : α) : Fintype.card (luoC3R_Rest a) = Fintype.card α - 1 := by
  rw [Fintype.card_subtype_compl (· = a), Fintype.card_subtype_eq]

def luoC3R_restRestEquiv (a : α) (b : luoC3R_Rest a) : luoC3R_Rest2 a b.1 ≃ luoC3R_Rest b where
  toFun x := ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
  invFun x := ⟨x.1.1, x.1.2, fun h => x.2 (Subtype.ext h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem luoC3R_rest2_card (a : α) (b : luoC3R_Rest a) :
    Fintype.card (luoC3R_Rest2 a b.1) = Fintype.card α - 2 := by
  rw [Fintype.card_congr (luoC3R_restRestEquiv a b), luoC3R_rest_card, luoC3R_rest_card]
  omega

noncomputable def luoC3R_oddNumber (n : ℕ) : ℕ := Nat.card (luoC3R_OddPerm (Fin n))

theorem luoC3R_oddNumber_via_card (n : ℕ) (h : Fintype.card α = n) :
    Nat.card (luoC3R_OddPerm α) = luoC3R_oddNumber n :=
  Nat.card_congr (luoC3R_oddRelabel (Fintype.equivFinOfCardEq h))

include delOdd in
theorem luoC3R_oddNumber_rec_of_delete (a : α) :
    luoC3R_oddNumber (Fintype.card α) =
      luoC3R_oddNumber (Fintype.card α - 1) +
        (Fintype.card α - 1) * (Fintype.card α - 2) * luoC3R_oddNumber (Fintype.card α - 2) := by
  classical
  rw [← luoC3R_oddNumber_via_card _ (rfl : Fintype.card α = _)]
  let e := (Equiv.sumCompl (fun w : luoC3R_OddPerm α => w.1 a = a)).symm
  have h := Nat.card_congr e
  rw [Nat.card_sum, Nat.card_congr (luoC3R_fixedOddEquiv a),
    ← Nat.card_congr (luoC3R_movedOddEquiv delOdd a), Nat.card_sigma] at h
  rw [h, luoC3R_oddNumber_via_card _ (luoC3R_rest_card a)]
  congr 1
  have hc (b : luoC3R_Rest a) : Nat.card (luoC3R_Rest2 a b.1 × luoC3R_OddPerm (luoC3R_Rest2 a b.1)) =
      (Fintype.card α - 2) * luoC3R_oddNumber (Fintype.card α - 2) := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := luoC3R_Rest2 a b.1), luoC3R_rest2_card,
      luoC3R_oddNumber_via_card _ (luoC3R_rest2_card a b)]
  simp_rw [hc]
  simp [mul_assoc]







open Equiv Equiv.Perm Audit.A5831


theorem luoC3T_typeTwo_iff {m : ℕ} (w : Perm (Fin m)) :
    luoType 2 w ↔ ∀ k ∈ w.cycleType, Odd k := by
  classical
  have hlen : (∀ k ∈ luoLengths w, Odd k) ↔ ∀ k ∈ w.cycleType, Odd k := by
    unfold luoLengths
    constructor
    · exact fun H k hk => H k (Multiset.mem_add.mpr (Or.inl hk))
    · intro H k hk
      rcases Multiset.mem_add.mp hk with hk | hk
      · exact H k hk
      · have he : k = 1 := (Multiset.mem_replicate.mp hk).2
        subst k
        decide
  simp only [luoType, OfNat.ofNat_ne_one, false_and, true_and, false_or,
    show (2:ℕ) ≠ 3 by decide, or_false, hlen]
  refine ⟨And.right, fun H => ⟨?_, H⟩⟩
  unfold luoEE
  have hz : w.cycleType.filter Even = 0 :=
    Multiset.filter_eq_nil.mpr fun k hk => Nat.not_even_iff_odd.mpr (H k hk)
  rw [hz, Multiset.card_zero]
  decide

theorem luoC3T_count_typeTwo (m : ℕ) :
    luoCount m 2 false = Fintype.card {w : Perm (Fin m) // ∀ k ∈ w.cycleType, Odd k} := by
  classical
  rw [Fintype.card_subtype]
  unfold luoCount
  congr 1
  ext w
  simp [luoC3T_typeTwo_iff]

theorem luoC3T_adjacent_odd_count (a : ℕ → ℕ) (hbase : a 1 = a 0)
    (hrec : ∀ m, a (m+2) = a (m+1) + (m+1)*m*a m) (n : ℕ) :
    a (2*n+1) = (2*n+1)*a (2*n) := by
  induction n with
  | zero => simpa using hbase
  | succ n ih =>
    have hEven : a (2*n+2) = (2*n+1) * a (2*n+1) := by
      rw [hrec (2*n), ih]
      ring
    have hNext : a (2*n+3) = (2*n+3)*a (2*n+2) := by
      have h := hrec (2*n+1)
      have H : a (2*n+3) = a (2*n+2) + (2*n+2)*(2*n+1)*a (2*n+1) := by
        simpa only [Nat.add_assoc] using h
      rw [H, hEven]
      ring
    convert hNext using 1

noncomputable def luoC3T_oddCount (m : ℕ) : ℕ := by
  classical
  exact Fintype.card {w : Perm (Fin m) // ∀ k ∈ w.cycleType, Odd k}

theorem luoC3T_oddCount_of_small (m : ℕ) (hm : m ≤ 1) : luoC3T_oddCount m = 1 := by
  classical
  have : Subsingleton (Fin m) := ⟨fun x y => Fin.ext (by omega)⟩
  unfold luoC3T_oddCount
  apply Fintype.card_eq_one_of_forall_eq (i := ⟨1, by simp⟩)
  intro w
  exact Subtype.ext (Subsingleton.elim _ _)

theorem luoC3T_typeTwo_of_rec
    (recurrence : ∀ m, luoC3T_oddCount (m+2) =
      luoC3T_oddCount (m+1) + (m+1)*m*luoC3T_oddCount m) :
    ∀ n : ℕ, 0 < n → luoCount (2*n+1) 2 false = (2*n+1)*luoCount (2*n) 2 false := by
  intro n _
  simp only [luoC3T_count_typeTwo]
  change luoC3T_oddCount (2*n+1) = (2*n+1)*luoC3T_oddCount (2*n)
  apply luoC3T_adjacent_odd_count _ _ recurrence
  rw [luoC3T_oddCount_of_small 1 (by decide), luoC3T_oddCount_of_small 0 (by decide)]



open Audit.A5831 Equiv Equiv.Perm

theorem c3_filter_odd {m : ℕ} (w : Perm (Fin m)) :
    (luoLengths w).filter Odd =
      w.cycleType.filter Odd + Multiset.replicate (m-w.support.card) 1 := by
  rw [luoLengths, Multiset.filter_add]
  congr 1
  apply Multiset.filter_eq_self.mpr
  intro a ha
  rw [Multiset.eq_of_mem_replicate ha]
  decide

theorem c3_type1_iff {m : ℕ} (w : Perm (Fin m)) :
    luoType 1 w ↔ luoEE w ∧ w.cycleType.filter Odd = 0 ∧ m-w.support.card = m%2 := by
  unfold luoType
  simp only [show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 3 by decide, false_and, or_false, true_and]
  rw [c3_filter_odd]
  constructor
  · rintro ⟨hE,h⟩
    have hnot : 1 ∉ w.cycleType.filter Odd := by
      intro he
      have := two_le_of_mem_cycleType (Multiset.mem_filter.mp he).1
      omega
    have he := congrArg (Multiset.count 1) h
    simp [Multiset.count_eq_zero.mpr hnot] at he
    rw [he] at h
    exact ⟨hE, add_right_cancel (h.trans (zero_add _).symm), he⟩
  · rintro ⟨he,ho,hc⟩
    simp [he,ho,hc]

noncomputable def c3_extend {n : ℕ} (p : Fin (2*n+1)) (u : Perm (Fin (2*n))) :
    Perm (Fin (2*n+1)) :=
  u.extendDomain (finSuccAboveEquiv p)

theorem c3_extend_type1 {n : ℕ} (p : Fin (2*n+1)) (u : Perm (Fin (2*n))) :
    luoType 1 (c3_extend p u) ↔ luoType 1 u := by
  rw [c3_type1_iff, c3_type1_iff]
  simp only [c3_extend, luoEE, cycleType_extendDomain, card_support_extend_domain]
  have hc : u.support.card ≤ 2*n := by simpa using u.support.card_le_univ
  have h : 2*n+1-u.support.card = (2*n+1)%2 ↔ 2*n-u.support.card = (2*n)%2 := by omega
  rw [h]

theorem c3_extend_fixed {n : ℕ} (p : Fin (2*n+1)) (u : Perm (Fin (2*n))) :
    c3_extend p u p = p :=
  extendDomain_apply_not_subtype _ _ (not_not_intro rfl)

theorem c3_extend_surj_aux {n : ℕ} (w : Perm (Fin (2*n+1))) (p : Fin (2*n+1)) (hp : w p = p) :
    ∃ u : Perm (Fin (2*n)), c3_extend p u = w := by
  have h (x : Fin (2*n+1)) : w x ≠ p ↔ x ≠ p := by
    exact not_congr (show w x = p ↔ x = p from ⟨fun hh => w.injective (hh.trans hp.symm), fun hh => hh ▸ hp⟩)
  let e := finSuccAboveEquiv p
  let r := w.subtypePerm (p := fun x => x ≠ p) h
  refine ⟨e.symm.permCongr r, ?_⟩
  apply Equiv.ext
  intro x
  by_cases hx : x ≠ p
  · rw [c3_extend, extendDomain_apply_subtype _ _ (p := fun x => x ≠ p) hx]
    change (e ((e.symm.permCongr r) (e.symm ⟨x,hx⟩))).1 = w x
    simp [Equiv.permCongr_apply, r]
  · push_neg at hx
    subst x
    rw [c3_extend_fixed, hp]

theorem c3_unique_fixed {n : ℕ} (w : Perm (Fin (2*n+1))) (h : luoType 1 w) :
    ∃ p, w p = p ∧ ∀ x, w x = x → x = p := by
  classical
  have hc := ((c3_type1_iff w).mp h).2.2
  have hh : w.supportᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hh
  have hp' : p ∈ w.supportᶜ := by rw [hp]; simp
  refine ⟨p, notMem_support.mp (Finset.mem_compl.mp hp'), fun x hx => ?_⟩
  have h' := Finset.mem_compl.mpr (notMem_support.mpr hx)
  rwa [hp, Finset.mem_singleton] at h'

noncomputable def c3_type1_equiv (n : ℕ) :
    (Fin (2*n+1) × {u : Perm (Fin (2*n)) // luoType 1 u}) ≃
      {w : Perm (Fin (2*n+1)) // luoType 1 w} := by
  classical
  let f (x : Fin (2*n+1) × {u : Perm (Fin (2*n)) // luoType 1 u}) :
      {w : Perm (Fin (2*n+1)) // luoType 1 w} :=
    ⟨c3_extend x.1 x.2.1, (c3_extend_type1 x.1 x.2.1).mpr x.2.2⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨p,u⟩ ⟨q,v⟩ h
    have he : c3_extend p u.1 = c3_extend q v.1 := congrArg Subtype.val h
    obtain ⟨r,hr,hu⟩ := c3_unique_fixed _ (f (p,u)).2
    have hp := hu p (c3_extend_fixed p u.1)
    have hq := hu q (show c3_extend p u.1 q = q by rw [he]; exact c3_extend_fixed q v.1)
    have hpq := hp.trans hq.symm
    cases hpq
    have huv : u.1 = v.1 := extendDomainHom_injective (finSuccAboveEquiv p) he
    exact Prod.ext rfl (Subtype.ext huv)
  · intro w
    obtain ⟨p,hp,_⟩ := c3_unique_fixed _ w.2
    obtain ⟨u,hu⟩ := c3_extend_surj_aux w.1 p hp
    exact ⟨(p,⟨u,(c3_extend_type1 p u).mp (hu ▸ w.2)⟩), Subtype.ext hu⟩

theorem c3_count_type1 (m : ℕ) :
    luoCount m 1 false = Nat.card {u : Perm (Fin m) // luoType 1 u} := by
  classical
  rw [Nat.card_eq_fintype_card]
  unfold luoCount
  symm
  apply Fintype.card_of_subtype
  simp

theorem c3_type1_ratio (n : ℕ) (_ : 0 < n) :
    luoCount (2*n+1) 1 false = (2*n+1) * luoCount (2*n) 1 false := by
  rw [c3_count_type1, c3_count_type1, ← Nat.card_congr (c3_type1_equiv n),
    Nat.card_prod, Nat.card_fin]


open Equiv Equiv.Perm

theorem c3_even_cycle_sign_aux (s : Multiset ℕ) :
    (s.map fun m => -(-1 : ℤˣ) ^ m).prod = (-1 : ℤˣ) ^ (s.filter Even).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rcases Nat.even_or_odd a with h | h
    · simp [h, h.neg_one_pow, ih, pow_succ, mul_comm]
    · simp [Nat.not_even_iff_odd.mpr h, h.neg_one_pow, ih]

theorem c3_even_cycle_sign {n : ℕ} (w : Perm (Fin n)) :
    sign w = (-1 : ℤˣ) ^ (w.cycleType.filter Even).card := by
  rw [sign_of_cycleType', c3_even_cycle_sign_aux]

theorem c3_proven_claim_2 : claim_2 := by
  intro n _ w hw
  obtain ⟨u, rfl⟩ := hw
  have hs : sign (u ^ 2) = 1 := by
    rw [map_pow, c3_even_cycle_sign, ← pow_mul, mul_comm, pow_mul]
    simp
  rw [c3_even_cycle_sign] at hs
  by_contra hn
  rw [(Nat.not_even_iff_odd.mp hn).neg_one_pow] at hs
  exact absurd hs (by decide)

theorem c3_luo_flip {n : ℕ} (τ : Perm (Fin n)) (ht : sign τ = -1) (w : Perm (Fin n)) :
    luoEE (τ * w) ↔ ¬ luoEE w := by
  have h := map_mul sign τ w
  rw [ht, c3_even_cycle_sign, c3_even_cycle_sign] at h
  unfold luoEE
  rcases Nat.even_or_odd ((τ * w).cycleType.filter Even).card with a | a <;>
    rcases Nat.even_or_odd (w.cycleType.filter Even).card with b | b
  · rw [a.neg_one_pow, b.neg_one_pow, mul_one] at h
    exact absurd h (by decide)
  · exact iff_of_true a (Nat.not_even_iff_odd.mpr b)
  · exact iff_of_false (Nat.not_even_iff_odd.mpr a) (not_not.mpr b)
  · rw [a.neg_one_pow, b.neg_one_pow, neg_mul_neg, one_mul] at h
    exact absurd h (by decide)

theorem c3_proven_claim_5 : claim_5 := by
  classical
  intro n hn
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, hn⟩
  have hab : a ≠ b := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  let τ := Equiv.swap a b
  have ht : sign τ = -1 := sign_swap hab
  have hi : ∀ w : Perm (Fin n), τ * (τ * w) = w := by
    intro w
    simp [← mul_assoc, τ]
  unfold luoE luoO
  apply Finset.card_bij' (fun w _ => τ * w) (fun w _ => τ * w)
  · intro w hw
    have hE : luoEE w := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_even_iff_odd.mp
      (fun h => (c3_luo_flip τ ht w).mp h hE)⟩
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (c3_luo_flip τ ht w).mpr
      (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hw).2)⟩
  · exact fun w _ => hi w
  · exact fun w _ => hi w

theorem c3_luo_twice (n : ℕ) (hn : 1 < n) : 2 * luoE n = n.factorial := by
  classical
  rw [two_mul, show luoE n + luoE n = luoE n + luoO n from
    congrArg (luoE n + ·) (c3_proven_claim_5 n hn)]
  unfold luoE luoO
  let S := (Finset.univ : Finset (Perm (Fin n)))
  have eq : (S.filter fun w => Odd (w.cycleType.filter Even).card) =
      (S.filter fun w => ¬ luoEE w) := by
    ext w
    simp [luoEE, Nat.not_even_iff_odd]
  change (S.filter luoEE).card + (S.filter fun w => Odd (w.cycleType.filter Even).card).card = _
  rw [eq, Finset.card_filter_add_card_filter_not]
  simp [S, Fintype.card_perm]

theorem c3_proven_claim_6 : claim_6 := by
  intro n hn
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [c3_luo_twice _ (by omega), mul_left_comm, c3_luo_twice _ (by omega), Nat.factorial_succ]


open Equiv Equiv.Perm
open Audit.A5831

theorem luoLengths_sum {m : ℕ} (w : Perm (Fin m)) :
    (luoLengths w).sum = m := by
  rw [luoLengths, Multiset.sum_add, sum_cycleType, Multiset.sum_replicate, smul_eq_mul, mul_one]
  exact Nat.add_sub_of_le (by simpa using w.support.card_le_univ)

theorem luo_type_exclusive {m : ℕ} (hm : 1 < m) (w : Perm (Fin m))
    (h1 : (luoLengths w).filter Odd = Multiset.replicate (m%2) 1)
    (h2 : ∀ x ∈ luoLengths w, Odd x) : False := by
  rw [Multiset.filter_eq_self.mpr h2] at h1
  have hs := luoLengths_sum w
  rw [h1, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
  omega

theorem luoType_count_sum (m : ℕ) (hm : 1 < m) :
    luoCount m 1 false + luoCount m 2 false + luoCount m 3 false = luoE m := by
  classical
  let U : Finset (Perm (Fin m)) := Finset.univ.filter luoEE
  let P (w : Perm (Fin m)) := (luoLengths w).filter Odd = Multiset.replicate (m%2) 1
  let Q (w : Perm (Fin m)) := ∀ x ∈ luoLengths w, Odd x
  have e1 : (Finset.univ.filter fun w : Perm (Fin m) => luoType 1 w ∧
      (false = true → ∃ u : Perm (Fin m), u^2 = w)) = U.filter P := by
    ext w
    simp [U, P, luoType]
  have e2 : (Finset.univ.filter fun w : Perm (Fin m) => luoType 2 w ∧
      (false = true → ∃ u : Perm (Fin m), u^2 = w)) = (U.filter fun w => ¬ P w).filter Q := by
    ext w
    simp [U, luoType]
    change (luoEE w ∧ Q w) ↔ ((luoEE w ∧ ¬ P w) ∧ Q w)
    exact ⟨fun h => ⟨⟨h.1, fun hp => luo_type_exclusive hm w hp h.2⟩, h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  have e3 : (Finset.univ.filter fun w : Perm (Fin m) => luoType 3 w ∧
      (false = true → ∃ u : Perm (Fin m), u^2 = w)) =
      (U.filter fun w => ¬ P w).filter fun w => ¬ Q w := by
    ext w
    simp [U, P, Q, luoType, and_assoc]
  unfold luoCount luoE
  rw [e1,e2,e3,add_assoc, Finset.card_filter_add_card_filter_not, Finset.card_filter_add_card_filter_not]

theorem luo_claim3_reduce (h6 : claim_6)
    (h1 : ∀ n : ℕ, 0 < n → luoCount (2*n+1) 1 false = (2*n+1) * luoCount (2*n) 1 false)
    (h2 : ∀ n : ℕ, 0 < n → luoCount (2*n+1) 2 false = (2*n+1) * luoCount (2*n) 2 false) : claim_3 := by
  intro n i hn hi hi'
  have hh : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hh with rfl | rfl | rfl
  · exact h1 n hn
  · exact h2 n hn
  · have ha := luoType_count_sum (2*n+1) (by omega)
    have hb := luoType_count_sum (2*n) (by omega)
    rw [h6 n hn, ← hb, Nat.mul_add, Nat.mul_add] at ha
    rw [h1 n hn, h2 n hn] at ha
    omega


theorem c3_of_type2
    (h2 : ∀ n : ℕ, 0 < n → luoCount (2*n+1) 2 false = (2*n+1) * luoCount (2*n) 2 false) :
    claim_3 :=
  luo_claim3_reduce c3_proven_claim_6 c3_type1_ratio h2



open Equiv Equiv.Perm Audit.A5831

theorem c3_odd_number_same (m : ℕ) :
    luoC3T_oddCount m = luoC3R_oddNumber m := by
  classical
  unfold luoC3T_oddCount luoC3R_oddNumber
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_congr (Equiv.refl _)

theorem c3_odd_recurrence (m : ℕ) :
    luoC3T_oddCount (m+2) =
      luoC3T_oddCount (m+1) + (m+1)*m*luoC3T_oddCount m := by
  simp only [c3_odd_number_same]
  have h := luoC3R_oddNumber_rec_of_delete
    (α := Fin (m+2)) (fun f x hx hxx => luoC3D_odd_del_two f x hx hxx) (0 : Fin (m+2))
  simpa only [Fintype.card_fin, show m+2-1 = m+1 by omega,
    show m+2-2 = m by omega] using h

open Equiv Equiv.Perm Audit.A5831

def c4Sq {α : Type} (w : Perm α) : Prop := ∃ r : Perm α, r^2 = w

theorem c4_extend_square {n : ℕ} (p : Fin (2*n+1)) (u : Perm (Fin (2*n)))
    (hu : luoType 1 u) : c4Sq (c3_extend p u) ↔ c4Sq u := by
  let e := finSuccAboveEquiv p
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨q,_,hq⟩ := c3_unique_fixed _ ((c3_extend_type1 p u).mpr hu)
    have hqp := hq p (c3_extend_fixed p u)
    have hcom : Commute (r^2) r := (Commute.refl r).pow_left 2
    have hrp : c3_extend p u (r p) = r p := by
      rw [← hr, ← mul_apply, hcom.eq, mul_apply, hr, c3_extend_fixed]
    have hp : r p = p := (hq (r p) hrp).trans hqp.symm
    obtain ⟨s,hs⟩ := c3_extend_surj_aux r p hp
    refine ⟨s, extendDomainHom_injective e ?_⟩
    change (extendDomainHom e) (s^2) = c3_extend p u
    rw [map_pow]
    exact (congrArg (fun v : Perm (Fin (2*n+1)) => v^2) hs).trans hr
  · rintro ⟨s,rfl⟩
    exact ⟨c3_extend p s, (map_pow (extendDomainHom e) s 2).symm⟩

theorem c4_card (m i : ℕ) :
    luoCount m i true = Nat.card { w : Perm (Fin m) // luoType i w ∧ c4Sq w } := by
  classical
  rw [Nat.card_eq_fintype_card]
  unfold luoCount
  symm
  apply Fintype.card_of_subtype
  simp [c4Sq]

theorem c4_type1 (n : ℕ) (_ : 0 < n) :
    luoCount (2*n+1) 1 true = (2*n+1)*luoCount (2*n) 1 true := by
  let E := c3_type1_equiv n
  let F : { z : Fin (2*n+1) × {u : Perm (Fin (2*n)) // luoType 1 u} // c4Sq z.2.1 } ≃
      { w : {w : Perm (Fin (2*n+1)) // luoType 1 w} // c4Sq w.1 } :=
    E.subtypeEquiv fun z => (c4_extend_square z.1 z.2.1 z.2.2).symm
  let L : { z : Fin (2*n+1) × {u : Perm (Fin (2*n)) // luoType 1 u} // c4Sq z.2.1 } ≃
      Fin (2*n+1) × {u : Perm (Fin (2*n)) // luoType 1 u ∧ c4Sq u} :=
    { toFun := fun z => (z.1.1, ⟨z.1.2.1, z.1.2.2, z.2⟩)
      invFun := fun z => ⟨(z.1, ⟨z.2.1, z.2.2.1⟩), z.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let R : { w : {w : Perm (Fin (2*n+1)) // luoType 1 w} // c4Sq w.1 } ≃
      { w : Perm (Fin (2*n+1)) // luoType 1 w ∧ c4Sq w } :=
    { toFun := fun w => ⟨w.1.1,w.1.2,w.2⟩
      invFun := fun w => ⟨⟨w.1,w.2.1⟩,w.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [c4_card, c4_card, ← Nat.card_congr (L.symm.trans (F.trans R)), Nat.card_prod, Nat.card_fin]

theorem c4_odd_lcm (s : Multiset ℕ) (h : ∀ k ∈ s, Odd k) : Odd s.lcm := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Nat.not_even_iff_odd.symm, even_iff_two_dvd, Multiset.lcm_cons]
    change ¬ (2 ∣ Nat.lcm a s.lcm)
    rw [Nat.prime_two.dvd_lcm, not_or]
    exact ⟨fun hd => Nat.not_even_iff_odd.mpr (h _ (Multiset.mem_cons_self _ _))
        (even_iff_two_dvd.mpr hd),
      fun hd => Nat.not_even_iff_odd.mpr (ih fun k hk => h _ (Multiset.mem_cons_of_mem hk))
        (even_iff_two_dvd.mpr hd)⟩

theorem c4_odd_square {α : Type} [Fintype α] [DecidableEq α] (w : Perm α)
    (h : ∀ k ∈ w.cycleType, Odd k) : c4Sq w := by
  have hp : Odd (orderOf w) := by
    rw [← lcm_cycleType]
    exact c4_odd_lcm _ h
  obtain ⟨j,hj⟩ := hp
  refine ⟨w ^ (j+1), ?_⟩
  rw [← pow_mul, show (j+1)*2 = orderOf w + 1 by omega, pow_add, pow_orderOf_eq_one, one_mul, pow_one]

theorem c4_type2_counts (m : ℕ) : luoCount m 2 true = luoCount m 2 false := by
  classical
  unfold luoCount
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true,
    false_implies, and_true]
  exact ⟨And.left, fun h => ⟨h, fun _ =>
    c4_odd_square w ((luoC3T_typeTwo_iff w).mp h)⟩⟩

theorem c4_type2 (n : ℕ) (hn : 0 < n) :
    luoCount (2*n+1) 2 true = (2*n+1)*luoCount (2*n) 2 true := by
  rw [c4_type2_counts, c4_type2_counts]
  exact luoC3T_typeTwo_of_rec c3_odd_recurrence n hn



open scoped BigOperators
open Equiv Equiv.Perm Audit.A5831

theorem luoC4_conv_ratio (S E O : ℕ → ℕ)
    (hconv : ∀ m, S m = ∑ e ∈ Finset.range (m+1), m.choose e * E e * O (m-e))
    (heven : ∀ e, Odd e → E e = 0)
    (hodd : ∀ j, O (2*j+1) = (2*j+1) * O (2*j)) (n : ℕ) :
    S (2*n+1) = (2*n+1)*S (2*n) := by
  rw [hconv (2*n+1), hconv (2*n), Finset.sum_range_succ,
    heven (2*n+1) (by exact ⟨n, by omega⟩), mul_zero, zero_mul, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hel : e ≤ 2*n := by have := Finset.mem_range.mp he; omega
  rcases Nat.even_or_odd e with ⟨k,hk⟩ | hk
  · have h0 : 2*n-e = 2*(n-k) := by omega
    have h1 : 2*n+1-e = 2*(n-k)+1 := by omega
    have ho : O (2*n+1-e) = (2*n+1-e) * O (2*n-e) := by
      rw [h0,h1,hodd]
    rw [ho]
    calc
      (2*n+1).choose e * E e * ((2*n+1-e) * O (2*n-e)) =
        ((2*n+1).choose e * (2*n+1-e)) * (E e * O (2*n-e)) := by ring
      _ = (2*n+1) * ((2*n).choose e * E e * O (2*n-e)) := by
        rw [← Nat.choose_mul_succ_eq]
        ring
  · rw [heven e hk]
    simp

theorem luoC4_partition (m : ℕ) (hm : 1 < m)
    (hex : ∀ w : Perm (Fin m),
      (luoLengths w).filter Odd = Multiset.replicate (m%2) 1 →
      (∀ x ∈ luoLengths w, Odd x) → False)
    (hee : ∀ w : Perm (Fin m), (∃ u : Perm (Fin m), u^2 = w) → luoEE w) :
    luoCount m 1 true + luoCount m 2 true + luoCount m 3 true =
      Nat.card {w : Perm (Fin m) // ∃ u : Perm (Fin m), u^2 = w} := by
  classical
  let U : Finset (Perm (Fin m)) := Finset.univ.filter fun w => ∃ u : Perm (Fin m), u^2 = w
  let P (w : Perm (Fin m)) := (luoLengths w).filter Odd = Multiset.replicate (m%2) 1
  let Q (w : Perm (Fin m)) := ∀ x ∈ luoLengths w, Odd x
  have H₁ : (Finset.univ.filter fun w : Perm (Fin m) =>
      luoType 1 w ∧ (true = true → ∃ u : Perm (Fin m), u^2 = w)) = U.filter P := by
    ext w
    simp [U, P, luoType]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hee w h.1,h.2⟩,h.1⟩⟩
  have H₂ : (Finset.univ.filter fun w : Perm (Fin m) =>
      luoType 2 w ∧ (true = true → ∃ u : Perm (Fin m), u^2 = w)) =
      (U.filter fun w => ¬ P w).filter Q := by
    ext w
    simp [U, luoType]
    change ((luoEE w ∧ Q w) ∧ _) ↔ ((_ ∧ ¬ P w) ∧ Q w)
    exact ⟨fun h => ⟨⟨h.2, fun hp => hex w hp h.1.2⟩,h.1.2⟩,
      fun h => ⟨⟨hee w h.1.1,h.2⟩,h.1.1⟩⟩
  have H₃ : (Finset.univ.filter fun w : Perm (Fin m) =>
      luoType 3 w ∧ (true = true → ∃ u : Perm (Fin m), u^2 = w)) =
      (U.filter fun w => ¬ P w).filter fun w => ¬ Q w := by
    ext w
    simp [U, luoType]
    have hQ : (∃ x ∈ luoLengths w, Even x) ↔ ¬ Q w := by
      simp [Q]
    rw [hQ]
    change ((luoEE w ∧ ¬ P w ∧ ¬ Q w) ∧ _) ↔ ((_ ∧ ¬ P w) ∧ ¬ Q w)
    exact ⟨fun h => ⟨⟨h.2,h.1.2.1⟩,h.1.2.2⟩,
      fun h => ⟨⟨hee w h.1.1,h.1.2,h.2⟩,h.1.1⟩⟩
  unfold luoCount
  rw [H₁,H₂,H₃,add_assoc, Finset.card_filter_add_card_filter_not,
    Finset.card_filter_add_card_filter_not, Nat.card_eq_fintype_card]
  symm
  apply Fintype.card_of_subtype
  simp [U]

theorem luoC4_reduce (S : ℕ → ℕ)
    (hpart : ∀ m, 1 < m → luoCount m 1 true + luoCount m 2 true + luoCount m 3 true = S m)
    (hS : ∀ n, S (2*n+1) = (2*n+1)*S (2*n))
    (h1 : ∀ n : ℕ, 0 < n → luoCount (2*n+1) 1 true = (2*n+1) * luoCount (2*n) 1 true)
    (h2 : ∀ n : ℕ, 0 < n → luoCount (2*n+1) 2 true = (2*n+1) * luoCount (2*n) 2 true) :
    claim_4 := by
  intro n i hn hi hi'
  have hh : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hh with rfl | rfl | rfl
  · exact h1 n hn
  · exact h2 n hn
  · have ha := hpart (2*n+1) (by omega)
    have hb := hpart (2*n) (by omega)
    rw [hS n, ← hb, Nat.mul_add, Nat.mul_add] at ha
    rw [h1 n hn, h2 n hn] at ha
    omega

open scoped BigOperators
open Equiv Equiv.Perm Audit.A5831

theorem luoC4_from_conv
    (E : ℕ → ℕ)
    (hconv : ∀ m,
      Nat.card {w : Perm (Fin m) // ∃ u : Perm (Fin m), u^2 = w} =
        ∑ e ∈ Finset.range (m+1), m.choose e * E e * luoC3T_oddCount (m-e))
    (heven : ∀ e, Odd e → E e = 0) : claim_4 := by
  apply luoC4_reduce (fun m => Nat.card {w : Perm (Fin m) // ∃ u : Perm (Fin m), u^2 = w})
  · intro m hm
    exact luoC4_partition m hm (luo_type_exclusive hm) (c3_proven_claim_2 m (by omega))
  · apply luoC4_conv_ratio _ E _ hconv heven
    exact luoC3T_adjacent_odd_count _
      (by rw [luoC3T_oddCount_of_small 1 (by decide), luoC3T_oddCount_of_small 0 (by decide)])
      c3_odd_recurrence
  · exact c4_type1
  · exact c4_type2


open Equiv Equiv.Perm Function

theorem luo_per_conj {α β : Type} (e : α ≃ β) (p : Perm α) (q : Perm β)
    (h : ∀ a, e (p a) = q (e a)) (a : α) :
    minimalPeriod p a = minimalPeriod q (e a) := by
  have hpow : ∀ n a, e ((p ^ n) a) = (q ^ n) (e a) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro a; simp [pow_succ', mul_apply, h, ih]
  have hper : ∀ n, IsPeriodicPt p n a ↔ IsPeriodicPt q n (e a) := by
    intro n
    unfold IsPeriodicPt IsFixedPt
    rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow, ← hpow]
    exact e.injective.eq_iff.symm
  exact Nat.dvd_antisymm ((hper _).mpr (isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd
    ((hper _).mp (isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd

theorem luo_period_in_lengths {α : Type} [Fintype α] [DecidableEq α]
    (p : Perm α) (x : α) :
    minimalPeriod p x ∈ p.partition.parts := by
  classical
  rw [parts_partition]
  by_cases hx : p x = x
  · have hl := minimalPeriod_eq_one_iff_isFixedPt.mpr (show IsFixedPt p x from hx)
    rw [hl]
    apply Multiset.mem_add.mpr ∘ Or.inr
    apply Multiset.mem_replicate.mpr
    have hlt : p.support.card < (Finset.univ : Finset α).card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
      intro h
      exact (notMem_support.mpr hx) (show x ∈ p.support by rw [h]; exact Finset.mem_univ x)
    exact ⟨by simpa using Nat.sub_ne_zero_of_lt (show p.support.card < Fintype.card α by simpa using hlt), rfl⟩
  · apply Multiset.mem_add.mpr ∘ Or.inl
    have hc := isCycle_cycleOf p hx
    have hpx (n : ℕ) : IsPeriodicPt p n x ↔ (p.cycleOf x)^n = 1 := by
      unfold IsPeriodicPt IsFixedPt
      rw [← Equiv.Perm.coe_pow, ← cycleOf_pow_apply_self,
        ← hc.pow_eq_one_iff' (by simpa using hx)]
    have he : minimalPeriod p x = orderOf (p.cycleOf x) := Nat.dvd_antisymm
      ((hpx _).mpr (pow_orderOf_eq_one _)).minimalPeriod_dvd
      (orderOf_dvd_of_pow_eq_one ((hpx _).mp (isPeriodicPt_minimalPeriod _ _)))
    rw [he, hc.orderOf, cycleType_def]
    exact Multiset.mem_map.mpr ⟨p.cycleOf x, by simpa using cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hx), rfl⟩

theorem luo_isPeriodic_cycleOf {α : Type} [Fintype α] [DecidableEq α]
    (p : Perm α) (x : α) (hx : p x ≠ x) :
    minimalPeriod p x = (p.cycleOf x).support.card := by
  classical
  have hc := isCycle_cycleOf p hx
  have hpx (n : ℕ) : IsPeriodicPt p n x ↔ (p.cycleOf x)^n = 1 := by
    unfold IsPeriodicPt IsFixedPt
    rw [← Equiv.Perm.coe_pow, ← cycleOf_pow_apply_self,
      ← hc.pow_eq_one_iff' (by simpa using hx)]
  rw [← hc.orderOf]
  exact Nat.dvd_antisymm ((hpx _).mpr (pow_orderOf_eq_one _)).minimalPeriod_dvd
    (orderOf_dvd_of_pow_eq_one ((hpx _).mp (isPeriodicPt_minimalPeriod _ _)))

theorem luo_lengths_period_iff {α : Type} [Fintype α] [DecidableEq α]
    (p : Perm α) (d : ℕ) :
    d ∈ p.partition.parts ↔ ∃ x, minimalPeriod p x = d := by
  classical
  constructor
  · intro hd
    rw [parts_partition] at hd
    rcases Multiset.mem_add.mp hd with h | h
    · rw [cycleType_def] at h
      obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp h
      have hc' : c ∈ p.cycleFactorsFinset := by simpa using hc
      obtain ⟨x,hx⟩ := (mem_cycleFactorsFinset_iff.mp hc').1.nonempty_support
      have hh := (eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc' x).mpr hx
      have hp : p x ≠ x := by
        have : x ∈ p.support := cycleOf_mem_cycleFactorsFinset_iff.mp (hh ▸ hc')
        exact mem_support.mp this
      exact ⟨x, by rw [luo_isPeriodic_cycleOf p x hp, ← hh]; rfl⟩
    · obtain ⟨hn,rfl⟩ := Multiset.mem_replicate.mp h
      have hsp : p.support.card < Fintype.card α := by omega
      obtain ⟨x,hx⟩ : ∃ x, x ∉ p.support := by
        by_contra! hh
        have hE : p.support = Finset.univ := Finset.eq_univ_of_forall hh
        simp [hE] at hsp
      exact ⟨x, minimalPeriod_eq_one_iff_isFixedPt.mpr (notMem_support.mp hx)⟩
  · rintro ⟨x,rfl⟩
    exact luo_period_in_lengths p x


open Equiv Equiv.Perm Function

def luoJoin {α : Type} (p : α → Prop) [DecidablePred p]
    (u : Perm (Subtype p)) (v : Perm {x // ¬ p x}) :
    {w : Perm α // ∀ x, p (w x) ↔ p x} :=
  ⟨ofSubtype u * ofSubtype v, fun x => by
    rw [mul_apply, ofSubtype_apply_mem_iff_mem u]
    exact not_iff_not.mp (ofSubtype_apply_mem_iff_mem v x)⟩

theorem luoJoin_mem {α : Type} {p : α → Prop} [DecidablePred p]
    (u : Perm (Subtype p)) (v : Perm {x // ¬ p x}) (x : Subtype p) :
    (luoJoin p u v).1 x = (u x : α) := by
  change (ofSubtype u * ofSubtype v) x = _
  rw [mul_apply, ofSubtype_apply_of_not_mem v (not_not_intro x.2),
    ofSubtype_apply_coe]

theorem luoJoin_notMem {α : Type} {p : α → Prop} [DecidablePred p]
    (u : Perm (Subtype p)) (v : Perm {x // ¬ p x}) (x : {x // ¬ p x}) :
    (luoJoin p u v).1 x = (v x : α) := by
  change (ofSubtype u * ofSubtype v) x = _
  rw [mul_apply, ofSubtype_apply_coe, ofSubtype_apply_of_not_mem u (v x).2]

def luoSplit {α : Type} (p : α → Prop) [DecidablePred p] :
    {w : Perm α // ∀ x, p (w x) ↔ p x} ≃
      (Perm (Subtype p) × Perm {x // ¬ p x}) where
  toFun w :=
    (w.1.subtypePerm w.2, w.1.subtypePerm fun x => not_congr (w.2 x))
  invFun uv := luoJoin p uv.1 uv.2
  left_inv w := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases hx : p x
    · exact luoJoin_mem _ _ ⟨x, hx⟩
    · exact luoJoin_notMem _ _ ⟨x, hx⟩
  right_inv uv := by
    apply Prod.ext
    · apply Equiv.ext
      intro x
      apply Subtype.ext
      exact luoJoin_mem uv.1 uv.2 x
    · apply Equiv.ext
      intro x
      apply Subtype.ext
      exact luoJoin_notMem uv.1 uv.2 x

theorem luo_period_semiconj {α β : Type} (e : α → β)
    (hi : Function.Injective e) (p : Perm α) (q : Perm β)
    (h : ∀ a, e (p a) = q (e a)) (a : α) :
    minimalPeriod p a = minimalPeriod q (e a) := by
  have hpow : ∀ n a, e ((p ^ n) a) = (q ^ n) (e a) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro a; simp [pow_succ', mul_apply, h, ih]
  have hper : ∀ n, IsPeriodicPt p n a ↔ IsPeriodicPt q n (e a) := by
    intro n
    unfold IsPeriodicPt IsFixedPt
    rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow, ← hpow]
    exact hi.eq_iff.symm
  exact Nat.dvd_antisymm ((hper _).mpr (isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd
    ((hper _).mp (isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd

theorem luo_period_restrict {α : Type} {p : α → Prop} (w : Perm α)
    (hw : ∀ x, p (w x) ↔ p x) (x : Subtype p) :
    minimalPeriod (w.subtypePerm hw) x = minimalPeriod w x.1 :=
  luo_period_semiconj Subtype.val Subtype.val_injective _ _ (fun _ => rfl) x

theorem luo_period_join_mem {α : Type} {p : α → Prop} [DecidablePred p]
    (u : Perm (Subtype p)) (v : Perm {x // ¬p x}) (x : Subtype p) :
    minimalPeriod u x = minimalPeriod (luoJoin p u v).1 x.1 :=
  luo_period_semiconj Subtype.val Subtype.val_injective _ _ (fun a => (luoJoin_mem u v a).symm) x

theorem luo_period_join_notMem {α : Type} {p : α → Prop} [DecidablePred p]
    (u : Perm (Subtype p)) (v : Perm {x // ¬p x}) (x : {x // ¬p x}) :
    minimalPeriod v x = minimalPeriod (luoJoin p u v).1 x.1 :=
  luo_period_semiconj Subtype.val Subtype.val_injective _ _ (fun a => (luoJoin_notMem u v a).symm) x

open Equiv Equiv.Perm Function


abbrev luoC4F_HasRoot {α : Type} (w : Perm α) := ∃ r : Perm α, r ^ 2 = w
abbrev luoC4F_ExactOdd {α : Type} (p : α → Prop) (w : Perm α) :=
  ∀ x, p x ↔ Odd (minimalPeriod w x)
abbrev luoC4F_OddBlock (α : Type) := {u : Perm α // ∀ x, Odd (minimalPeriod u x)}
abbrev luoC4F_EvenSquareBlock (α : Type) :=
  {u : Perm α // (∀ x, Even (minimalPeriod u x)) ∧ luoC4F_HasRoot u}
abbrev luoC4F_Fiber {α : Type} (p : α → Prop) := {w : Perm α // luoC4F_ExactOdd p w ∧ luoC4F_HasRoot w}

theorem luoC4F_square_of_odd_periods {α : Type*} [Fintype α] (w : Perm α)
    (h : ∀ a, Odd (minimalPeriod w a)) : ∃ q : Perm α, q ^ 2 = w := by
  classical
  let N := ∏ a : α, minimalPeriod w a
  have hodd : Odd N := by
    have hh (s : Finset α) : Odd (∏ a ∈ s, minimalPeriod w a) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha hs =>
        rw [Finset.prod_insert ha]
        exact (h a).mul hs
    exact hh Finset.univ
  have hwN : w ^ N = 1 := by
    ext a
    have hd : minimalPeriod w a ∣ N :=
      Finset.dvd_prod_of_mem (fun a => minimalPeriod w a) (Finset.mem_univ a)
    have hp := (isPeriodicPt_minimalPeriod w a).trans_dvd hd
    simpa only [IsPeriodicPt, IsFixedPt, ← Equiv.Perm.coe_pow, Equiv.Perm.one_apply] using hp
  obtain ⟨k, hk⟩ := hodd
  refine ⟨w ^ (k+1), ?_⟩
  rw [← pow_mul, show (k+1) * 2 = N + 1 by omega, pow_succ, hwN, one_mul]


theorem luoC4F_restrictSquareWitness {α : Type} {p : α → Prop} {w : Perm α}
    (hw : ∀ x, p (w x) ↔ p x) (h : luoC4F_ExactOdd p w) :
    luoC4F_HasRoot w → luoC4F_HasRoot (w.subtypePerm (p := fun x => ¬p x) (fun x => not_congr (hw x))) := by
  rintro ⟨q, hq⟩
  have hc (x : α) : q (w x) = w (q x) := by
    have he : q * w = w * q := by rw [← hq, ← pow_succ, ← pow_succ']
    exact congrArg (fun v : Perm α => v x) he
  have hqmem (x : α) : ¬p (q x) ↔ ¬p x := by
    rw [h (q x), h x, ← luo_period_semiconj q q.injective w w hc x]
  refine ⟨q.subtypePerm hqmem, ?_⟩
  ext x
  simpa only [pow_two, Perm.mul_apply, subtypePerm_apply] using
    congrArg (fun v : Perm α => v x.val) hq

theorem luoC4F_join_root {α : Type} {p : α → Prop} [DecidablePred p]
    (u : Perm (Subtype p)) (v : Perm {x // ¬p x})
    (hu : luoC4F_HasRoot u) (hv : luoC4F_HasRoot v) : luoC4F_HasRoot (luoJoin p u v).1 := by
  obtain ⟨r, hr⟩ := hu
  obtain ⟨s, hs⟩ := hv
  refine ⟨(luoJoin p r s).1, ?_⟩
  ext x
  simp only [pow_two, Perm.mul_apply]
  by_cases hx : p x
  · have h1 := luoJoin_mem r s ⟨x,hx⟩
    rw [h1, luoJoin_mem r s (r ⟨x,hx⟩), luoJoin_mem u v ⟨x,hx⟩]
    simpa only [pow_two, Perm.mul_apply] using
      congrArg (fun z : Perm (Subtype p) => (z ⟨x,hx⟩ : α)) hr
  · have h1 := luoJoin_notMem r s ⟨x,hx⟩
    rw [h1, luoJoin_notMem r s (s ⟨x,hx⟩), luoJoin_notMem u v ⟨x,hx⟩]
    simpa only [pow_two, Perm.mul_apply] using
      congrArg (fun z : Perm {x // ¬p x} => (z ⟨x,hx⟩ : α)) hs

theorem luoC4F_preserves {α : Type} {p : α → Prop} {w : Perm α} (hw : luoC4F_ExactOdd p w)
    (x : α) : p (w x) ↔ p x := by
  rw [hw (w x), hw x, ← luo_period_semiconj w w.injective w w (fun _ => rfl) x]

noncomputable def luoC4F_fiberEquiv {α : Type} [Fintype α] (p : α → Prop)
    [DecidablePred p] : luoC4F_Fiber p ≃ luoC4F_OddBlock (Subtype p) × luoC4F_EvenSquareBlock {x // ¬p x} := by
  let P (w : Perm α) := ∀ x, p (w x) ↔ p x
  let Q (w : Perm α) := luoC4F_ExactOdd p w ∧ luoC4F_HasRoot w
  let pack := ((Equiv.subtypeSubtypeEquivSubtype (p := P) (q := Q)
    (fun hq => luoC4F_preserves hq.1))).symm
  let D := luoSplit p
  let R (uv : Perm (Subtype p) × Perm {x // ¬p x}) :=
    (∀ x, Odd (minimalPeriod uv.1 x)) ∧
      ((∀ x, Even (minimalPeriod uv.2 x)) ∧ luoC4F_HasRoot uv.2)
  refine pack.trans ((D.subtypeEquiv (p := fun w => Q w.1) (q := R) ?_).trans
    (Equiv.subtypeProdEquivProd
      (p := fun (u : Perm (Subtype p)) => ∀ x, Odd (minimalPeriod u x))
      (q := fun (v : Perm {x // ¬p x}) => (∀ x, Even (minimalPeriod v x)) ∧ luoC4F_HasRoot v)))
  intro w
  let u := (D w).1
  let v := (D w).2
  have heq : (luoJoin p u v).1 = w.1 := congrArg Subtype.val (D.left_inv w)
  have hu (x : Subtype p) : minimalPeriod u x = minimalPeriod w.1 x.val :=
    luo_period_restrict w.1 w.2 x
  have hv (x : {x // ¬p x}) : minimalPeriod v x = minimalPeriod w.1 x.val :=
    luo_period_restrict w.1 (fun x => not_congr (w.2 x)) x
  change Q w.1 ↔ R (u,v)
  constructor
  · rintro ⟨hw, hroot⟩
    exact ⟨fun x => by rw [hu]; exact (hw _).mp x.2,
      fun x => by rw [hv]; exact Nat.not_odd_iff_even.mp (fun h => x.2 ((hw _).mpr h)),
      luoC4F_restrictSquareWitness w.2 hw hroot⟩
  · rintro ⟨ho, he, hr⟩
    refine ⟨?_, ?_⟩
    · intro x
      by_cases hx : p x
      · have h := ho ⟨x,hx⟩
        rw [hu] at h
        exact iff_of_true hx h
      · have h := he ⟨x,hx⟩
        rw [hv] at h
        exact iff_of_false hx (Nat.not_odd_iff_even.mpr h)
    · rw [← heq]
      exact luoC4F_join_root u v (luoC4F_square_of_odd_periods u ho) hr

theorem luoC4F_oddBlock_iff_oddOnly {α : Type} [Fintype α] [DecidableEq α] (w : Perm α) :
    (∀ x, Odd (minimalPeriod w x)) ↔ luoC3R_oddOnly w := by
  constructor
  · intro h d hd
    have hp : d ∈ w.partition.parts := by
      rw [parts_partition]
      exact Multiset.mem_add.mpr (Or.inl hd)
    obtain ⟨x, rfl⟩ := (luo_lengths_period_iff w d).mp hp
    exact h x
  · intro h x
    have hp := luo_period_in_lengths w x
    rw [parts_partition] at hp
    rcases Multiset.mem_add.mp hp with hc | hf
    · exact h _ hc
    · rw [(Multiset.mem_replicate.mp hf).2]
      decide

theorem luoC4F_oddBlock_count {α : Type} [Fintype α] [DecidableEq α] (n : ℕ)
    (hn : Fintype.card α = n) : Nat.card (luoC4F_OddBlock α) = luoC3R_oddNumber n := by
  rw [← luoC3R_oddNumber_via_card n hn]
  exact Nat.card_congr ((Equiv.refl (Perm α)).subtypeEquiv luoC4F_oddBlock_iff_oddOnly)

theorem luoC4F_roots_relabel {α β : Type} (e : α ≃ β) (w : Perm α) :
    luoC4F_HasRoot w ↔ luoC4F_HasRoot (e.permCongr w) := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨e.permCongr q, ?_⟩
    change e.permCongrHom q ^ 2 = e.permCongrHom w
    rw [← map_pow, hq]
  · rintro ⟨q, hq⟩
    refine ⟨e.symm.permCongr q, ?_⟩
    apply e.permCongrHom.injective
    change e.permCongrHom (e.permCongrHom.symm q ^ 2) = e.permCongrHom w
    rw [map_pow, MulEquiv.apply_symm_apply]
    exact hq

theorem luoC4F_even_relabel {α β : Type} (e : α ≃ β) (w : Perm α) :
    (∀ x, Even (minimalPeriod w x)) ↔ ∀ y, Even (minimalPeriod (e.permCongr w) y) := by
  have h (x : α) : minimalPeriod w x = minimalPeriod (e.permCongr w) (e x) :=
    luo_period_semiconj e e.injective w _ (by intro a; simp [Equiv.permCongr_def]) x
  constructor
  · intro hw y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← h]
    exact hw x
  · intro hw x
    rw [h]
    exact hw _

noncomputable def luoC4F_evenSquareNumber (n : ℕ) : ℕ := Nat.card (luoC4F_EvenSquareBlock (Fin n))

theorem luoC4F_evenSquareNumber_via {α : Type} [Fintype α] (n : ℕ)
    (hn : Fintype.card α = n) : Nat.card (luoC4F_EvenSquareBlock α) = luoC4F_evenSquareNumber n := by
  let e := Fintype.equivFinOfCardEq hn
  apply Nat.card_congr (e.permCongr.subtypeEquiv ?_)
  intro w
  exact and_congr (luoC4F_even_relabel e w) (luoC4F_roots_relabel e w)

theorem luoC4F_even_sum_of_all_even (s : Multiset ℕ) (h : ∀ a ∈ s, Even a) :
    Even s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact (h _ (Multiset.mem_cons_self _ _)).add
      (ih (fun d hd => h _ (Multiset.mem_cons_of_mem hd)))

theorem luoC4F_evenSquareNumber_zero_of_odd (n : ℕ) (hn : Odd n) :
    luoC4F_evenSquareNumber n = 0 := by
  have he : IsEmpty (luoC4F_EvenSquareBlock (Fin n)) := ⟨fun w => by
    have h : Even w.1.partition.parts.sum := by
      apply luoC4F_even_sum_of_all_even
      intro d hd
      obtain ⟨x,rfl⟩ := (luo_lengths_period_iff w.1 d).mp hd
      exact w.2.1 x
    rw [w.1.partition.parts_sum, Fintype.card_fin] at h
    exact (Nat.not_even_iff_odd.mpr hn) h⟩
  exact Nat.card_of_isEmpty

theorem luoC4F_fiberCard {m : ℕ} (A : Finset (Fin m)) :
    Nat.card (luoC4F_Fiber (· ∈ A)) = luoC4F_evenSquareNumber (m - A.card) * luoC3R_oddNumber A.card := by
  rw [Nat.card_congr (luoC4F_fiberEquiv (· ∈ A)), Nat.card_prod]
  have hA : Fintype.card (Subtype (· ∈ A)) = A.card := Fintype.card_coe A
  have hB : Fintype.card {x : Fin m // ¬x ∈ A} = m - A.card := by
    rw [Fintype.card_subtype_compl, hA, Fintype.card_fin]
  rw [luoC4F_oddBlock_count _ hA, luoC4F_evenSquareNumber_via _ hB, mul_comm]

noncomputable def luoC4F_squareNumber (n : ℕ) : ℕ :=
  Nat.card {w : Perm (Fin n) // luoC4F_HasRoot w}

noncomputable def luoC4F_splitAll (m : ℕ) :
    {w : Perm (Fin m) // luoC4F_HasRoot w} ≃ Σ A : Finset (Fin m), luoC4F_Fiber (fun x => x ∉ A) := by
  classical
  let S (w : Perm (Fin m)) := Finset.univ.filter (fun x => Even (minimalPeriod w x))
  have hS (w : Perm (Fin m)) : luoC4F_ExactOdd (fun x => x ∉ S w) w := fun x => by
    simp [S, Nat.not_even_iff_odd]
  refine {
    toFun := fun w => ⟨S w.1, ⟨w.1, hS w.1, w.2⟩⟩
    invFun := fun aw => ⟨aw.2.1, aw.2.2.2⟩
    left_inv := fun _ => rfl
    right_inv := ?_ }
  rintro ⟨A, w, hw, hr⟩
  have he : S w = A := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa only [not_not, Nat.not_odd_iff_even] using (not_congr (hw x)).symm
  subst A
  rfl

theorem luoC4F_evenFiberCard {m : ℕ} (A : Finset (Fin m)) :
    Nat.card (luoC4F_Fiber (fun x => x ∉ A)) = luoC4F_evenSquareNumber A.card * luoC3R_oddNumber (m-A.card) := by
  have hp : (fun x => x ∉ A) = (fun x => x ∈ Aᶜ) := by
    funext x
    exact propext Finset.mem_compl.symm
  rw [hp, luoC4F_fiberCard, Finset.card_compl, Fintype.card_fin,
    Nat.sub_sub_self (by simpa using Finset.card_le_univ A)]

theorem luoC4F_squareNumber_convolution (m : ℕ) :
    luoC4F_squareNumber m = ∑ e ∈ Finset.range (m+1),
      m.choose e * luoC4F_evenSquareNumber e * luoC3R_oddNumber (m-e) := by
  classical
  unfold luoC4F_squareNumber
  rw [Nat.card_congr (luoC4F_splitAll m), Nat.card_sigma]
  let F (A : Finset (Fin m)) := luoC4F_evenSquareNumber A.card * luoC3R_oddNumber (m-A.card)
  simp_rw [luoC4F_evenFiberCard]
  change (∑ A : Finset (Fin m), F A) = _
  have hb (A : Finset (Fin m)) : A.card ∈ Finset.range (m+1) := by
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (by simpa using Finset.card_le_univ A)
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (g := Finset.card) (fun A _ => hb A) F]
  apply Finset.sum_congr rfl
  intro e _
  have hfilter :
      (Finset.univ.filter (fun A : Finset (Fin m) => A.card = e)) =
        (Finset.univ : Finset (Fin m)).powersetCard e := by
    ext A
    simp [Finset.mem_powersetCard]
  rw [hfilter, Finset.sum_const_nat (m := luoC4F_evenSquareNumber e * luoC3R_oddNumber (m-e)), 
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, mul_assoc]
  intro A hA
  unfold F
  rw [(Finset.mem_powersetCard.mp hA).2]





theorem prove_claim_4 : Audit.A5831.claim_4 := by
  apply luoC4_from_conv luoC4F_evenSquareNumber
  · intro m
    simpa only [luoC4F_squareNumber, ← c3_odd_number_same] using luoC4F_squareNumber_convolution m
  · exact luoC4F_evenSquareNumber_zero_of_odd

end Sub.S6195
