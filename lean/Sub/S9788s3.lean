import Mathlib
import Audit.A9788
import Audit.A9788s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9788s3

open Audit.A9788 Audit.A9788s3
open scoped Classical

variable {L : Type} [Lattice L] [BoundedOrder L]

theorem cmpInt (c : L → L) : Inside c ↔ IsInterior c :=
  ⟨fun h => ⟨h.ext, h.join, h.idem⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

theorem cmpT (e : L) (T : Bin L) : Neutral (Low e) e T ↔ IsTNormOn T ⊥ e := by
  unfold IsTNormOn
  have heq : pIcc ⊥ e = Set.Iic e := Set.Icc_bot
  rw [heq]
  constructor
  · intro h
    refine ⟨fun x y i j => h.mul x i y j, fun x y i j => h.comm x i y j,
      fun x y z i j k => h.assoc x i y j z k, ?_,
      fun x y z i j k hyz => h.inc x i y j z k hyz, h.unit⟩
    intro x y z i j k hxy
    rw [h.comm x i z k, h.comm y j z k]
    exact h.inc z k x i y j hxy
  · rintro ⟨m, c, a, _, i, u⟩
    exact ⟨⟨⟨fun x hx y hy => m x y hx hy, fun x hx y hy => c x y hx hy,
      fun x hx y hy z hz => a x y z hx hy hz⟩,
      fun x hx y hy z hz => i x y z hx hy hz⟩, le_rfl, u⟩

theorem cmpU (e : L) (U : Bin L) : Uni e U ↔ IsUninorm e U := by
  constructor
  · intro h
    refine ⟨fun x y => h.comm x trivial y trivial,
      fun x y z => (h.assoc x trivial y trivial z trivial).symm, ?_,
      fun x y z => h.inc x trivial y trivial z trivial, fun x => h.unit x trivial⟩
    intro x y z hxy
    rw [h.comm x trivial z trivial, h.comm y trivial z trivial]
    exact h.inc z trivial x trivial y trivial hxy
  · rintro ⟨c, a, _, i, u⟩
    exact ⟨⟨⟨fun _ _ _ _ => trivial, fun x _ y _ => c x y, fun x _ y _ z _ => (a x y z).symm⟩,
      fun x _ y _ z _ => i x y z⟩, trivial, fun x _ => u x⟩

theorem cmpMax (e : L) (U : Bin L) : maxZero e U ↔ IsUmax0 e U := by
  unfold maxZero IsUmax0
  rw [cmpU]
  simp only [pIoo,pIcc,Set.mem_setOf_eq,StrictLo,bot_le,true_and]

theorem cmpSmall (D : L → Prop) :
    small D ↔ ∃ a : L, {x | D x} ⊆ ({a} : Set L) :=
  ⟨fun ⟨a,h⟩ => ⟨a, fun {x} i => h x i⟩,fun ⟨a,h⟩ => ⟨a,fun _ i => h i⟩⟩

theorem cmpAll (D : L → Prop) :
    allIncomparable D ↔ ∀ x : L, D x → ∀ y : L, D y → pIncomp x y :=
  ⟨fun h x i y j => h y x j i,fun h x y i j => h y j x i⟩

theorem specFloor (e : L) (he : e ≠ ⊥) (T : Bin L) (c d : L → L) :
    IsTh36Operation e T c d (floorCon e T c d) := by
  intro x y
  let f := fun z : L => if z = ⊤ then (⊤ : L) else (if e ≤ z then c z else d z) ⊔ (z ⊓ e)
  have form : floorCon e T c d x y =
      if x = ⊥ ∨ y = ⊥ then ⊥ else
      if x ≤ e then (if y ≤ e then T x y else if x = e then y else f y)
      else if y ≤ e then (if y = e then x else f x) else ⊤ := by rfl
  rw [form]
  have nonlow (w : L) (i : ¬ w ≤ e) : w ≠ ⊥ := fun b => i (b.le.trans bot_le)
  have sides (w : L) (i : ¬ w ≤ e) : w ∈ pIncompSet e ∨ w ∈ pIoc e ⊤ := by
    by_cases j : e ≤ w
    · exact Or.inr ⟨lt_of_le_not_ge j i,le_top⟩
    exact Or.inl ⟨i,j⟩
  have notlo (z : L) (h : z ∈ pIncompSet e ∨ z ∈ pIoc e ⊤) : ¬ z ≤ e :=
    h.elim (fun i => i.1) (fun i => i.1.not_ge)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨⟨a,b⟩,⟨q,r⟩⟩
    simp [a.ne',q.ne',b,r]
  · rintro ⟨h,hye⟩
    subst y
    have a := notlo _ h
    simp [a,nonlow _ a,he]
  · rintro ⟨hxe,h⟩
    subst x
    have a := notlo _ h
    simp [a,nonlow _ a,he]
  · rintro ⟨⟨a,b⟩,⟨q,r⟩⟩
    simp [nonlow _ a.not_ge,q.ne',a.not_ge,r.le,r.ne,f,a.le,b.ne]
  · rintro ⟨⟨a,b⟩,⟨q,r⟩⟩
    simp [nonlow _ q.not_ge,a.ne',q.not_ge,b.le,b.ne,f,q.le,r.ne]
  · rintro ⟨⟨a,b⟩,⟨q,r⟩⟩
    have g : x ≠ ⊤ := fun he => b (he.symm ▸ le_top)
    simp [nonlow _ a,q.ne',a,r.le,r.ne,f,b,g]
  · rintro ⟨⟨a,b⟩,⟨q,r⟩⟩
    have g : y ≠ ⊤ := fun he => r (he.symm ▸ le_top)
    simp [nonlow _ q,a.ne',q,b.le,b.ne,f,r,g]
  · exact fun h => if_pos h
  · intro h
    simp only [not_or] at h
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,hx,hy⟩ := h
    have bx := bot_lt_iff_ne_bot.mpr hx
    have by' := bot_lt_iff_ne_bot.mpr hy
    rw [if_neg (not_or.mpr ⟨hx,hy⟩)]
    by_cases i : x ≤ e
    · rw [if_pos i]
      by_cases j : y ≤ e
      · exact (h1 ⟨⟨bx,i⟩,⟨by',j⟩⟩).elim
      have u : x ≠ e := fun a => h3 ⟨a,sides _ j⟩
      rw [if_neg j,if_neg u]
      by_cases t : y = ⊤
      · exact if_pos t
      rcases sides _ j with r|r
      · exact (h7 ⟨⟨bx,lt_of_le_of_ne i u⟩,r⟩).elim
      · exact (h5 ⟨⟨bx,lt_of_le_of_ne i u⟩,⟨r.1,lt_top_iff_ne_top.mpr t⟩⟩).elim
    rw [if_neg i]
    by_cases j : y ≤ e
    · have u : y ≠ e := fun a => h2 ⟨sides _ i,a⟩
      rw [if_pos j,if_neg u]
      by_cases t : x = ⊤
      · exact if_pos t
      rcases sides _ i with r|r
      · exact (h6 ⟨r,⟨by',lt_of_le_of_ne j u⟩⟩).elim
      · exact (h4 ⟨⟨r.1,lt_top_iff_ne_top.mpr t⟩,⟨by',lt_of_le_of_ne j u⟩⟩).elim
    exact if_neg j

theorem specEq (e : L) (T : Bin L) (c d : L → L) (U : Bin L) (hb : e ≠ ⊥)
    (q : IsTh36Operation e T c d U) : U = floorCon e T c d := by
  funext x y
  obtain ⟨u1,u2,u3,u4,u5,u6,u7,u8,u9⟩ := q x y
  obtain ⟨v1,v2,v3,v4,v5,v6,v7,v8,v9⟩ := specFloor e hb T c d x y
  by_cases s1 : x ∈ pIoc ⊥ e ∧ y ∈ pIoc ⊥ e
  · exact (u1 s1).trans (v1 s1).symm
  by_cases s2 : (x ∈ pIncompSet e ∨ x ∈ pIoc e ⊤) ∧ y = e
  · exact (u2 s2).trans (v2 s2).symm
  by_cases s3 : x = e ∧ (y ∈ pIncompSet e ∨ y ∈ pIoc e ⊤)
  · exact (u3 s3).trans (v3 s3).symm
  by_cases s4 : x ∈ pIoo e ⊤ ∧ y ∈ pIoo ⊥ e
  · exact (u4 s4).trans (v4 s4).symm
  by_cases s5 : x ∈ pIoo ⊥ e ∧ y ∈ pIoo e ⊤
  · exact (u5 s5).trans (v5 s5).symm
  by_cases s6 : x ∈ pIncompSet e ∧ y ∈ pIoo ⊥ e
  · exact (u6 s6).trans (v6 s6).symm
  by_cases s7 : x ∈ pIoo ⊥ e ∧ y ∈ pIncompSet e
  · exact (u7 s7).trans (v7 s7).symm
  by_cases s8 : x = ⊥ ∨ y = ⊥
  · exact (u8 s8).trans (v8 s8).symm
  have n : ¬ ((x ∈ pIoc ⊥ e ∧ y ∈ pIoc ⊥ e) ∨
      ((x ∈ pIncompSet e ∨ x ∈ pIoc e ⊤) ∧ y = e) ∨
      (x = e ∧ (y ∈ pIncompSet e ∨ y ∈ pIoc e ⊤)) ∨
      (x ∈ pIoo e ⊤ ∧ y ∈ pIoo ⊥ e) ∨
      (x ∈ pIoo ⊥ e ∧ y ∈ pIoo e ⊤) ∨
      (x ∈ pIncompSet e ∧ y ∈ pIoo ⊥ e) ∨
      (x ∈ pIoo ⊥ e ∧ y ∈ pIncompSet e) ∨
      (x = ⊥ ∨ y = ⊥)) :=
    not_or.mpr ⟨s1, not_or.mpr ⟨s2, not_or.mpr ⟨s3, not_or.mpr ⟨s4, not_or.mpr ⟨s5, not_or.mpr ⟨s6, not_or.mpr ⟨s7, s8⟩⟩⟩⟩⟩⟩⟩
  exact (u9 n).trans (v9 n).symm

theorem normalizeThree : Audit.A9788.claim_3 ↔ Audit.A9788s3.claim_1.{0} := by
  constructor
  · intro h L _ _ e T c d U hb ht t p q r w u j
    have eq := specEq e T c d U hb w
    subst U
    apply (cmpMax _ _).mp
    apply h L e ⟨bot_lt_iff_ne_bot.mpr hb,lt_top_iff_ne_top.mpr ht⟩ T ((cmpT e T).mpr t)
      c d ((cmpInt c).mpr p) ((cmpInt d).mpr q)
      (fun x i => r x (fun k => i k.2)) ((cmpU _ _).mpr u)
    unfold literalPair
    rw [cmpSmall,cmpSmall,cmpAll,cmpAll]
    exact j
  · intro h L _ _ e he T t c d p q r u w
    apply (cmpMax _ _).mpr
    apply h e T c d _ he.1.ne' he.2.ne ((cmpT e T).mp t) ((cmpInt c).mp p) ((cmpInt d).mp q)
      (fun x i => r x (fun k => i ⟨bot_le,k⟩)) (specFloor e he.1.ne' T c d) ((cmpU _ _).mp u)
    unfold literalPair at w
    rw [cmpSmall,cmpSmall,cmpAll,cmpAll] at w
    exact w
universe u v

abbrev WordL := BinaryTree ℕ

structure Pres {M : Type u} {N : Type v} [Lattice M] [BoundedOrder M] [Lattice N] [BoundedOrder N]
    (f : M → N) (A : M → M → M) (r s : M → M) (T : N → N → N) (c d : N → N) : Prop where
  inj : Function.Injective f
  ord : ∀ a b, f a ≤ f b ↔ a ≤ b
  st : ∀ a b, f a < f b ↔ a < b
  lo : f ⊥ = ⊥
  hi : f ⊤ = ⊤
  join : ∀ a b, f (a ⊔ b) = f a ⊔ f b
  meet : ∀ a b, f (a ⊓ b) = f a ⊓ f b
  mul : ∀ a b, f (A a b) = T (f a) (f b)
  fst : ∀ a, f (r a) = c (f a)
  snd : ∀ a, f (s a) = d (f a)

theorem getModel {N : Type v} [Lattice N] [BoundedOrder N]
    (e x y : N) (T U : N → N → N) (c d : N → N) :
    ∃ (M : Type u) (_ : Lattice M) (_ : BoundedOrder M) (f : M → N)
      (A : M → M → M) (r s : M → M) (a b z : M) (V : M → M → M),
      Pres f A r s T c d ∧ f a = e ∧ f b = x ∧ f z = y ∧ (∀ x y, f (V x y) = U (f x) (f y)) := by
  let eval : WordL → N :=
    BinaryTree.rec (motive := fun _ => N) ⊥ (fun n _ _ p q =>
      match n with
      | 0 => ⊤
      | 1 => e
      | 2 => x
      | 3 => y
      | 4 => p ⊔ q
      | 5 => p ⊓ q
      | 6 => T p q
      | 7 => c p
      | 8 => d p
      | _ => U p q)
  letI : Small.{u} WordL := small_of_injective (f := (ULift.up : WordL → ULift.{u} WordL))
    (fun _ _ h => congrArg ULift.down h)
  have hs : Small.{u} (Set.range eval) := small_range.{u} eval
  obtain ⟨M, ⟨equivM⟩⟩ := hs.equiv_small
  let E : M ≃ Set.range eval := equivM.symm
  let f : M → N := fun a => (E a).val
  let embed : WordL → M := fun w => E.symm ⟨eval w,w,rfl⟩
  have eembed (a : WordL) : f (embed a) = eval a := by simp [f,embed]
  have inj : Function.Injective f := fun _ _ eq => E.injective (Subtype.ext eq)
  choose rep hr using (fun a : M => (E a).property)
  change ∀ a, eval (rep a) = f a at hr
  letI : LE M := ⟨fun a b => f a ≤ f b⟩
  letI : LT M := ⟨fun a b => f a < f b⟩
  letI : Max M := ⟨fun a b => embed (.node 4 (rep a) (rep b))⟩
  letI : Min M := ⟨fun a b => embed (.node 5 (rep a) (rep b))⟩
  have hj (a b : M) : f (a ⊔ b) = f a ⊔ f b := by
    exact (eembed (.node 4 (rep a) (rep b))).trans (congrArg₂ (· ⊔ ·) (hr a) (hr b))
  have hm (a b : M) : f (a ⊓ b) = f a ⊓ f b := by
    exact (eembed (.node 5 (rep a) (rep b))).trans (congrArg₂ (· ⊓ ·) (hr a) (hr b))
  letI : Lattice M := inj.lattice f (fun {_ _} => Iff.rfl) (fun {_ _} => Iff.rfl) hj hm
  have lo : f (embed .nil) = ⊥ := eembed .nil
  have hi : f (embed (.node 0 .nil .nil)) = ⊤ := eembed (.node 0 .nil .nil)
  letI : BoundedOrder M :=
    { bot := embed .nil, top := embed (.node 0 .nil .nil)
      bot_le := fun a => show f (embed .nil) ≤ f a from lo.trans_le bot_le
      le_top := fun a => show f a ≤ f (embed (.node 0 .nil .nil)) from le_top.trans_eq hi.symm }
  let A (a b : M) := embed (.node 6 (rep a) (rep b))
  let r (a : M) := embed (.node 7 (rep a) .nil)
  let s (a : M) := embed (.node 8 (rep a) .nil)
  let V (a b : M) := embed (.node 9 (rep a) (rep b))
  refine ⟨M, inferInstance, inferInstance, f, A, r, s, embed (.node 1 .nil .nil), embed (.node 2 .nil .nil), embed (.node 3 .nil .nil), V,
    ⟨inj, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, lo, hi, hj, hm, ?_, ?_, ?_⟩,
    eembed (.node 1 .nil .nil), eembed (.node 2 .nil .nil), eembed (.node 3 .nil .nil), ?_⟩
  · exact fun a b => (eembed (.node 6 (rep a) (rep b))).trans (congrArg₂ T (hr a) (hr b))
  · exact fun a => (eembed (.node 7 (rep a) .nil)).trans (congrArg c (hr a))
  · exact fun a => (eembed (.node 8 (rep a) .nil)).trans (congrArg d (hr a))
  · exact fun a b => (eembed (.node 9 (rep a) (rep b))).trans (congrArg₂ U (hr a) (hr b))
variable {M : Type u} {N : Type v} [Lattice M] [BoundedOrder M] [Lattice N] [BoundedOrder N]
    {f : M → N} {A : M → M → M} {r s : M → M} {T : N → N → N} {c d : N → N}

theorem resT (P : Pres f A r s T c d) (e : M) (h : IsTNormOn T ⊥ (f e)) : IsTNormOn A ⊥ e := by
  have lift (x : M) (hx : x ∈ Set.Icc ⊥ e) : f x ∈ Set.Icc ⊥ (f e) := ⟨bot_le,(P.ord _ _).mpr hx.2⟩
  obtain ⟨m,w,a,i,j,n⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x y hx hy
    refine ⟨bot_le,(P.ord _ _).mp ?_⟩
    rw [P.mul]
    exact (m _ _ (lift _ hx) (lift _ hy)).2
  · intro x y hx hy
    apply P.inj
    rw [P.mul,P.mul]
    exact w _ _ (lift _ hx) (lift _ hy)
  · intro x y z hx hy hz
    apply P.inj
    simp only [P.mul]
    exact a _ _ _ (lift _ hx) (lift _ hy) (lift _ hz)
  · intro x y z hx hy hz hxy
    apply (P.ord _ _).mp
    simp only [P.mul]
    exact i _ _ _ (lift _ hx) (lift _ hy) (lift _ hz) ((P.ord _ _).mpr hxy)
  · intro x y z hx hy hz hyz
    apply (P.ord _ _).mp
    simp only [P.mul]
    exact j _ _ _ (lift _ hx) (lift _ hy) (lift _ hz) ((P.ord _ _).mpr hyz)
  · intro x hx
    apply P.inj
    rw [P.mul]
    exact n _ (lift _ hx)

theorem resInt (P : Pres f A r s T c d) (z : M → M) (g : N → N)
    (hz : ∀ x, f (z x) = g (f x)) (h : IsInterior g) : IsInterior z := by
  refine ⟨?_,?_,?_⟩
  · intro x
    apply (P.ord _ _).mp
    rw [hz]
    exact h.1 _
  · intro x y
    apply P.inj
    simp only [P.meet,hz,h.2.1]
  · intro x
    apply P.inj
    simp only [hz,h.2.2]

theorem resUni (P : Pres f A r s T c d) (e : M) (U : M → M → M) (V : N → N → N)
    (hu : ∀ x y, f (U x y) = V (f x) (f y)) (h : IsUninorm (f e) V) : IsUninorm e U := by
  obtain ⟨w,a,i,j,n⟩ := h
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x y
    apply P.inj
    simp only [hu]
    exact w _ _
  · intro x y z
    apply P.inj
    simp only [hu]
    exact a _ _ _
  · intro x y z hxy
    apply (P.ord _ _).mp
    simp only [hu]
    exact i _ _ _ ((P.ord _ _).mpr hxy)
  · intro x y z hxy
    apply (P.ord _ _).mp
    simp only [hu]
    exact j _ _ _ ((P.ord _ _).mpr hxy)
  · intro x
    apply P.inj
    rw [hu,n]

theorem resSmall (P : Pres f A r s T c d) (e : M)
    (a : ∃ w : N, Set.Ioo (f e) (⊤ : N) ⊆ {w}) :
    ∃ w : M, Set.Ioo e (⊤ : M) ⊆ {w} := by
  have lift (x : M) (i : x ∈ Set.Ioo e ⊤) : f x ∈ Set.Ioo (f e) ⊤ :=
    ⟨(P.st _ _).mpr i.1, P.hi ▸ (P.st _ _).mpr i.2⟩
  by_cases t : (Set.Ioo e ⊤).Nonempty
  · obtain ⟨z, k⟩ := a
    obtain ⟨x,h⟩ := t
    exact ⟨x, fun {y} i => P.inj ((show f y = z from k (lift _ i)).trans (show f x = z from k (lift _ h)).symm)⟩
  exact ⟨e, fun {y} i => (t ⟨y,i⟩).elim⟩

theorem reduceThree : Audit.A9788s3.claim_1.{u} → Audit.A9788s3.claim_1.{v} := by
  intro h L _ _ e T c d U hb ht t p q w spec g j
  have step (x y : L) : (x ∈ pIoo ⊥ e → y ∉ pIcc ⊥ e → U x y = y) ∧
      (y ∉ pIcc ⊥ e → U ⊥ y = ⊥) := by
    obtain ⟨M, lm, bm, f, A, r, s, a, b, z, V, P, rfl, rfl, rfl, hu⟩ :=
      getModel.{u,v} e x y T U c d
    have hb' : a ≠ ⊥ := fun i => hb ((congrArg f i).trans P.lo)
    have ht' : a ≠ ⊤ := fun i => ht ((congrArg f i).trans P.hi)
    have w' (l : M) (i : l ∉ pIcc ⊥ a) : s l ≤ r l := by
      apply (P.ord _ _).mp
      rw [P.snd,P.fst]
      exact w _ (fun m => i ⟨bot_le,(P.ord _ _).mp m.2⟩)
    have xl (x : M) : (⊥ : L) < f x ↔ ⊥ < x := by rw [← P.lo, P.st]
    have xh (x : M) : f x < ⊤ ↔ x < ⊤ := by rw [← P.hi, P.st]
    have zb (x : M) : f x = ⊥ ↔ x = ⊥ := by rw [← P.lo, P.inj.eq_iff]
    have spec' : IsTh36Operation a A r s V := by
      intro i k
      have tg := spec (f i) (f k)
      simp only [pIoc,pIoo,pIncompSet,pIncomp,Set.mem_setOf_eq,le_top,and_true,
        xl,xh,zb,P.st,P.ord,P.inj.eq_iff,← hu,← P.mul,← P.fst,← P.snd,← P.meet,← P.join] at tg
      simpa only [pIoc,pIoo,pIncompSet,pIncomp,Set.mem_setOf_eq,le_top,and_true,
        ← P.hi, P.inj.eq_iff] using tg
    have g' := resUni P a _ _ hu g
    have endp := h a A r s V hb' ht' (resT P _ t)
      (resInt P _ _ P.fst p) (resInt P _ _ P.snd q) w' spec' g'
    have lift (x : M) (i : x ∈ pIncompSet a) : f x ∈ pIncompSet (f a) :=
      ⟨fun t => i.1 ((P.ord _ _).mp t),fun t => i.2 ((P.ord _ _).mp t)⟩
    have hi' (u : M) (i : u ∈ pIoo a ⊤) : f u ∈ pIoo (f a) ⊤ :=
      ⟨(P.st _ _).mpr i.1, (xh u).mpr i.2⟩
    have fin : IsUmax0 a V := by
      apply endp
      rcases j with ⟨j,k⟩|⟨j,k⟩
      · refine Or.inl ⟨resSmall P a j, ?_⟩
        by_cases t' : (pIncompSet a).Nonempty
        · obtain ⟨l,hk⟩ := k
          obtain ⟨v,hv⟩ := t'
          exact ⟨v, fun {w} hw => P.inj ((show f w = l from hk (lift _ hw)).trans
            (show f v = l from hk (lift _ hv)).symm)⟩
        exact ⟨a,fun {v} i => (t' ⟨v,i⟩).elim⟩
      · refine Or.inr ⟨?_,?_⟩
        · intro l i b t'
          simpa only [pIncomp,P.ord] using j _ (hi' _ i) _ (hi' _ t')
        · intro l i b t'
          simpa only [pIncomp,P.ord] using k _ (lift _ i) _ (lift _ t')
    have tr (hy : f z ∉ pIcc ⊥ (f a)) : z ∉ pIcc ⊥ a :=
      fun m => hy ⟨bot_le,(P.ord _ _).mpr m.2⟩
    constructor
    · intro i t'
      rw [← hu,fin.2.1 b z ⟨(xl _).mp i.1,(P.st _ _).mp i.2⟩ (tr t')]
    · intro t'
      exact (show U ⊥ (f z) = f (V ⊥ z) by rw [hu,P.lo]).trans
        ((congrArg f (fin.2.2 z (tr t'))).trans P.lo)
  exact ⟨g,fun x y => (step x y).1,fun y => (step e y).2⟩

theorem solution : Audit.A9788.claim_3 ↔ Audit.A9788s3.claim_1.{u} :=
  normalizeThree.trans ⟨reduceThree.{0,u},reduceThree.{u,0}⟩

end Sub.S9788s3
