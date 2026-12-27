import Mathlib
import Audit.A9788
import Audit.A9788s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9788s1

open Audit.A9788 Audit.A9788s1
open scoped Classical

variable {L : Type} [Lattice L] [BoundedOrder L]

theorem cmpInt (c : L → L) : Inside c ↔ IsInteriorOperator c :=
  ⟨fun h => ⟨h.ext, h.join, h.idem⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

theorem cmpT (e : L) (T : Bin L) : Neutral (Low e) e T ↔ IsTNormOn ⊥ e T := by
  unfold IsTNormOn
  rw [Set.Icc_bot]
  constructor
  · intro h
    refine ⟨fun x y i j => h.mul x i y j, fun x y i j => h.comm x i y j,
      fun x y z i j k => (h.assoc x i y j z k).symm, ?_,
      fun x y z i j k hxy => h.inc z k x i y j hxy, h.unit⟩
    intro x y z i j k hxy
    rw [h.comm x i z k, h.comm y j z k]
    exact h.inc z k x i y j hxy
  · rintro ⟨m, c, a, _, i, u⟩
    exact ⟨⟨⟨fun x hx y hy => m x y hx hy, fun x hx y hy => c x y hx hy,
      fun x hx y hy z hz => (a x y z hx hy hz).symm⟩,
      fun x hx y hy z hz => i y z x hy hz hx⟩, le_rfl, u⟩

theorem cmpU (e : L) (U : Bin L) : Uni e U ↔ IsUninorm e U := by
  constructor
  · intro h
    refine ⟨fun x y => h.comm x trivial y trivial,
      fun x y z => (h.assoc x trivial y trivial z trivial).symm, ?_,
      fun x y z => h.inc z trivial x trivial y trivial, fun x => h.unit x trivial⟩
    intro x y z hxy
    rw [h.comm x trivial z trivial, h.comm y trivial z trivial]
    exact h.inc z trivial x trivial y trivial hxy
  · rintro ⟨c, a, _, i, u⟩
    exact ⟨⟨⟨fun _ _ _ _ => trivial, fun x _ y _ => c x y, fun x _ y _ z _ => (a x y z).symm⟩,
      fun x _ y _ z _ => i y z x⟩, trivial, fun x _ => u x⟩

theorem cmpSide (e : L) :
    (small (StrictHi e) ∨ allIncomparable (StrictHi e)) ↔
    ((∃ x : L, Set.Ioo e (⊤ : L) ⊆ {x}) ∨
      (∀ x y : L, x ∈ Set.Ioo e (⊤ : L) → y ∈ Set.Ioo e (⊤ : L) → Parallel x y)) := by
  refine or_congr ?_ ?_
  · exact ⟨fun ⟨x,h⟩ => ⟨x,fun {y} i => h y i⟩,fun ⟨x,h⟩ => ⟨x,fun _ i => h i⟩⟩
  · exact ⟨fun h x y i j => h y x j i,fun h x y i j => h y x j i⟩

theorem cmpMax (e : L) (U : Bin L) : maxStar e U ↔ InUmaxStar e U := by
  refine and_congr (cmpU _ _) ?_
  exact ⟨fun h x y i j => h x y i.2 j.1, fun h x y i j => h x y ⟨bot_le,i⟩ ⟨j,le_top⟩⟩

theorem cmpOp (e : L) (T : Bin L) (c d : L → L) :
    normCon e T c d = th31U e T c d := by
  let f := fun z : L => if z = ⊤ then (⊤ : L) else (if e ≤ z then c z else d z) ⊔ (z ⊓ e)
  have form (x y : L) : normCon e T c d x y =
      if x ≤ e then (if y ≤ e then T x y else if x = e then y else f y)
      else if y ≤ e then (if y = e then x else f x) else ⊤ := by rfl
  have cases' (z : L) (a : ¬ z ≤ e) : z = ⊤ ∨ StrictHi e z ∨ Parallel z e := by
    by_cases b : z = ⊤
    · exact Or.inl b
    by_cases i : e ≤ z
    · exact Or.inr (Or.inl ⟨lt_of_le_not_ge i a, lt_top_iff_ne_top.mpr b⟩)
    exact Or.inr (Or.inr ⟨a,i⟩)
  funext x y
  rw [form]
  by_cases i : x ≤ e
  · by_cases j : y ≤ e
    · simp [th31U, i, j]
    have h : ¬ y < e := fun h => j h.le
    rcases cases' y j with rfl | ⟨a,b⟩ | ⟨a,b⟩
    · have ne : e ≠ ⊤ := by intro he; exact j he.ge
      simp [th31U, i, j, Ie, Parallel, f, ne, Ne.symm ne]
    · by_cases w : x = e
      · simp [th31U, i, j, Ie, Parallel, f, w, a, b]
      have c' := lt_of_le_of_ne i w
      simp [th31U, i, j, Ie, Parallel, f, w, a, b, a.le, b.ne, c', h, c'.not_gt, ne_of_not_le j]
    · have v : y ≠ ⊤ := fun r => b (r.symm ▸ le_top)
      by_cases w : x = e
      · simp [th31U, i, j, Ie, Parallel, f, w, b]
      have c' := lt_of_le_of_ne i w
      simp [th31U, i, j, Ie, Parallel, f, w, b, v, c', h, c'.not_gt, ne_of_not_le j]
  · have h : ¬ x < e := fun h => i h.le
    by_cases j : y ≤ e
    · rcases cases' x i with rfl | ⟨a,b⟩ | ⟨a,b⟩
      · have ne : e ≠ ⊤ := by intro he; exact i he.ge
        simp [th31U, i, j, Ie, Parallel, f, ne, Ne.symm ne]
      · by_cases w : y = e
        · simp [th31U, i, j, Ie, Parallel, f, w, a, b]
        have c' := lt_of_le_of_ne j w
        simp [th31U, i, j, Ie, Parallel, f, w, a, b, a.le, b.ne, c', h, ne_of_not_le i, c'.not_gt]
      · have v : x ≠ ⊤ := fun r => b (r.symm ▸ le_top)
        by_cases w : y = e
        · simp [th31U, i, j, Ie, Parallel, f, w, b]
        have c' := lt_of_le_of_ne j w
        simp [th31U, i, j, Ie, Parallel, f, w, b, v, c', h, ne_of_not_le i, c'.not_gt]
    · have u : ¬ y < e := fun hy => j hy.le
      simp [th31U, i, j, h, u, ne_of_not_le i, ne_of_not_le j]

theorem normalizeOne : Audit.A9788.claim_1 ↔ Audit.A9788s1.claim_1.{0} := by
  constructor
  · intro h L _ _ e T c d hb ht t p q r u w
    rw [← cmpOp] at u ⊢
    apply (cmpMax _ _).mp
    exact h L e ⟨bot_lt_iff_ne_bot.mpr hb,lt_top_iff_ne_top.mpr ht⟩ T ((cmpT e T).mpr t)
      c d ((cmpInt c).mpr p) ((cmpInt d).mpr q)
      (fun x i => r x (fun k => i k.2)) ((cmpU _ _).mpr u) ((cmpSide _).mpr w)
  · intro h L _ _ e he T t c d p q r u w
    apply (cmpMax _ _).mpr
    rw [cmpOp] at u ⊢
    exact h L e T c d he.1.ne' he.2.ne ((cmpT e T).mp t) ((cmpInt c).mp p) ((cmpInt d).mp q)
      (fun x i => r x (fun k => i ⟨bot_le,k⟩)) ((cmpU _ _).mp u) ((cmpSide _).mp w)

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
    (e x y : N) (T : N → N → N) (c d : N → N) :
    ∃ (M : Type u) (_ : Lattice M) (_ : BoundedOrder M) (f : M → N)
      (A : M → M → M) (r s : M → M) (a b z : M),
      Pres f A r s T c d ∧ f a = e ∧ f b = x ∧ f z = y := by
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
      | _ => d p)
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
  refine ⟨M, inferInstance, inferInstance, f, A, r, s, embed (.node 1 .nil .nil), embed (.node 2 .nil .nil), embed (.node 3 .nil .nil),
    ⟨inj, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, lo, hi, hj, hm, ?_, ?_, ?_⟩,
    eembed (.node 1 .nil .nil), eembed (.node 2 .nil .nil), eembed (.node 3 .nil .nil)⟩
  · exact fun a b => (eembed (.node 6 (rep a) (rep b))).trans (congrArg₂ T (hr a) (hr b))
  · exact fun a => (eembed (.node 7 (rep a) .nil)).trans (congrArg c (hr a))
  · exact fun a => (eembed (.node 8 (rep a) .nil)).trans (congrArg d (hr a))

variable {M : Type u} {N : Type v} [Lattice M] [BoundedOrder M] [Lattice N] [BoundedOrder N]
    {f : M → N} {A : M → M → M} {r s : M → M} {T : N → N → N} {c d : N → N}

theorem resT (P : Pres f A r s T c d) (e : M) (h : IsTNormOn ⊥ (f e) T) : IsTNormOn ⊥ e A := by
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
  · intro x y z hx hy hz hxy
    apply (P.ord _ _).mp
    simp only [P.mul]
    exact j _ _ _ (lift _ hx) (lift _ hy) (lift _ hz) ((P.ord _ _).mpr hxy)
  · intro x hx
    apply P.inj
    rw [P.mul]
    exact n _ (lift _ hx)

theorem resInt (P : Pres f A r s T c d) (z : M → M) (g : N → N)
    (hz : ∀ x, f (z x) = g (f x)) (h : IsInteriorOperator g) : IsInteriorOperator z := by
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

theorem reduceOne : Audit.A9788s1.claim_1.{u} → Audit.A9788s1.claim_1.{v} := by
  intro h L _ _ e T c d hb ht t p q w g j
  refine ⟨g, ?_⟩
  intro x y ix iy
  obtain ⟨M, lm, bm, f, A, r, s, a, b, z, P, rfl, rfl, rfl⟩ :=
    getModel.{u,v} e x y T c d
  have hb' : a ≠ ⊥ := fun i => hb ((congrArg f i).trans P.lo)
  have ht' : a ≠ ⊤ := fun i => ht ((congrArg f i).trans P.hi)
  have w' (l : M) (i : l ∉ Set.Icc ⊥ a) : s l ≤ r l := by
    apply (P.ord _ _).mp
    rw [P.snd,P.fst]
    exact w _ (fun m => i ⟨bot_le,(P.ord _ _).mp m.2⟩)
  have m (l k : M) : f (th31U a A r s l k) = th31U (f a) T c d (f l) (f k) := by
    have hh (u : M) : f u < ⊤ ↔ u < ⊤ := by rw [← P.hi, P.st]
    simp only [th31U,apply_ite f,Set.mem_Icc,Set.mem_Ioo,Set.mem_Ico,bot_le,true_and,
      Set.mem_union,Ie,Set.mem_setOf_eq,Parallel,P.ord,P.st,hh,P.inj.eq_iff,P.mul,
      P.join,P.meet,P.fst,P.snd,P.hi]
  have g' := resUni P a _ _ m g
  have endp := h M a A r s hb' ht' (resT P _ t)
      (resInt P _ _ P.fst p) (resInt P _ _ P.snd q) w' g'
  have hi' (u : M) (i : u ∈ Set.Ioo a ⊤) : f u ∈ Set.Ioo (f a) ⊤ :=
    ⟨(P.st _ _).mpr i.1, P.hi ▸ (P.st _ _).mpr i.2⟩
  have fin : InUmaxStar a (th31U a A r s) := by
    apply endp
    rcases j with j | j
    · exact Or.inl (resSmall P a j)
    · refine Or.inr ?_
      intro l k i t'
      have v := j _ _ (hi' _ i) (hi' _ t')
      simpa only [Parallel,P.ord] using v
  rw [← m, fin.2 b z ⟨bot_le, (P.st _ _).mp ix.2⟩ ⟨(P.st _ _).mp iy.1,le_top⟩]

theorem solution : Audit.A9788.claim_1 ↔ Audit.A9788s1.claim_1.{u} :=
  normalizeOne.trans ⟨reduceOne.{0,u},reduceOne.{u,0}⟩

end Sub.S9788s1
