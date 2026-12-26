import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9821

open Set
open scoped Classical

variable {L : Type} [Lattice L]

def modularLaw (L : Type) [Lattice L] : Prop :=
  ∀ a b c : L, b ≤ a → a ⊓ (b ⊔ c) = b ⊔ (a ⊓ c)

abbrev Bin (L : Type) := L → L → L

def J (q : L) := ∀ x y, x ⊔ y = q → x = q ∨ y = q

def M (q : L) := ∀ x y, x ⊓ y = q → x = q ∨ y = q

def distributive (L : Type) [Lattice L] :=
  ∀ x a b : L, x ⊓ (a ⊔ b) = (x ⊓ a) ⊔ (x ⊓ b)

structure Chart (n : ℕ) where
  base : Fin n
  peak : Fin n
  le : Fin n → Fin n → Bool
  j : Bin (Fin n)
  m : Bin (Fin n)
  single : ∀ x, le x x ∧ le base x ∧ le x peak
  pairs : ∀ x y, (le x y → le y x → x = y) ∧
    le x (j x y) ∧ le y (j x y) ∧ le (m x y) x ∧ le (m x y) y
  trans : ∀ x y z, le x y → le y z → le x z
  upper : ∀ x y z, le x z → le y z → le (j x y) z
  lower : ∀ x y z, le x y → le x z → le x (m y z)

variable {N : ℕ}

structure Dot (C : Chart N) where
  id : Fin N
  deriving DecidableEq

variable {C : Chart N}

theorem dot_inj : Function.Injective (Dot.id (C:=C)) := by rintro ⟨x⟩ ⟨y⟩ e;cases e;rfl

instance chartLat : Lattice (Dot C) where
  le x y := C.le x.id y.id
  le_refl x := (C.single _).1
  le_trans _ _ _ := C.trans _ _ _
  le_antisymm _ _ h g := dot_inj ((C.pairs _ _).1 h g)
  sup x y := ⟨C.j x.id y.id⟩
  le_sup_left _ _ := (C.pairs _ _).2.1
  le_sup_right _ _ := (C.pairs _ _).2.2.1
  sup_le _ _ _ := C.upper _ _ _
  inf x y := ⟨C.m x.id y.id⟩
  inf_le_left _ _ := (C.pairs _ _).2.2.2.1
  inf_le_right _ _ := (C.pairs _ _).2.2.2.2
  le_inf _ _ _ := C.lower _ _ _

instance chartBounds : BoundedOrder (Dot C) where
  top := ⟨C.peak⟩
  bot := ⟨C.base⟩
  le_top _ := (C.single _).2.2
  bot_le _ := (C.single _).2.1

instance chartFinite : Finite (Dot C) := Finite.of_injective Dot.id dot_inj

theorem chartMod (C : Chart N)
    (h : ∀ a b c, C.le b a → C.m a (C.j b c) = C.j b (C.m a c)) :
    modularLaw (Dot C) := fun _ _ _ e => dot_inj (h _ _ _ e)

structure Positions (L : Type) where
  hor : L → ℝ
  ht : L → ℝ

def segment (p : Positions L) (a b : L) (t u : ℝ) :=
  (a = b ∨ a ⋖ b) ∧ ∃ r : ℝ, r ∈ Icc (0 : ℝ) 1 ∧
    t = p.ht a + r * (p.ht b - p.ht a) ∧ u = p.hor a + r * (p.hor b - p.hor a)

def straight (p : Positions L) :=
  StrictMono p.ht ∧ ∀ a b c d t u, segment p a b t u → segment p c d t u →
    a = c ∨ a = d ∨ b = c ∨ b = d

def planar (L : Type) [Lattice L] := ∃ p : Positions L, straight p

def traceBetween (p : Positions L) (a b : L) (f : ℝ → ℝ) :=
  Continuous f ∧ f (p.ht a) = p.hor a ∧ f (p.ht b) = p.hor b ∧
    ∀ t ∈ Icc (p.ht a) (p.ht b), ∃ x y, a ≤ x ∧ y ≤ b ∧ segment p x y t (f t)

noncomputable def splice (p : Positions L) (x : L) (f g : ℝ → ℝ) : ℝ → ℝ :=
  fun t => if t ≤ p.ht x then f t else g t

variable {p : Positions L} {u v w : L} {f₁ f₂ : ℝ → ℝ}

theorem traceJoin (d : straight p) (l : u ≤ v) (r : v ≤ w)
    (f : traceBetween p u v f₁) (g : traceBetween p v w f₂) :
    traceBetween p u w (splice p v f₁ f₂) := by
  refine ⟨continuous_if_le continuous_id continuous_const f.1.continuousOn g.1.continuousOn
    (fun t e => ?_),?_,?_,?_⟩
  · change t = p.ht v at e
    rw [e,f.2.2.1,g.2.1]
  · simp [splice,d.1.monotone l,f.2.1]
  · unfold splice
    split
    · next h =>
      have e := le_antisymm h (d.1.monotone r)
      rw [e,f.2.2.1,← g.2.1,← e,g.2.2.1]
    · exact g.2.2.1
  · intro t ht
    unfold splice
    split
    · next h =>
      obtain ⟨x,y,a,b,c⟩ := f.2.2.2 t ⟨ht.1,h⟩
      exact ⟨x,y,a,b.trans r,c⟩
    · next h =>
      obtain ⟨x,y,a,b,c⟩ := g.2.2.2 t ⟨le_of_not_ge h,ht.2⟩
      exact ⟨x,y,l.trans a,b,c⟩

theorem traceEdge (d : straight p) (h : u ⋖ v) : ∃ f, traceBetween p u v f := by
  let s (t : ℝ) := (t - p.ht u) / (p.ht v - p.ht u)
  have pos := sub_pos.mpr (d.1 h.1)
  refine ⟨fun t => p.hor u + s t * (p.hor v - p.hor u),?_,?_,?_,?_⟩
  · unfold s
    fun_prop
  · simp [s]
  · simp [s,div_self pos.ne']
  · intro t h'
    refine ⟨u,v,le_rfl,le_rfl,Or.inr h,s t,⟨div_nonneg (sub_nonneg.mpr h'.1) pos.le,
      (div_le_one pos).mpr (sub_le_sub h'.2 le_rfl)⟩,?_,rfl⟩
    unfold s
    rw [div_mul_cancel₀ _ pos.ne']
    ring

theorem traceExist [Finite L] (d : straight p) (h : u ≤ v) : ∃ f, traceBetween p u v f := by
  induction u using WellFoundedGT.induction with
  | ind u ih =>
    rcases h.eq_or_lt with e|l
    · subst v
      refine ⟨fun _ => p.hor u,continuous_const,rfl,rfl,?_⟩
      intro t ht
      exact ⟨u,u,le_rfl,le_rfl,Or.inl rfl,0,by simp,by simpa using le_antisymm ht.2 ht.1,by simp⟩
    obtain ⟨z,hz,k⟩ := (Set.toFinite (Ioc u v)).exists_minimal ⟨v,l,le_rfl⟩
    have c : u ⋖ z := ⟨hz.1,fun x hx xz => xz.not_ge (k ⟨hx,xz.le.trans hz.2⟩ xz.le)⟩
    obtain ⟨f,hf⟩ := traceEdge d c
    obtain ⟨g,hg⟩ := ih z c.1 hz.2
    exact ⟨_,traceJoin d c.le hz.2 hf hg⟩

def endpointOutside (p : Positions L) (right : Bool) (x : L) :=
  ∀ a b h, segment p a b (p.ht x) h → if right then h ≤ p.hor x else p.hor x ≤ h

def satChain [BoundedOrder L] (S : Set L) :=
  ⊥ ∈ S ∧ ⊤ ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x ≤ y ∨ y ≤ x) ∧
    (∀ x ∈ S, ∀ y ∈ S, x < y → (∀ z ∈ S, x < z → ¬z < y) → x ⋖ y)

def boundary [BoundedOrder L] (p : Positions L) (right : Bool) (S : Set L) :=
  satChain S ∧ ∀ x ∈ S, endpointOutside p right x

def incmp (x y : L) := ¬x ≤ y ∧ ¬y ≤ x

theorem segment_le {t z : ℝ} (h : segment p u v t z) : u ≤ v :=
  h.1.elim Eq.le CovBy.le

theorem traceVia [Finite L] (d : straight p) (l : u ≤ v) (r : v ≤ w) :
    ∃ f, traceBetween p u w f ∧ ∀ t ∈ Icc (p.ht u) (p.ht w),
      ∃ a b, u ≤ a ∧ b ≤ w ∧ segment p a b t (f t) ∧ (b ≤ v ∨ v ≤ a) := by
  obtain ⟨f,h⟩ := traceExist d l
  obtain ⟨g,k⟩ := traceExist d r
  refine ⟨_,traceJoin d l r h k,?_⟩
  intro t ht
  unfold splice
  split
  · next e =>
      obtain ⟨a,b,x,y,z⟩ := h.2.2.2 t ⟨ht.1,e⟩
      exact ⟨a,b,x,y.trans r,z,Or.inl y⟩
  · next e =>
      obtain ⟨a,b,x,y,z⟩ := k.2.2.2 t ⟨le_of_not_ge e,ht.2⟩
      exact ⟨a,b,l.trans x,y,z,Or.inr x⟩

theorem crossAt {a b : ℝ} (ab : a ≤ b) (f : Continuous f₁) (g : Continuous f₂)
    (l : f₁ a ≤ f₂ a) (r : f₂ b ≤ f₁ b) :
    ∃ t ∈ Icc a b, f₁ t = f₂ t := by
  obtain ⟨t,h,e⟩ := intermediate_value_Icc ab (f.sub g).continuousOn
    (show (0 : ℝ) ∈ Icc ((f₁ - f₂) a) ((f₁ - f₂) b) from ⟨sub_nonpos.mpr l,sub_nonneg.mpr r⟩)
  exact ⟨t,h,sub_eq_zero.mp e⟩

theorem crossing [Finite L] [BoundedOrder L] (d : straight p) {side : Bool}
    (s : endpointOutside p side u) (k : endpointOutside p side v)
    (e : u ⋖ v) (a : L) (ua : u ≤ a) (av : incmp a v)
    (b : L) (bv : b ≤ v) (bu : incmp b u) : False := by
  obtain ⟨f,hf,mf⟩ := traceVia d ua le_top
  obtain ⟨g,hg,mg⟩ := traceVia d bot_le bv
  have upu := d.1.monotone e.le
  have ub := d.1.monotone (show (⊥:L) ≤ u from bot_le)
  have vt := d.1.monotone (show v ≤ (⊤:L) from le_top)
  have meet : ∃ t ∈ Icc (p.ht u) (p.ht v), f t = g t := by
    obtain ⟨x,y,_,_,h⟩ := hg.2.2.2 _ ⟨ub,upu⟩
    obtain ⟨x',y',_,_,h'⟩ := hf.2.2.2 _ ⟨upu,vt⟩
    have i := s _ _ _ h
    have j := k _ _ _ h'
    rw [← hf.2.1] at i
    rw [← hg.2.2.1] at j
    cases side
    · exact crossAt upu hf.1 hg.1 i j
    · obtain ⟨t,ht,r⟩ := crossAt upu hg.1 hf.1 i j
      exact ⟨t,ht,r.symm⟩
  obtain ⟨t,h,r⟩ := meet
  obtain ⟨x,y,ux,_,ef,q⟩ := mf t ⟨h.1,h.2.trans vt⟩
  obtain ⟨x',y',_,yv,eg,q'⟩ := mg t ⟨ub.trans h.1,h.2⟩
  rw [r] at ef
  have cut (z : L) (xz : x ≤ z) (zy : z ≤ y) (xz' : x' ≤ z) (zy' : z ≤ y') : False := by
    rcases e.eq_or_eq (ux.trans xz) (zy'.trans yv) with rfl|rfl
    · exact q'.elim (fun l => bu.2 (zy'.trans l)) (fun l => bu.1 (l.trans xz'))
    · exact q.elim (fun l => av.2 (zy.trans l)) (fun l => av.1 (l.trans xz))
  have xy := segment_le ef
  have xy' := segment_le eg
  rcases d.2 _ _ _ _ _ _ ef eg with rfl|rfl|rfl|rfl
  · exact cut _ le_rfl xy le_rfl xy'
  · exact cut _ le_rfl xy xy' le_rfl
  · exact cut _ xy le_rfl le_rfl xy'
  · exact cut _ xy le_rfl xy' le_rfl

def doubleIrr (a : L) := J a ∧ M a

theorem avoidTop (e : u ⋖ v) (n : ¬ M u) : ∃ a, u ≤ a ∧ incmp a v := by
  unfold M at n
  push Not at n
  obtain ⟨x,y,h,p',q⟩ := n
  have pick (a : L) (l : u ≤ a) (ne : a ≠ u) (r : ¬ v ≤ a) : ∃ a, u ≤ a ∧ incmp a v :=
    ⟨a,l,fun g => r (e.eq_or_eq l g |>.resolve_left ne).ge,r⟩
  by_cases k : v ≤ x
  · exact pick y (h.ge.trans inf_le_right) q (fun l => e.1.not_ge ((le_inf k l).trans h.le))
  · exact pick x (h.ge.trans inf_le_left) p' k

theorem edgeRule [Finite L] [BoundedOrder L] (d : straight p) {side : Bool}
    (s : endpointOutside p side u) (k : endpointOutside p side v)
    (e : u ⋖ v) : M u ∨ J v := by
  by_contra! n
  obtain ⟨a,h,ha⟩ := avoidTop e n.1
  obtain ⟨b,l,hb⟩ := avoidTop (L:=Lᵒᵈ) (u:=OrderDual.toDual v) (v:=OrderDual.toDual u) ⟨e.1,fun _ i j => e.2 j i⟩ n.2
  exact crossing d s k e a h ha b l ⟨hb.2,hb.1⟩

def singleCorner (S : Set L) (a : L) :=
  a ∈ S ∧ doubleIrr a ∧ ∀ x ∈ S, doubleIrr x → x = a

def narrow (a : L) :=
  (∀ x y, x ≤ a → y ≤ a → x ≤ y ∨ y ≤ x) ∧ (∀ x y, a ≤ x → a ≤ y → x ≤ y ∨ y ≤ x)

theorem stepDown [Finite L] [BoundedOrder L] {S : Set L} (h : satChain S) (hv : v ∈ S)
    (ne : v ≠ ⊥) : ∃ x ∈ S, x ⋖ v := by
  obtain ⟨x,hx,g⟩ := (toFinite (S ∩ Iio v)).exists_maximal ⟨⊥,h.1,bot_lt_iff_ne_bot.mpr ne⟩
  exact ⟨x,hx.1,h.2.2.2 _ hx.1 _ hv hx.2 (fun z hz e t => e.not_ge (g ⟨hz,t⟩ e.le))⟩

theorem stepUp [Finite L] [BoundedOrder L] {S : Set L} (h : satChain S) (hu : u ∈ S)
    (ne : u ≠ ⊤) : ∃ x ∈ S, u ⋖ x := by
  obtain ⟨x,hx,g⟩ := (toFinite (S ∩ Ioi u)).exists_minimal ⟨⊤,h.2.1,lt_top_iff_ne_top.mpr ne⟩
  exact ⟨x,hx.1,h.2.2.2 _ hu _ hx.1 hx.2 (fun z hz e t => t.not_ge (g ⟨hz,e⟩ t.le))⟩

theorem belowCover (e : u ⋖ v) (j : J v) (l : w < v) : w ≤ u := by
  rcases e.eq_or_eq (le_sup_left (b:=w)) (sup_le e.le l.le) with eq|eq
  · exact le_sup_right.trans eq.le
  · exact False.elim ((j u w eq).elim e.1.ne l.ne)

theorem aboveCover (e : u ⋖ v) (j : M u) (l : u < w) : v ≤ w :=
  belowCover (L:=Lᵒᵈ) (v:=OrderDual.toDual u) (u:=OrderDual.toDual v)
    (w:=OrderDual.toDual w) ⟨e.1,fun _ i k => e.2 k i⟩ j l

theorem narrowAt [Finite L] [BoundedOrder L] (d : straight p) {side : Bool} {S : Set L}
    (s : boundary p side S) (a : L) (c : singleCorner S a) : narrow a := by
  have jl (x : L) (hx : x ∈ S) (l : x ≤ a) : J x := by
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      by_cases b : x = ⊥
      · subst x
        exact fun y _ h => Or.inl (le_bot_iff.mp (le_sup_left.trans h.le))
      obtain ⟨z,hz,g⟩ := stepDown s.1 hx b
      have lt := g.1.trans_le l
      exact (edgeRule d (s.2 z hz) (s.2 x hx) g).resolve_left
        (fun m => lt.ne (c.2.2 z hz ⟨ih z g.1 hz lt.le,m⟩))
  have mr (x : L) (hx : x ∈ S) (l : a ≤ x) : M x := by
    induction x using WellFoundedGT.induction with
    | ind x ih =>
      by_cases b : x = ⊤
      · subst x
        exact fun y _ h => Or.inl (top_unique (h.ge.trans inf_le_left))
      obtain ⟨z,hz,g⟩ := stepUp s.1 hx b
      have lt := l.trans_lt g.1
      exact (edgeRule d (s.2 x hx) (s.2 z hz) g).resolve_right
        (fun j => lt.ne' (c.2.2 z hz ⟨j,ih z g.1 hz lt.le⟩))
  have lower (x : L) (hx : x ∈ S) (l : x ≤ a) : ∀ y ≤ x, y ∈ S := by
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro y e
      rcases e.eq_or_lt with rfl|g
      · exact hx
      obtain ⟨z,hz,k⟩ := stepDown s.1 hx (bot_lt_iff_ne_bot.mp (bot_le.trans_lt g))
      exact ih z k.1 hz (k.le.trans l) y (belowCover k (jl _ hx l) g)
  have upper (x : L) (hx : x ∈ S) (l : a ≤ x) : ∀ y ≥ x, y ∈ S := by
    induction x using WellFoundedGT.induction with
    | ind x ih =>
      intro y e
      rcases e.eq_or_lt with rfl|g
      · exact hx
      obtain ⟨z,hz,k⟩ := stepUp s.1 hx (lt_top_iff_ne_top.mp (g.trans_le le_top))
      exact ih z k.1 hz (l.trans k.le) y (aboveCover k (mr _ hx l) g)
  exact ⟨fun _ _ i j => s.1.2.2.1 _ (lower _ c.1 le_rfl _ i) _ (lower _ c.1 le_rfl _ j),
    fun _ _ i j => s.1.2.2.1 _ (upper _ c.1 le_rfl _ i) _ (upper _ c.1 le_rfl _ j)⟩

def rect (L : Type) [Lattice L] [BoundedOrder L] :=
  ∃ (p : Positions L) (l r : Set L) (a b : L),
    straight p ∧ boundary p false l ∧ boundary p true r ∧
    singleCorner l a ∧ singleCorner r b ∧
    a ≠ ⊥ ∧ a ≠ ⊤ ∧ b ≠ ⊥ ∧ b ≠ ⊤ ∧ a ⊓ b = ⊥ ∧ a ⊔ b = ⊤

def placed (C : Chart N) (H U : Fin N → ℤ) : Positions (Dot C) :=
  ⟨fun x => U x.id,fun x => H x.id⟩

structure Layered (C : Chart N) (H U : Fin N → ℤ) : Prop where
  strict : ∀ i j, C.le i j → i ≠ j → H i < H j
  uniq : ∀ i j, H i = H j → U i = U j → i = j
  step : ∀ i j, C.le i j → H i + 1 < H j → ∃ k, C.le i k ∧ C.le k j ∧ i ≠ k ∧ k ≠ j
  sorted : ∀ i j, C.le i j → H i + 1 = H j →
    ∀ k l, C.le k l → H k + 1 = H l → H i = H k → U i < U k → U j ≤ U l

variable {H U : Fin N → ℤ}

theorem Layered.rise (h : Layered C H U) {x y : Dot C} (e : x < y) : H x.id < H y.id :=
  h.strict _ _ e.le (fun q => e.ne (dot_inj q))

theorem Layered.unit (h : Layered C H U) {x y : Dot C} (e : x ⋖ y) :
    H x.id + 1 = H y.id := by
  have l := h.rise e.1
  by_contra n
  obtain ⟨k,xk,ky,i,j⟩ := h.step _ _ e.le (by omega)
  rcases e.eq_or_eq (c:=⟨k⟩) xk ky with r|r
  · exact i (congrArg Dot.id r.symm)
  · exact j (congrArg Dot.id r)

def interiorArc (H U : Fin N → ℤ) (x y : Dot C) (t z : ℝ) :=
  x ⋖ y ∧ ∃ r : ℝ, 0 < r ∧ r < 1 ∧ t = ↑(H x.id) + r ∧
    z = (1-r) * ↑(U x.id) + r * ↑(U y.id)

theorem Layered.classify (h : Layered C H U) {x y : Dot C} {t z : ℝ}
    (s : segment (placed C H U) x y t z) :
    (∃ a, (a = x ∨ a = y) ∧ t = ↑(H a.id) ∧ z = ↑(U a.id)) ∨ interiorArc H U x y t z := by
  obtain ⟨e,r,⟨l,u⟩,ht,hz⟩ := s
  simp only [placed] at ht hz
  rcases e with rfl|e
  · left
    exact ⟨x,Or.inl rfl,by simpa using ht,by simpa using hz⟩
  rcases l.eq_or_lt with e0|l
  · subst r
    exact Or.inl ⟨x,Or.inl rfl,by simpa using ht,by simpa using hz⟩
  rcases u.eq_or_lt with e1|u
  · subst r
    exact Or.inl ⟨y,Or.inr rfl,by linarith,by linarith⟩
  right
  refine ⟨e,r,l,u,?_,?_⟩
  · rw [← h.unit e,Int.cast_add,Int.cast_one] at ht
    linarith
  · linarith

theorem arcNoVertex {x y : Dot C} {t z : ℝ} (h : interiorArc H U x y t z)
    (i : ℤ) : t ≠ (i : ℝ) := by
  obtain ⟨_,r,l,u,e,_⟩ := h
  intro g
  have a : H x.id < i := by exact_mod_cast (show (H x.id:ℝ) < i by linarith)
  have b : i < H x.id + 1 := by exact_mod_cast (show (i:ℝ) < H x.id + (1:ℝ) by linarith)
  omega

theorem Layered.sameArc (h : Layered C H U) {a b c d : Dot C} {t z : ℝ}
    (f : interiorArc H U a b t z) (g : interiorArc H U c d t z) : a = c := by
  obtain ⟨e,r,r0,r1,v,x⟩ := f
  obtain ⟨k,s,s0,s1,w,y⟩ := g
  have i : H a.id < H c.id + 1 := by
    exact_mod_cast (show (H a.id:ℝ) < H c.id + (1:ℝ) by linarith)
  have j : H c.id < H a.id + 1 := by
    exact_mod_cast (show (H c.id:ℝ) < H a.id + (1:ℝ) by linarith)
  have l : H a.id = H c.id := by omega
  rw [l] at v
  have eq : s = r := by linarith
  subst s
  rcases lt_trichotomy (U a.id) (U c.id) with p|p|p
  · have q := h.sorted _ _ e.le (h.unit e) _ _ k.le (h.unit k) l p
    have one := mul_lt_mul_of_pos_left (show (U a.id:ℝ) < U c.id by exact_mod_cast p)
      (show 0 < 1 - r by linarith)
    have two := mul_le_mul_of_nonneg_left (show (U b.id:ℝ) ≤ U d.id by exact_mod_cast q) r0.le
    linarith
  · exact dot_inj (h.uniq _ _ l p)
  · have q := h.sorted _ _ k.le (h.unit k) _ _ e.le (h.unit e) l.symm p
    have one := mul_lt_mul_of_pos_left (show (U c.id:ℝ) < U a.id by exact_mod_cast p)
      (show 0 < 1 - r by linarith)
    have two := mul_le_mul_of_nonneg_left (show (U d.id:ℝ) ≤ U b.id by exact_mod_cast q) r0.le
    linarith

theorem Layered.draws (h : Layered C H U) : straight (placed C H U) := by
  constructor
  · intro a b e
    change (H a.id:ℝ) < H b.id
    exact_mod_cast h.rise e
  intro a b c d t u e f
  rcases h.classify e with ⟨x,i,l,r⟩|i <;> rcases h.classify f with ⟨y,j,s,t'⟩|j
  · have g : H x.id = H y.id := by exact_mod_cast l.symm.trans s
    have k : U x.id = U y.id := by exact_mod_cast r.symm.trans t'
    have eq := dot_inj (C:=C) (h.uniq _ _ g k)
    rcases i with rfl|rfl <;> rcases j with rfl|rfl <;> tauto
  · exact False.elim (arcNoVertex j _ l)
  · exact False.elim (arcNoVertex i _ s)
  · exact Or.inl (h.sameArc i j)

theorem biChart (C : Chart N) (a : Dot C) :
    doubleIrr a ↔ ((∀ x y, C.j x y = a.id → x = a.id ∨ y = a.id) ∧
      (∀ x y, C.m x y = a.id → x = a.id ∨ y = a.id)) := by
  constructor
  · rintro ⟨j,m⟩
    constructor
    · intro x y e
      exact (j ⟨x⟩ ⟨y⟩ (dot_inj e)).imp (congrArg Dot.id) (congrArg Dot.id)
    · intro x y e
      exact (m ⟨x⟩ ⟨y⟩ (dot_inj e)).imp (congrArg Dot.id) (congrArg Dot.id)
  · rintro ⟨j,m⟩
    exact ⟨fun _ _ e => (j _ _ (congrArg Dot.id e)).imp (fun h => dot_inj h) (fun h => dot_inj h),
      fun _ _ e => (m _ _ (congrArg Dot.id e)).imp (fun h => dot_inj h) (fun h => dot_inj h)⟩

def fig3 : Chart 10 where
  base := 0
  peak := 9
  le x y := Nat.testBit (![1023,1018,1012,936,1008,928,832,640,768,512] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8,9],
    ![1,1,4,3,4,5,6,7,8,9],
    ![2,4,2,5,4,5,6,7,8,9],
    ![3,3,5,3,5,5,8,7,8,9],
    ![4,4,4,5,4,5,6,7,8,9],
    ![5,5,5,5,5,5,8,7,8,9],
    ![6,6,6,8,6,8,6,9,8,9],
    ![7,7,7,7,7,7,9,7,9,9],
    ![8,8,8,8,8,8,8,9,8,9],
    ![9,9,9,9,9,9,9,9,9,9]]
  m := ![![0,0,0,0,0,0,0,0,0,0],
    ![0,1,0,1,1,1,1,1,1,1],
    ![0,0,2,0,2,2,2,2,2,2],
    ![0,1,0,3,1,3,1,3,3,3],
    ![0,1,2,1,4,4,4,4,4,4],
    ![0,1,2,3,4,5,4,5,5,5],
    ![0,1,2,1,4,4,6,4,6,6],
    ![0,1,2,3,4,5,4,7,5,7],
    ![0,1,2,3,4,5,6,5,8,8],
    ![0,1,2,3,4,5,6,7,8,9]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

def fig3H : Fin 10 → ℤ := ![0,1,1,2,2,3,3,4,4,5]

def fig3U : Fin 10 → ℤ := ![0,-3,3,-6,0,-3,3,-6,0,-3]

theorem fig3Nice : Layered fig3 fig3H fig3U :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

def fig3plus : Chart 13 where
  base := 0
  peak := 12
  le x y := Nat.testBit (![8191,6650,6644,6568,6640,6560,4416,4224,4352,7152,7664,6144,4096] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8,9,10,11,12],
    ![1,1,4,3,4,5,6,7,8,4,4,11,12],
    ![2,4,2,5,4,5,6,7,8,4,4,11,12],
    ![3,3,5,3,5,5,8,7,8,5,5,11,12],
    ![4,4,4,5,4,5,6,7,8,4,4,11,12],
    ![5,5,5,5,5,5,8,7,8,5,5,11,12],
    ![6,6,6,8,6,8,6,12,8,6,6,12,12],
    ![7,7,7,7,7,7,12,7,12,7,7,12,12],
    ![8,8,8,8,8,8,8,12,8,8,8,12,12],
    ![9,4,4,5,4,5,6,7,8,9,4,11,12],
    ![10,4,4,5,4,5,6,7,8,4,10,11,12],
    ![11,11,11,11,11,11,12,12,12,11,11,11,12],
    ![12,12,12,12,12,12,12,12,12,12,12,12,12]]
  m := ![![0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,1,0,1,1,1,1,1,1,0,0,1,1],
    ![0,0,2,0,2,2,2,2,2,0,0,2,2],
    ![0,1,0,3,1,3,1,3,3,0,0,3,3],
    ![0,1,2,1,4,4,4,4,4,9,10,4,4],
    ![0,1,2,3,4,5,4,5,5,9,10,5,5],
    ![0,1,2,1,4,4,6,4,6,9,10,4,6],
    ![0,1,2,3,4,5,4,7,5,9,10,5,7],
    ![0,1,2,3,4,5,6,5,8,9,10,5,8],
    ![0,0,0,0,9,9,9,9,9,9,0,9,9],
    ![0,0,0,0,10,10,10,10,10,0,10,10,10],
    ![0,1,2,3,4,5,4,5,5,9,10,11,11],
    ![0,1,2,3,4,5,6,7,8,9,10,11,12]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

def fig3plusH : Fin 13 → ℤ := ![0,1,1,2,2,3,3,4,4,1,1,4,5]

def fig3plusU : Fin 13 → ℤ := ![0,-3,3,-6,0,-3,3,-6,0,-1,1,-3,-3]

theorem fig3plusNice : Layered fig3plus fig3plusH fig3plusU :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem nonrectangle (C : Chart N)
    (h : ¬ ∃ i,
      (∀ x y, C.le x i → C.le y i → C.le x y ∨ C.le y x) ∧
      (∀ x y, C.le i x → C.le i y → C.le x y ∨ C.le y x)) :
    ¬ rect (Dot C) := by
  rintro ⟨p,l,_,a,_,d,s,_,k,_⟩
  have n := narrowAt d s a k
  exact h ⟨a.id,fun x y => n.1 ⟨x⟩ ⟨y⟩,fun x y => n.2 ⟨x⟩ ⟨y⟩⟩

lemma cover_by_level {c : Chart N} {h u : Fin N → ℤ} (d : Layered c h u) (x y : Dot c) :
    x ⋖ y ↔ c.le x.id y.id = true ∧ h x.id + 1 = h y.id := by
  constructor
  · intro e
    exact ⟨e.le,d.unit e⟩
  rintro ⟨a,b⟩
  refine ⟨lt_of_le_of_ne a ?_,?_⟩
  · intro e
    rw [e] at b
    omega
  · intro z e f
    have p := d.rise e
    have q := d.rise f
    omega

-- Number the white vertices of S by height, then left to right. Their
-- copies in S⁺ keep the same indices except for the top (9 becomes 12).
-- Indices 9,10 in S⁺ are the lower black vertices, 11 the upper one.
def arcsS : List (Fin 10 × Fin 10) :=
  [(0,1),(0,2),(1,3),(1,4),(2,4),(3,5),(4,5),(4,6),(5,7),(5,8),(6,8),(7,9),(8,9)]

def arcsPlus : List (Fin 13 × Fin 13) :=
  [(0,1),(0,2),(0,9),(0,10),(1,3),(1,4),(2,4),(3,5),(4,5),(4,6),(5,7),(5,8),
   (5,11),(6,8),(7,12),(8,12),(9,4),(10,4),(11,12)]

lemma pictureS : ∀ x y : Dot fig3, x ⋖ y ↔ (x.id,y.id) ∈ arcsS := by
  have c : ∀ i j, (fig3.le i j = true ∧ fig3H i + 1 = fig3H j) ↔ (i,j) ∈ arcsS := by
    decide +kernel
  exact fun x y => (cover_by_level fig3Nice x y).trans (c x.id y.id)

lemma picturePlus : ∀ x y : Dot fig3plus, x ⋖ y ↔ (x.id,y.id) ∈ arcsPlus := by
  have c : ∀ i j, (fig3plus.le i j = true ∧ fig3plusH i + 1 = fig3plusH j) ↔
      (i,j) ∈ arcsPlus := by decide +kernel
  exact fun x y => (cover_by_level fig3plusNice x y).trans (c x.id y.id)

-- [REPAIR] Extra verification data: give both complete lists of covers before the conclusions at L714 and L725.
def claim_1 : Prop :=
  (∀ x y : Dot fig3, x ⋖ y ↔ (x.id,y.id) ∈ arcsS) ∧
  (∀ x y : Dot fig3plus, x ⋖ y ↔ (x.id,y.id) ∈ arcsPlus) ∧
  planar (Dot fig3) ∧ distributive (Dot fig3) ∧ ¬rect (Dot fig3) ∧
  planar (Dot fig3plus) ∧ modularLaw (Dot fig3plus) ∧ ¬rect (Dot fig3plus)

theorem prove_claim_1 : claim_1 := by
  have d : ∀ x y z, fig3.m x (fig3.j y z) = fig3.j (fig3.m x y) (fig3.m x z) := by decide +kernel
  exact ⟨pictureS,picturePlus,⟨_,fig3Nice.draws⟩,fun _ _ _ => dot_inj (d _ _ _),nonrectangle _ (by decide +kernel),
    ⟨_,fig3plusNice.draws⟩,chartMod _ (by decide +kernel),nonrectangle _ (by decide +kernel)⟩

def fiveCovers (m x y z t : L) :=
  m ⋖ x ∧ m ⋖ y ∧ m ⋖ z ∧ x ⋖ t ∧ y ⋖ t ∧ z ⋖ t ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

theorem pointSegment (p : Positions L) (a : L) : segment p a a (p.ht a) (p.hor a) :=
  ⟨Or.inl rfl,0,by simp,by simp,by simp⟩

def eye (p : Positions L) (x : L) :=
  doubleIrr x ∧ (∀ s, ¬endpointOutside p s x) ∧ ∃ m y z t, fiveCovers m x y z t

theorem layerCov (d : Layered C H U) (i j : Fin N) (a : C.le i j) (b : H i + 1 = H j) :
    (⟨i⟩ : Dot C) ⋖ ⟨j⟩ := by
  refine ⟨lt_of_le_of_ne a ?_,?_⟩
  · intro e
    have t : i = j := congrArg Dot.id e
    subst j
    omega
  · intro z u v
    have l' : H i < H z.id := d.rise u
    have r' : H z.id < H j := d.rise v
    omega

theorem betweenDots (i j v : Fin N) (a : H i = H j) (b : H i = H v)
    (l' : U j < U i) (r' : U i < U v) :
    ∀ s, ¬endpointOutside (placed C H U) s ⟨i⟩ := by
  have f (t : Fin N) (m : H i = H t) :
      segment (placed C H U) ⟨t⟩ ⟨t⟩ ((placed C H U).ht ⟨i⟩) ((placed C H U).hor ⟨t⟩) := by
    change segment _ _ _ (↑(H i)) _
    rw [m]
    exact pointSegment _ _
  rintro (_|_) h
  · have g := h _ _ _ (f j a)
    change (U i : ℝ) ≤ U j at g
    exact l'.not_ge (by exact_mod_cast g)
  · have g := h _ _ _ (f v b)
    change (U v : ℝ) ≤ U i at g
    exact r'.not_ge (by exact_mod_cast g)

def lift3 : Fin 10 → Fin 13 := ![0,1,2,3,4,5,6,7,8,12]

def insert3 (x : Dot fig3) : Dot fig3plus := ⟨lift3 x.id⟩

-- [REPAIR] Explicitly verify that the white copy preserves both lattice operations and all covering pairs.
def claim_2 : Prop :=
  (∀ x y, insert3 (x ⊔ y) = insert3 x ⊔ insert3 y ∧
    insert3 (x ⊓ y) = insert3 x ⊓ insert3 y ∧
    (insert3 x ⋖ insert3 y ↔ x ⋖ y)) ∧
  let p := placed fig3plus fig3plusH fig3plusU
  straight p ∧ eye p ⟨9⟩ ∧ eye p ⟨10⟩ ∧ eye p ⟨11⟩ ∧
  fiveCovers (L:=Dot fig3plus) ⟨0⟩ ⟨9⟩ ⟨1⟩ ⟨2⟩ ⟨4⟩ ∧
  fiveCovers (L:=Dot fig3plus) ⟨0⟩ ⟨10⟩ ⟨1⟩ ⟨2⟩ ⟨4⟩ ∧
  fiveCovers (L:=Dot fig3plus) ⟨5⟩ ⟨11⟩ ⟨7⟩ ⟨8⟩ ⟨12⟩ ∧
  (∀ x y, insert3 x ≤ insert3 y ↔ x ≤ y) ∧
  (∀ x : Dot fig3plus, x ∈ range insert3 ↔ x.id ≠ 9 ∧ x.id ≠ 10 ∧ x.id ≠ 11)

theorem prove_claim_2 : claim_2 := by
  constructor
  · have c : ∀ i j, lift3 (fig3.j i j) = fig3plus.j (lift3 i) (lift3 j) ∧
        lift3 (fig3.m i j) = fig3plus.m (lift3 i) (lift3 j) ∧
        ((lift3 i,lift3 j) ∈ arcsPlus ↔ (i,j) ∈ arcsS) := by decide +kernel
    intro x y
    obtain ⟨a,b,d⟩ := c x.id y.id
    exact ⟨dot_inj a,dot_inj b,(picturePlus _ _).trans (d.trans (pictureS _ _).symm)⟩
  have cov := layerCov fig3plusNice
  have u : fiveCovers (L:=Dot fig3plus) ⟨0⟩ ⟨9⟩ ⟨1⟩ ⟨2⟩ ⟨4⟩ :=
    ⟨cov 0 9 rfl rfl,cov 0 1 rfl rfl,cov 0 2 rfl rfl,cov 9 4 rfl rfl,cov 1 4 rfl rfl,
      cov 2 4 rfl rfl,by decide +kernel,by decide +kernel,by decide +kernel⟩
  have v : fiveCovers (L:=Dot fig3plus) ⟨0⟩ ⟨10⟩ ⟨1⟩ ⟨2⟩ ⟨4⟩ :=
    ⟨cov 0 10 rfl rfl,cov 0 1 rfl rfl,cov 0 2 rfl rfl,cov 10 4 rfl rfl,cov 1 4 rfl rfl,
      cov 2 4 rfl rfl,by decide +kernel,by decide +kernel,by decide +kernel⟩
  have w : fiveCovers (L:=Dot fig3plus) ⟨5⟩ ⟨11⟩ ⟨7⟩ ⟨8⟩ ⟨12⟩ :=
    ⟨cov 5 11 rfl rfl,cov 5 7 rfl rfl,cov 5 8 rfl rfl,cov 11 12 rfl rfl,cov 7 12 rfl rfl,
      cov 8 12 rfl rfl,by decide +kernel,by decide +kernel,by decide +kernel⟩
  have d := betweenDots (C:=fig3plus) (H:=fig3plusH) (U:=fig3plusU)
  have q : ∀ i j, fig3plus.le (lift3 i) (lift3 j) ↔ fig3.le i j := by decide +kernel
  have z : ∀ i, (∃ k, lift3 k = i) ↔ i ≠ 9 ∧ i ≠ 10 ∧ i ≠ 11 := by decide +kernel
  refine ⟨fig3plusNice.draws,
    ⟨(biChart _ _).mpr (by decide +kernel),d 9 1 2 rfl rfl (by decide +kernel) (by decide +kernel),_,_,_,_,u⟩,
    ⟨(biChart _ _).mpr (by decide +kernel),d 10 1 2 rfl rfl (by decide +kernel) (by decide +kernel),_,_,_,_,v⟩,
    ⟨(biChart _ _).mpr (by decide +kernel),d 11 7 8 rfl rfl (by decide +kernel) (by decide +kernel),_,_,_,_,w⟩,
    u,v,w,fun x y => q x.id y.id,?_⟩
  intro x
  rw [← z]
  exact ⟨fun ⟨a,h⟩ => ⟨a.id,congrArg Dot.id h⟩,fun ⟨i,h⟩ => ⟨⟨i⟩,dot_inj h⟩⟩

end Audit.A9821
