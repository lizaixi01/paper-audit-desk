import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9817

def related {L : Type} [LE L] (x y : L) : Prop := x ≤ y ∨ y ≤ x

def properPart (A : Set EReal) (x a : EReal) : Prop :=
  x ∈ A ∧ a ∈ A ∧ x ≠ 0 ∧ a ≠ 0 ∧ ∃ b ∈ A, x = a + b ∧ 0 < a * b

def upInv {L : Type} [Lattice L] (f : L → EReal) (r : EReal → L) : Prop :=
  Function.LeftInverse r f ∧ ∀ t, t ∉ Set.range f → IsGLB {x | t < f x} (r t)

def downInv {L : Type} [Lattice L] (f : L → EReal) (r : EReal → L) : Prop :=
  Function.LeftInverse r f ∧ ∀ t, t ∉ Set.range f → IsLUB {x | t < f x} (r t)

def inUp (v t : EReal) : Prop := 0 ≤ t ∧ t ≤ v

def inDown (v t : EReal) : Prop := v ≤ t ∧ t ≤ 0

def pairUp (v x y : EReal) : Prop :=
  (inUp v x ∧ inUp v y) ∨ (x ≤ 0 ∧ y ≤ 0)

def pairDown (v x y : EReal) : Prop :=
  (inDown v x ∧ inDown v y) ∨ (0 ≤ x ∧ 0 ≤ y)

def upClosure {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (a : L) : Prop :=
  ∀ x y, pairUp (f a) (f x) (f y) →
    min (f x + f y) (f a) ∈ Set.range f ∨ min (f x + f y) (f a) < f ⊥

def downClosure {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (a : L) : Prop :=
  ∀ x y, pairDown (f a) (f x) (f y) →
    max (f x + f y) (f a) ∈ Set.range f ∨ f ⊥ < max (f x + f y) (f a)

def commonTest {L : Type} [LE L] (f : L → EReal) (D : EReal → EReal → Prop) : Prop :=
  ∀ x y, D (f x) (f y) → (∃ z, properPart (Set.range f) (f x) (f z) ∧
    properPart (Set.range f) (f y) (f z)) → related x y

def upCross {L : Type} [LT L] (f : L → EReal) (b a : L) [LE L] : Prop :=
  ∀ x y, f x < 0 → 0 < f y → f y ≤ f a → x < b → related x y

def downCross {L : Type} [LT L] (f : L → EReal) (b a : L) [LE L] : Prop :=
  ∀ x y, f a ≤ f x → f x < 0 → 0 < f y → b < y → related x y

def upCmp {L : Type} [LE L] (f : L → EReal) (a : L) : Prop :=
  ∀ x y, (f a ≤ f x ∧ f x < f y) ∨ (f x < 0 ∧ 0 < f a ∧ f a ≤ f y) → related x y

def downCmp {L : Type} [LE L] (f : L → EReal) (a : L) : Prop :=
  ∀ x y, (f x ≤ f a ∧ f y < f x) ∨ (f x ≤ f a ∧ f a < 0 ∧ 0 < f y) → related x y

def upSumCmp {L : Type} [LE L] (f : L → EReal) (a : L) : Prop :=
  ∀ x y, 0 < f x → f x < f a → 0 < f y → f y < f a → 0 < f x + f y →
    f x + f y ≤ f a → ∀ z, f z = f x + f y → related z a

def downSumCmp {L : Type} [LE L] (f : L → EReal) (a : L) : Prop :=
  ∀ x y, f a < f x → f x < 0 → f a < f y → f y < 0 → f a ≤ f x + f y →
    f x + f y < 0 → ∀ z, f z = f x + f y → related z a

def upAssumptions {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (b a c : L) : Prop :=
  b ≤ a ∧ a ≤ c ∧ Function.Injective f ∧ Monotone f ∧ f b = 0 ∧ upClosure f a ∧
  commonTest f (pairUp (f a)) ∧ upCross f b a ∧ upCmp f a ∧ upSumCmp f a

def downAssumptions {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (b a c : L) : Prop :=
  b ≤ a ∧ a ≤ c ∧ Function.Injective f ∧ Antitone f ∧ f b = 0 ∧ downClosure f a ∧
  commonTest f (pairDown (f a)) ∧ downCross f b a ∧ downCmp f a ∧ downSumCmp f a

def faSet {L : Type} [LE L] (f : L → EReal) (a : L) : Set EReal :=
  {t | ∃ x, f x = t ∧ 0 < f x ∧ f x < f a ∧ ¬ related x a}

def gaSet {L : Type} [LE L] (f : L → EReal) (a : L) : Set EReal :=
  {t | ∃ x, f x = t ∧ f a < f x ∧ f x < 0 ∧ ¬ related x a}

def mixUp {L : Type} [LE L] (f : L → EReal) (a x y : L) : Prop :=
  (f a < f x ∧ inUp (f a) (f y)) ∨ (inUp (f a) (f x) ∧ f a < f y) ∨
  (inUp (f a) (f x) ∧ f y ∈ faSet f a) ∨ (f x ∈ faSet f a ∧ inUp (f a) (f y))

def mixDown {L : Type} [LE L] (f : L → EReal) (a x y : L) : Prop :=
  (f x < f a ∧ inDown (f a) (f y)) ∨ (inDown (f a) (f x) ∧ f y < f a) ∨
  (inDown (f a) (f x) ∧ f y ∈ gaSet f a) ∨ (f x ∈ gaSet f a ∧ inDown (f a) (f y))

def highPair (v w x y : EReal) : Prop := v < x ∧ v < y ∧ (w < x ∨ w < y)

def lowPair (v w x y : EReal) : Prop := x < v ∧ y < v ∧ (x < w ∨ y < w)

theorem hasBothInverses {L : Type} [CompleteLattice L] {f : L → EReal}
    (hi : Function.Injective f) : (∃ r, upInv f r) ∧ ∃ r, downInv f r := by
  classical
  constructor
  · refine ⟨fun t ↦ if ht : ∃ y, f y = t then Classical.choose ht else sInf {x | t < f x},
      ?_, ?_⟩
    · intro x
      have hx : ∃ y, f y = f x := ⟨x, rfl⟩
      simp only [dite_eq_left hx]
      exact hi (Classical.choose_spec hx)
    · intro t ht
      change ¬ ∃ x, f x = t at ht
      simp only [dite_eq_right ht]
      exact isGLB_sInf _
  · refine ⟨fun t ↦ if ht : ∃ y, f y = t then Classical.choose ht else sSup {x | t < f x},
      ?_, ?_⟩
    · intro x
      have hx : ∃ y, f y = f x := ⟨x, rfl⟩
      simp only [dite_eq_left hx]
      exact hi (Classical.choose_spec hx)
    · intro t ht
      change ¬ ∃ x, f x = t at ht
      simp only [dite_eq_right ht]
      exact isLUB_sSup _

def everyRow {L : Type} (s z a x y u : L) (p q r t v : Prop) : Prop :=
  (p ∨ q ∨ r ∨ t ∨ v) ∧ (p → u = s) ∧ (q → u = z) ∧ (r → u = a) ∧ (t → u = x) ∧ (v → u = y)

def upOther {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (r : EReal → L)
    (a c x y u : L) : Prop :=
  everyRow (r (f x + f y)) ⊥ a x y u
    (((f x ≤ 0 ∧ f y ≤ 0) ∨
       (inUp (f a) (f x) ∧ inUp (f a) (f y) ∧ f x + f y ≤ f a ∧ related x a ∧ related y a)) ∧
       f x + f y ∈ Set.range f)
    (f x ≤ 0 ∧ f y ≤ 0 ∧ f x + f y < f ⊥)
    ((inUp (f a) (f x) ∧ inUp (f a) (f y) ∧ f a ≤ f x + f y) ∨
     (f a ≤ f x ∧ inUp (f a) (f y)) ∨ (inUp (f a) (f x) ∧ f a ≤ f y) ∨
     (inUp (f a) (f x) ∧ f y ∈ faSet f a) ∨ (f x ∈ faSet f a ∧ inUp (f a) (f y)))
    ((f x ≤ 0 ∧ 0 ≤ f y) ∨ (f c ≤ f x ∧ f y ∈ Set.Icc (f a) (f c)) ∨
     (f x ∈ Set.Icc (f a) (f c) ∧ f y ∈ Set.Icc (f a) (f c) ∧ f x ≤ f y) ∨
     (f c ≤ f x ∧ f c ≤ f y ∧ f y ≤ f x))
    ((0 ≤ f x ∧ f y ≤ 0) ∨ (f x ∈ Set.Icc (f a) (f c) ∧ f c ≤ f y) ∨
     (f x ∈ Set.Icc (f a) (f c) ∧ f y ∈ Set.Icc (f a) (f c) ∧ f y ≤ f x) ∨
     (f c ≤ f x ∧ f c ≤ f y ∧ f x ≤ f y))

-- [REPAIR] L1039 uses both inequalities even for reversed [0,f(a)].
-- [REPAIR] L1040 extends the L193 defining predicate of F_a to decreasing f.
-- On a chain both F_a and G_a are empty. The witness is strictly below f(e₂).
def downOther {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (r : EReal → L)
    (b a c x y u : L) : Prop :=
  everyRow (r (f x + f y)) ⊥ a x y u
    (((0 ≤ f x ∧ 0 ≤ f y) ∨
       (inDown (f a) (f x) ∧ inDown (f a) (f y) ∧ f a ≤ f x + f y ∧ related x a ∧ related y a)) ∧
       f x + f y ∈ Set.range f)
    (0 ≤ f x ∧ 0 ≤ f y ∧ f ⊥ ≤ f x + f y ∧ f x + f y < ⊤)
    ((f x ∈ Set.Icc (f a) (f b) ∧ f y ≤ f a) ∨ (f x ≤ f a ∧ f y ∈ Set.Icc (f a) (f b)) ∨
     (inUp (f a) (f x) ∧ inUp (f a) (f y) ∧ related x a ∧ related y a) ∨
     (inDown (f a) (f x) ∧ f y ∈ faSet f a) ∨ (f x ∈ faSet f a ∧ inDown (f a) (f y)))
    ((0 ≤ f x ∧ f y ≤ 0) ∨ (f x ∈ Set.Icc (f c) (f a) ∧ f y ≤ f c) ∨
     (f x ∈ Set.Icc (f c) (f a) ∧ f y ∈ Set.Icc (f c) (f a) ∧ f y ≤ f x) ∨
     (f x ≤ f c ∧ f y ≤ f c ∧ f y ≤ f x))
    ((f x ≤ 0 ∧ 0 ≤ f y) ∨ (f x ≤ f c ∧ f y ∈ Set.Icc (f c) (f a)) ∨
     (f x ∈ Set.Icc (f c) (f a) ∧ f y ∈ Set.Icc (f c) (f a) ∧ f x ≤ f y) ∨
     (f x ≤ f c ∧ f y ≤ f c ∧ f x ≤ f y))

/- Check all rows, including overlapping endpoints. The final row of each
   original display is guarded by the failure of the first four. -/
def upOriginal {L : Type} [Lattice L] (f : L → EReal) (r : EReal → L)
    (a c x y u : L) : Prop :=
  let p := f x ≤ 0 ∧ f y ≤ 0
  let q := inUp (f a) (f x) ∧ inUp (f a) (f y) ∧ related x a ∧ related y a
  let g := mixUp f a x y
  let h := highPair (f a) (f c) (f x) (f y)
  everyRow (r (f x + f y)) (r (min (f x + f y) (f a))) a (r (max (f x) (f y)))
    (r (min (f x) (f y))) u p q g h (¬(p ∨ q ∨ g ∨ h))

def downOriginal {L : Type} [Lattice L] (f : L → EReal) (r : EReal → L)
    (a c x y u : L) : Prop :=
  let p := 0 ≤ f x ∧ 0 ≤ f y
  let q := inDown (f a) (f x) ∧ inDown (f a) (f y) ∧ related x a ∧ related y a
  let g := mixDown f a x y
  let h := lowPair (f a) (f c) (f x) (f y)
  everyRow (r (f x + f y)) (r (max (f x + f y) (f a))) a (r (min (f x) (f y)))
    (r (max (f x) (f y))) u p q g h (¬(p ∨ q ∨ g ∨ h))

/- The endpoints at e₁, a and e₂ can activate several rows simultaneously.
   We retain the reference formula and separate the additive and mixing
   regions before resolving the two projection rows. -/
def projRow (A C X Y : EReal) : Prop :=
  (X < 0 ∧ 0 < Y) ∨
  (C < X ∧ A < Y ∧ Y ≤ C) ∨
  (A < X ∧ X ≤ C ∧ A < Y ∧ Y ≤ C ∧ X ≤ Y) ∨
  (C < X ∧ C < Y ∧ Y ≤ X)

-- [REPAIR] The two projection rows of L1019-1026 exclude the additive
-- and mixed regions. A value exactly f(e₂) stays on the lower side,
-- in accord with L228-230. The a-row uses the strict mixed intervals
-- of L225-227, with the shared endpoint also covered by the cap test.
def upTable {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (r : EReal → L)
    (a c x y u : L) : Prop :=
  everyRow (r (f x + f y)) ⊥ a x y u
    (((f x ≤ 0 ∧ f y ≤ 0) ∨
       (inUp (f a) (f x) ∧ inUp (f a) (f y) ∧ f x + f y ≤ f a ∧ related x a ∧ related y a)) ∧
       f x + f y ∈ Set.range f)
    (f x ≤ 0 ∧ f y ≤ 0 ∧ f x + f y < f ⊥)
    ((inUp (f a) (f x) ∧ inUp (f a) (f y) ∧ f a ≤ f x + f y) ∨ mixUp f a x y)
    (projRow (f a) (f c) (f x) (f y))
    (projRow (f a) (f c) (f y) (f x))

lemma proj_region {A C X Y : EReal} (hc : A ≤ C)
    (h : projRow A C X Y) :
    (X < 0 ∧ 0 < Y) ∨ (A < X ∧ A < Y) := by
  unfold projRow at h
  grind

lemma proj_covers {A C X Y : EReal} (h : (X < 0 ∧ 0 < Y) ∨ (Y < 0 ∧ 0 < X) ∨ (A < X ∧ A < Y)) :
    projRow A C X Y ∨ projRow A C Y X := by
  unfold projRow
  grind

lemma proj_value {A C X Y : EReal} (ha : 0 ≤ A) (hc : A ≤ C)
    (h : projRow A C X Y) :
    (highPair A C X Y → max X Y = X) ∧ (¬highPair A C X Y → min X Y = X) := by
  unfold projRow at h
  unfold highPair
  constructor
  · intro hh
    exact max_eq_left (by grind)
  · intro hh
    exact min_eq_left (by grind)

lemma mid_or_mixed {L : Type} [Lattice L] [BoundedOrder L] {f : L → EReal} {b a c : L}
    (hf : upAssumptions f b a c) {x : L} (hx : inUp (f a) (f x))
    (hne : ¬related x a) : f x ∈ faSet f a := by
  obtain ⟨hb, _, hi, _, hz, _⟩ := hf
  refine ⟨x, rfl, lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_, hne⟩
  · intro h
    have : b = x := hi (hz.trans h)
    exact hne (.inl (this ▸ hb))
  · intro h
    have : x = a := hi h
    exact hne (.inl this.le)

lemma fa_info {L : Type} [Lattice L] {f : L → EReal} {x a : L}
    (hi : Function.Injective f) (h : f x ∈ faSet f a) :
    0 < f x ∧ f x < f a ∧ ¬related x a := by
  obtain ⟨y,hy,h₁,h₂,h₃⟩ := h
  rw [hi hy] at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

lemma outside_rows {L : Type} [Lattice L] [BoundedOrder L] {f : L → EReal} {b a c : L}
    (hf : upAssumptions f b a c) {x y : L}
    (hp : ¬(f x ≤ 0 ∧ f y ≤ 0)) (hg : ¬mixUp f a x y)
    (hq : ¬(inUp (f a) (f x) ∧ inUp (f a) (f y) ∧ related x a ∧ related y a)) :
    projRow (f a) (f c) (f x) (f y) ∨ projRow (f a) (f c) (f y) (f x) := by
  have hu : ¬(inUp (f a) (f x) ∧ inUp (f a) (f y)) := by
    rintro ⟨hx,hy⟩
    have he : related x a := by
      by_contra hn
      exact hg (.inr (.inr (.inr ⟨mid_or_mixed hf hx hn,hy⟩)))
    have he' : related y a := by
      by_contra hn
      exact hg (.inr (.inr (.inl ⟨hx,mid_or_mixed hf hy hn⟩)))
    exact hq ⟨hx,hy,he,he'⟩
  apply proj_covers
  have ha := hf.2.2.2.2.1.symm.trans_le (hf.2.2.2.1 hf.1)
  unfold mixUp at hg
  unfold inUp at hu hg
  grind

lemma projection_only {L : Type} [Lattice L] [BoundedOrder L] {f : L → EReal} {b a c : L}
    (hf : upAssumptions f b a c) {x y : L} (h : projRow (f a) (f c) (f x) (f y)) :
    ¬(f x ≤ 0 ∧ f y ≤ 0) ∧ ¬(inUp (f a) (f x) ∧ inUp (f a) (f y)) ∧ ¬mixUp f a x y := by
  obtain ⟨hb,hc,hi,hm,hz,_⟩ := hf
  have ha : 0 ≤ f a := hz.symm.trans_le (hm hb)
  have hu := proj_region (hm hc) h
  have hv : f x ∈ faSet f a → 0 < f x ∧ f x < f a ∧ ¬related x a := fa_info hi
  have hw : f y ∈ faSet f a → 0 < f y ∧ f y < f a ∧ ¬related y a := fa_info hi
  unfold mixUp inUp
  grind

lemma low_inv {L : Type} [Lattice L] [BoundedOrder L] {f : L → EReal} {r : EReal → L}
    (hm : Monotone f) (hr : upInv f r) {s : EReal} (hs : s < f ⊥) : r s = ⊥ := by
  have hg := hr.2 s (by
    rintro ⟨x, rfl⟩
    exact hs.not_ge (hm bot_le))
  exact bot_unique (hg.1 (show ⊥ ∈ {x | s < f x} from hs))

lemma mix_info {L : Type} [Lattice L] {f : L → EReal} {a x y : L}
    (hi : Function.Injective f) (ha : 0 ≤ f a) (hg : mixUp f a x y) :
    ¬(f x ≤ 0 ∧ f y ≤ 0) ∧
    ¬(inUp (f a) (f x) ∧ inUp (f a) (f y) ∧ related x a ∧ related y a) ∧
    ¬(f a < f x ∧ f a < f y) := by
  have hx : f x ∈ faSet f a → 0 < f x ∧ f x < f a ∧ ¬related x a := fa_info hi
  have hy : f y ∈ faSet f a → 0 < f y ∧ f y < f a ∧ ¬related y a := fa_info hi
  unfold mixUp inUp at hg
  unfold inUp
  grind

lemma low_rows {L : Type} [Lattice L] [BoundedOrder L] {f : L → EReal} {r : EReal → L}
    {b a c x y : L} (hf : upAssumptions f b a c) (hr : upInv f r)
    (hp : f x ≤ 0 ∧ f y ≤ 0) :
    ∃ u, upOriginal f r a c x y u ∧ upTable f r a c x y u := by
  obtain ⟨hb,hc,hi,hm,hz,hcl,_⟩ := hf
  have ha := hz.symm.trans_le (hm hb)
  have hsum := (add_nonpos hp.1 hp.2).trans ha
  have hmin := min_eq_left hsum
  have hzero := hcl x y (Or.inr hp)
  rw [hmin] at hzero
  have hg : ¬mixUp f a x y := fun h => (mix_info hi ha h).1 hp
  have he : f a ≤ f x + f y → r (f x + f y) = a :=
    fun h => by rw [le_antisymm hsum h, hr.1 a]
  have hlow : f x + f y < f ⊥ → r (f x + f y) = ⊥ := low_inv hm hr
  have hnc := hm hc
  refine ⟨r (f x + f y), ?_⟩
  unfold upOriginal upTable everyRow
  simp only [hp.1, hp.2, hmin, hg, highPair, projRow]
  grind

lemma mid_rows {L : Type} [Lattice L] [BoundedOrder L] {f : L → EReal} {r : EReal → L}
    {b a c x y : L} (hf : upAssumptions f b a c) (hr : upInv f r)
    (hq : inUp (f a) (f x) ∧ inUp (f a) (f y) ∧ related x a ∧ related y a)
    (hp : ¬(f x ≤ 0 ∧ f y ≤ 0)) :
    ∃ u, upOriginal f r a c x y u ∧ upTable f r a c x y u := by
  obtain ⟨hb,hc,hi,hm,hz,hcl,_⟩ := hf
  have ha := hz.symm.trans_le (hm hb)
  have hnc := hm hc
  have hg : ¬mixUp f a x y := fun h => (mix_info hi ha h).2.1 hq
  have hsum := add_nonneg hq.1.1 hq.2.1.1
  have hl := (hm (bot_le (a := b))).trans_eq hz
  have hcase := (hcl x y (Or.inl ⟨hq.1,hq.2.1⟩)).resolve_right
    (not_lt.mpr (le_min (hl.trans hsum) (hl.trans ha)))
  refine ⟨r (min (f x + f y) (f a)), ?_⟩
  unfold upOriginal upTable everyRow
  have hx₀ := hq.1.1
  have hy₀ := hq.2.1.1
  have hx := hq.1.2
  have hy := hq.2.1.2
  rcases le_total (f x + f y) (f a) with hs | hs
  · rw [min_eq_left hs] at hcase
    have he : f a ≤ f x + f y → r (f x + f y) = a :=
      fun h => by rw [le_antisymm hs h, hr.1 a]
    simp only [highPair,projRow,min_eq_left hs]
    grind
  · have he : f x + f y ≤ f a → a = r (f x + f y) :=
      fun h => by rw [le_antisymm h hs, hr.1 a]
    simp only [highPair,projRow,min_eq_right hs,hr.1 a]
    grind

lemma mixed_rows {L : Type} [Lattice L] [BoundedOrder L] {f : L → EReal} {r : EReal → L}
    {b a c x y : L} (hf : upAssumptions f b a c) (hg : mixUp f a x y) :
    ∃ u, upOriginal f r a c x y u ∧ upTable f r a c x y u := by
  have ha := hf.2.2.2.2.1.symm.trans_le (hf.2.2.2.1 hf.1)
  obtain ⟨hp,hq,hh⟩ := mix_info hf.2.2.1 ha hg
  have h₁ : ¬projRow (f a) (f c) (f x) (f y) := fun h => (projection_only hf h).2.2 hg
  have hg' : mixUp f a y x := by unfold mixUp at *; tauto
  have h₂ : ¬projRow (f a) (f c) (f y) (f x) := fun h => (projection_only hf h).2.2 hg'
  refine ⟨a, ?_⟩
  unfold upOriginal upTable everyRow highPair
  grind

lemma outside_agree {L : Type} [Lattice L] [BoundedOrder L] {f : L → EReal}
    {r : EReal → L} {b a c x y : L} (hf : upAssumptions f b a c) (hr : upInv f r)
    (hp : ¬(f x ≤ 0 ∧ f y ≤ 0)) (hg : ¬mixUp f a x y)
    (hq : ¬(inUp (f a) (f x) ∧ inUp (f a) (f y) ∧ related x a ∧ related y a)) :
    ∃ u, upOriginal f r a c x y u ∧ upTable f r a c x y u := by
  have hrw := outside_rows hf hp hg hq
  have hn : ¬(inUp (f a) (f x) ∧ inUp (f a) (f y)) := by
    rcases hrw with h | h
    · exact (projection_only hf h).2.1
    · exact fun hu => (projection_only hf h).2.1 hu.symm
  have ha := hf.2.2.2.2.1.symm.trans_le (hf.2.2.2.1 hf.1)
  have hc := hf.2.2.2.1 hf.2.1
  have hs : highPair (f a) (f c) (f x) (f y) ↔ highPair (f a) (f c) (f y) (f x) := by
    unfold highPair; tauto
  by_cases hh : highPair (f a) (f c) (f x) (f y)
  · refine ⟨r (max (f x) (f y)), ?_⟩
    have ex : projRow (f a) (f c) (f x) (f y) → r (max (f x) (f y)) = x := by
      intro h; rw [(proj_value ha hc h).1 hh, hr.1 _]
    have ey : projRow (f a) (f c) (f y) (f x) → r (max (f x) (f y)) = y := by
      intro h; rw [max_comm, (proj_value ha hc h).1 (hs.mp hh), hr.1 _]
    unfold upOriginal upTable everyRow
    grind
  · refine ⟨r (min (f x) (f y)), ?_⟩
    have ex : projRow (f a) (f c) (f x) (f y) → r (min (f x) (f y)) = x := by
      intro h; rw [(proj_value ha hc h).2 hh, hr.1 _]
    have ey : projRow (f a) (f c) (f y) (f x) → r (min (f x) (f y)) = y := by
      intro h; rw [min_comm, (proj_value ha hc h).2 (mt hs.mpr hh), hr.1 _]
    unfold upOriginal upTable everyRow
    grind

/- In fact the unmodified increasing table agrees everywhere exactly in
   the degenerate case e₁ = ⊤. This checks the printed version as well. -/
lemma printed_up_iff {L : Type} [Lattice L] [BoundedOrder L] {f : L → EReal}
    {r : EReal → L} {b a c : L} (hf : upAssumptions f b a c) (hr : upInv f r) :
    (∀ x y, ∃ u, upOriginal f r a c x y u ∧ upOther f r a c x y u) ↔ b = ⊤ := by
  obtain ⟨hb,hc,hi,hm,hz,hcl,_⟩ := hf
  have ha := hz.symm.trans_le (hm hb)
  constructor
  · intro he
    obtain ⟨u,_,h⟩ := he b a
    have hu : u = b := h.2.2.2.2.1 (.inl ⟨hz.le,ha⟩)
    have hv : u = a := h.2.2.2.1 (.inl ⟨⟨hz.ge,hm hb⟩, ⟨ha,le_rfl⟩,by rw [hz,zero_add]⟩)
    have hba := hu.symm.trans hv
    obtain ⟨v,_,h'⟩ := he b ⊤
    have hu' : v = b := h'.2.2.2.2.1 (.inl ⟨hz.le,hz.symm.trans_le (hm le_top)⟩)
    have hv' : v = ⊤ := h'.2.2.2.2.2 (.inr (.inl ⟨⟨hm hba.ge,hm (hb.trans hc)⟩, hm le_top⟩))
    exact hu'.symm.trans hv'
  · rintro rfl x y
    have hea := top_unique hb
    subst a
    have hec := top_unique hc
    subst c
    have hx := (hm (le_top (a:=x))).trans_eq hz
    have hy := (hm (le_top (a:=y))).trans_eq hz
    have hmin := min_eq_left ((add_nonpos hx hy).trans_eq hz.symm)
    have hp := hcl x y (.inr ⟨hx,hy⟩)
    rw [hmin] at hp
    have hex : 0 ≤ f x → x = ⊤ := fun h => hi ((le_antisymm hx h).trans hz.symm)
    have hey : 0 ≤ f y → y = ⊤ := fun h => hi ((le_antisymm hy h).trans hz.symm)
    have notF (z : L) : f z ∉ faSet f ⊤ := fun h =>
      (fa_info hi h).2.2 (.inl le_top)
    have hlow : f x + f y < f ⊥ → r (f x + f y) = ⊥ := low_inv hm hr
    have hu : 0 ≤ f x → r (f x + f y) = y := by
      intro h; rw [hex h,hz,zero_add,hr.1 _]
    have hv : 0 ≤ f y → r (f x + f y) = x := by
      intro h; rw [hey h,hz,add_zero,hr.1 _]
    refine ⟨r (f x + f y), ?_⟩
    simp only [upOriginal, upOther, everyRow, hx, hy, mixUp, highPair, notF,
      Set.mem_Icc, inUp, hz, not_lt.mpr hx, not_lt.mpr hy, and_true, true_and,
      false_and, and_false, or_false, true_or, not_true_eq_false, false_implies,
      imp_self]
    grind

-- [REPAIR] Auxiliary only. The revised table upTable does not occur in claim_1.
-- A second conjunct characterizes the literal upOther on the entire lattice.
def correctedClassification : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Nontrivial L] (b a c : L)
    (f : L → EReal) (r : EReal → L), upAssumptions f b a c → upInv f r →
    (∀ x y, ∃ u, upOriginal f r a c x y u ∧ upTable f r a c x y u) ∧
    ((∀ x y, ∃ u, upOriginal f r a c x y u ∧ upOther f r a c x y u) ↔ b = ⊤)

theorem correctedClassification_proof : correctedClassification := by
  intro L _ _ _ b a c f r hf hr
  refine ⟨?_, printed_up_iff hf hr⟩
  intro x y
  by_cases hp : f x ≤ 0 ∧ f y ≤ 0
  · exact low_rows hf hr hp
  by_cases hq : inUp (f a) (f x) ∧ inUp (f a) (f y) ∧ related x a ∧ related y a
  · exact mid_rows hf hr hq hp
  by_cases hg : mixUp f a x y
  · exact mixed_rows hf hg
  exact outside_agree hf hr hp hg hq

-- Literal table for the nonconstant generator from L137. All rows apply as printed.
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Nontrivial L] (b a c : L)
    (f : L → EReal) (r : EReal → L), upAssumptions f b a c → upInv f r →
    ∀ x y, ∃ u, upOriginal f r a c x y u ∧ upOther f r a c x y u

noncomputable def ascend (x : Fin 6) : EReal := (((x.val : ℝ) - 1) : ℝ)

lemma asc_strict : StrictMono ascend := by
  intro x y h
  apply EReal.coe_lt_coe_iff.mpr
  exact sub_lt_sub_right (by exact_mod_cast (show x.val < y.val from h)) _

lemma asc_close : upClosure ascend 2 := by
  intro x y _
  rcases le_total (ascend 2) (ascend x + ascend y) with h | h
  · exact Or.inl ⟨2, (min_eq_right h).symm⟩
  rw [min_eq_left h]
  by_cases h₀ : ascend x + ascend y < ascend ⊥
  · exact Or.inr h₀
  have lo := not_lt.mp h₀
  have h₂ : ((2 : Fin 6).val : ℝ) = 2 := by norm_num
  have h₃ : ((⊥ : Fin 6).val : ℝ) = 0 := by norm_num
  simp only [ascend, ← EReal.coe_add, EReal.coe_le_coe_iff, h₂, h₃] at h lo
  have hr : (1 : ℝ) ≤ x.val + (y.val : ℝ) ∧ (x.val : ℝ) + y.val ≤ 3 := by constructor <;> linarith
  have hk : 1 ≤ x.val + y.val ∧ x.val + y.val ≤ 3 := by exact_mod_cast hr
  left
  refine ⟨⟨x.val + y.val - 1, by omega⟩, ?_⟩
  simp only [ascend, ← EReal.coe_add, Nat.cast_sub hk.1, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

lemma asc_ok : upAssumptions ascend 1 2 4 :=
  ⟨by decide, by decide, asc_strict.injective, asc_strict.monotone, by norm_num [ascend],
   asc_close, fun x y _ _ => le_total x y, fun x y _ _ _ _ => le_total x y,
   fun x y _ => le_total x y, fun _ _ _ _ _ _ _ _ z _ => le_total z _⟩

-- Two separate pairs of conflicting clauses. The first uses e₁ and a.
-- The second uses e₂ and a strictly intermediate point. Neither pair
-- is affected by changing the projection tests used in the other pair.
lemma incompatible_rows (r : EReal → Fin 6) :
    (¬ ∃ u, upOther ascend r 2 4 1 2 u) ∧ (¬ ∃ u, upOther ascend r 2 4 2 1 u) ∧
    (¬ ∃ u, upOther ascend r 2 4 4 3 u) ∧ (¬ ∃ u, upOther ascend r 2 4 3 4 u) := by
  have hz : ascend 1 = 0 := by norm_num [ascend]
  have h₂ := asc_strict (by decide : (1 : Fin 6) < 2)
  have h₂₃ := asc_strict (by decide : (2 : Fin 6) < 3)
  have h₃₄ := asc_strict (by decide : (3 : Fin 6) < 4)
  have ha : 0 ≤ ascend 2 := hz.symm.trans_le h₂.le
  have ha' : inUp (ascend 2) (ascend 1) := ⟨hz.ge,h₂.le⟩
  have hc : ascend 4 ∈ Set.Icc (ascend 2) (ascend 4) := ⟨(h₂₃.trans h₃₄).le,le_rfl⟩
  have hm : ascend 3 ∈ Set.Icc (ascend 2) (ascend 4) := ⟨h₂₃.le,h₃₄.le⟩
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨u,h⟩
    have hx : u = 1 := h.2.2.2.2.1 (.inl ⟨hz.le,ha⟩)
    have hy : u = 2 := h.2.2.2.1 (.inr (.inr (.inl ⟨ha',le_rfl⟩)))
    exact (by decide : (1 : Fin 6) ≠ 2) (hx.symm.trans hy)
  · rintro ⟨u,h⟩
    have hx : u = 2 := h.2.2.2.1 (.inr (.inl ⟨le_rfl,ha'⟩))
    have hy : u = 1 := h.2.2.2.2.2 (.inl ⟨ha,hz.le⟩)
    exact (by decide : (1 : Fin 6) ≠ 2) (hy.symm.trans hx)
  · rintro ⟨u,h⟩
    have hx : u = 4 := h.2.2.2.2.1 (.inr (.inl ⟨le_rfl,hm⟩))
    have hy : u = 3 := h.2.2.2.2.2 (.inr (.inr (.inl ⟨hc,hm,h₃₄.le⟩)))
    exact (by decide : (4 : Fin 6) ≠ 3) (hx.symm.trans hy)
  · rintro ⟨u,h⟩
    have hx : u = 3 := h.2.2.2.2.1 (.inr (.inr (.inl ⟨hm,hc,h₃₄.le⟩)))
    have hy : u = 4 := h.2.2.2.2.2 (.inr (.inl ⟨hm,le_rfl⟩))
    exact (by decide : (4 : Fin 6) ≠ 3) (hy.symm.trans hx)

theorem refute_claim_1 : ¬claim_1 := by
  intro h
  let _ := Fintype.toCompleteLattice (Fin 6)
  obtain ⟨r,hr⟩ := (hasBothInverses asc_strict.injective).1
  have htop : (1 : Fin 6) = ⊤ := (printed_up_iff asc_ok hr).mp (h _ _ _ _ _ _ asc_ok hr)
  exact (by decide : (1 : Fin 6) ≠ ⊤) htop

-- The nonconstant injective map required in L137 has nontrivial domain.
def claim_2 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Nontrivial L] (b a c : L)
    (f : L → EReal) (r : EReal → L), downAssumptions f b a c → downInv f r →
    ∀ x y, ∃ u, downOriginal f r a c x y u ∧ downOther f r b a c x y u

noncomputable def descend (x : Fin 6) : EReal := ((1 - (x.val : ℝ)) : ℝ)

lemma desc_strict : StrictAnti descend := by
  intro x y h
  apply EReal.coe_lt_coe_iff.mpr
  exact sub_lt_sub_left (by exact_mod_cast (show x.val < y.val from h)) _

lemma desc_close : downClosure descend 2 := by
  intro x y _
  rcases le_total (descend x + descend y) (descend 2) with h | h
  · exact Or.inl ⟨2, (max_eq_right h).symm⟩
  rw [max_eq_left h]
  by_cases h₀ : descend ⊥ < descend x + descend y
  · exact Or.inr h₀
  have lo := not_lt.mp h₀
  have h₂ : ((2 : Fin 6).val : ℝ) = 2 := by norm_num
  have h₃ : ((⊥ : Fin 6).val : ℝ) = 0 := by norm_num
  simp only [descend, ← EReal.coe_add, EReal.coe_le_coe_iff, h₂, h₃] at h lo
  have hr : (1 : ℝ) ≤ x.val + (y.val : ℝ) ∧ (x.val : ℝ) + y.val ≤ 3 := by constructor <;> linarith
  have hk : 1 ≤ x.val + y.val ∧ x.val + y.val ≤ 3 := by exact_mod_cast hr
  left
  refine ⟨⟨x.val + y.val - 1, by omega⟩, ?_⟩
  simp only [descend, ← EReal.coe_add, Nat.cast_sub hk.1, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

lemma desc_ok : downAssumptions descend 1 2 3 :=
  ⟨by decide, by decide, desc_strict.injective, desc_strict.antitone, by norm_num [descend],
   desc_close, fun x y _ _ => le_total x y, fun x y _ _ _ _ => le_total x y,
   fun x y _ => le_total x y, fun _ _ _ _ _ _ _ _ z _ => le_total z _⟩

theorem refute_claim_2 : ¬claim_2 := by
  intro h
  let _ := Fintype.toCompleteLattice (Fin 6)
  obtain ⟨r,hr⟩ := (hasBothInverses desc_strict.injective).2
  obtain ⟨u,ho,ha⟩ := h _ _ _ _ _ _ desc_ok hr 4 5
  have h₄ := desc_strict (by decide : (2 : Fin 6) < 4)
  have h₅ := desc_strict (by decide : (4 : Fin 6) < 5)
  have h₃ := desc_strict (by decide : (3 : Fin 6) < 4)
  have hv := ho.2.2.2.2.1 ⟨h₄,h₅.trans h₄,.inl h₃⟩
  rw [min_eq_right h₅.le, hr.1 _] at hv
  have hu : u = 4 := ha.2.2.2.2.1 (.inr (.inr (.inr ⟨h₃.le,(h₅.trans h₃).le,h₅.le⟩)))
  exact (by decide : (4 : Fin 6) ≠ 5) (hu.symm.trans hv)

end Audit.A9817
