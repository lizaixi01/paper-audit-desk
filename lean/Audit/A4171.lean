import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4171

open scoped Classical

variable {L : Type} [Lattice L] [BoundedOrder L]

def off (a x : L) : Prop := ¬x ≤ a ∧ ¬a ≤ x
def interior (a : L) : Prop := a ≠ ⊥ ∧ a ≠ ⊤

structure PairAt (a p q : L) : Prop where
  inner : interior a
  ne : p ≠ q
  left : off a p
  right : off a q
  only : ∀ x, off a x → x = p ∨ x = q

structure NullLaw (a : L) (V : L → L → L) : Prop where
  comm : ∀ x y, V x y = V y x
  assoc : ∀ x y z, V (V x y) z = V x (V y z)
  mono : ∀ x y z, x ≤ y → V x z ≤ V y z
  bot : ∀ x, x ≤ a → V x ⊥ = x
  top : ∀ x, a ≤ x → V x ⊤ = x

structure IdNull (a : L) (V : L → L → L) : Prop extends NullLaw a V where
  idem : ∀ x, V x x = x

variable {a p q x y z w t : L} {V : L → L → L}

theorem NullLaw.other (h : NullLaw a V) (x y z : L) (hy : y ≤ z) :
    V x y ≤ V x z := by
  rw [h.comm x y, h.comm x z]
  exact h.mono y z x hy

theorem NullLaw.zero (h : NullLaw a V) (x : L) : V x a = a := by
  rw [h.comm]
  exact le_antisymm ((h.other a x ⊤ le_top).trans_eq (h.top a le_rfl))
    ((h.bot a le_rfl).symm.trans_le (h.other a ⊥ x bot_le))

theorem IdNull.base (h : IdNull a V) (x : L) : V x ⊥ = x ⊓ a := by
  refine le_antisymm (le_inf ?_ ?_) ?_
  · exact (h.other x _ x bot_le).trans_eq (h.idem x)
  · exact (h.other x _ a bot_le).trans_eq (h.zero x)
  · exact (h.bot (x ⊓ a) inf_le_right).symm.trans_le (h.mono _ x _ inf_le_left)

theorem IdNull.apex (h : IdNull a V) (x : L) : V x ⊤ = x ⊔ a := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · exact (h.mono x (x ⊔ a) _ le_sup_left).trans_eq (h.top _ le_sup_right)
  · exact (h.idem x).symm.trans_le (h.other x x _ le_top)
  · exact (h.zero x).symm.trans_le (h.other x a _ le_top)

theorem IdNull.down (h : IdNull a V) (hx : x ≤ a) (hy : y ≤ a) :
    V x y = x ⊔ y := by
  refine le_antisymm ((h.mono x (x ⊔ y) y le_sup_left).trans
    ((h.other _ y (x ⊔ y) le_sup_right).trans_eq (h.idem _))) (sup_le ?_ ?_)
  · exact (h.bot x hx).symm.trans_le (h.other x _ y bot_le)
  · rw [h.comm]
    exact (h.bot y hy).symm.trans_le (h.other y _ x bot_le)

theorem IdNull.up (h : IdNull a V) (hx : a ≤ x) (hy : a ≤ y) :
    V x y = x ⊓ y := by
  refine le_antisymm (le_inf ?_ ?_) ((h.idem (x ⊓ y)).symm.trans_le
    ((h.mono _ x _ inf_le_left).trans (h.other _ _ y inf_le_right)))
  · exact (h.other x y _ le_top).trans_eq (h.top x hx)
  · rw [h.comm]
    exact (h.other y x _ le_top).trans_eq (h.top y hy)

theorem IdNull.rowL (h : IdNull a V) (hx : x ≤ a) (y : L) :
    V x y = x ⊔ (y ⊓ a) := by
  have h₁ : V x y ≤ a := (h.mono x a y hx).trans_eq ((h.comm a y).trans (h.zero y))
  rw [← h.bot (V x y) h₁, h.assoc, h.base, h.down hx inf_le_right]

theorem IdNull.rowU (h : IdNull a V) (hx : a ≤ x) (y : L) :
    V x y = x ⊓ (y ⊔ a) := by
  have h₁ : a ≤ V x y := (h.zero y).symm.trans_le <|
    (h.comm y a).trans_le (h.mono a x y hx)
  rw [← h.top (V x y) h₁, h.assoc, h.apex, h.up hx le_sup_right]

def lo (a x y : L) := (x ⊓ a) ⊔ (y ⊓ a)
def hi (a x y : L) := (x ⊔ a) ⊓ (y ⊔ a)
def Fits (a x y b : L) : Prop := b ⊓ a = lo a x y ∧ b ⊔ a = hi a x y

theorem IdNull.fit (h : IdNull a V) (x y : L) : Fits a x y (V x y) := by
  constructor
  · rw [← h.base, h.assoc, h.base, h.comm, h.rowL inf_le_right, sup_comm]
    rfl
  · rw [← h.apex, h.assoc, h.apex, h.comm, h.rowU le_sup_right, inf_comm]
    rfl

def claim_1 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a : X) (V : X → X → X),
    NullLaw a V → ∀ x, V x a = a

theorem prove_claim_1 : claim_1 := fun _ _ _ _ _ h => h.zero

def claim_2 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a : X), interior a →
    ∀ V, IdNull a V →
    (∀ x y, x ≤ a → y ≤ a → V x y = x ⊔ y) ∧
    (∀ x y, a ≤ x → a ≤ y → V x y = x ⊓ y) ∧
    (∀ x y, x ≤ a → off a y → V x y = x ⊔ (y ⊓ a)) ∧
    (∀ x y, off a x → y ≤ a → V x y = y ⊔ (x ⊓ a)) ∧
    (∀ x y, a ≤ x → off a y → V x y = x ⊓ (y ⊔ a)) ∧
    (∀ x y, off a x → a ≤ y → V x y = y ⊓ (x ⊔ a)) ∧
    (∀ x y, (x ≤ a ∧ a ≤ y) ∨ (a ≤ x ∧ y ≤ a) → V x y = a) ∧
    (∀ x y, off a x → off a y → V x y = lo a x y ∨ V x y = hi a x y ∨ off a (V x y))

theorem prove_claim_2 : claim_2 := by
  intro X _ _ a _ V h
  refine ⟨fun _ _ => h.down, fun _ _ => h.up, fun _ _ hx _ => h.rowL hx _,
    fun x y _ hy => (h.comm x y).trans (h.rowL hy x),fun _ _ hx _ => h.rowU hx _,
    fun x y _ hy => (h.comm x y).trans (h.rowU hy x),?_,?_⟩
  · rintro x y (⟨hx,hy⟩|⟨hx,hy⟩)
    · rw [h.rowL hx,inf_eq_right.mpr hy,sup_eq_right.mpr hx]
    · rw [h.rowU hx,sup_eq_right.mpr hy,inf_eq_right.mpr hx]
  · intro x y _ _
    by_cases hl : V x y ≤ a
    · exact .inl ((inf_eq_left.mpr hl).symm.trans (h.fit x y).1)
    by_cases hu : a ≤ V x y
    · exact .inr (.inl ((sup_eq_left.mpr hu).symm.trans (h.fit x y).2))
    exact .inr (.inr ⟨hl,hu⟩)

def claim_3 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a : X), interior a →
    ∀ V, IdNull a V → ∀ x y, off a x → off a y →
    lo a x y < a → a < hi a x y → off a (V x y)

theorem prove_claim_3 : claim_3 := by
  intro X _ _ a _ V h x y _ _ hl hu
  exact ⟨fun k => hu.ne ((sup_eq_right.mpr k).symm.trans (h.fit x y).2),
    fun k => hl.ne ((h.fit x y).1.symm.trans (inf_eq_right.mpr k))⟩

omit [BoundedOrder L] in
theorem compare_proj (hl : x ⊓ a ≤ y ⊓ a) (hu : x ⊔ a ≤ y ⊔ a)
    (h : off a x → off a y → x ≤ y) : x ≤ y := by
  by_cases hx : x ≤ a
  · exact (inf_eq_left.mpr hx).symm.trans_le (hl.trans inf_le_left)
  by_cases hy : a ≤ y
  · exact le_sup_left.trans (hu.trans_eq (sup_eq_left.mpr hy))
  have hn : ¬a ≤ x := fun e => hy ((inf_eq_right.mpr e).symm.trans_le (hl.trans inf_le_left))
  have hm : ¬y ≤ a := fun e => hx (le_sup_left.trans (hu.trans_eq (sup_eq_right.mpr e)))
  exact h ⟨hx,hn⟩ ⟨hm,hy⟩

omit [BoundedOrder L] in
theorem proj_ident (hl : x ⊓ a = y ⊓ a) (hu : x ⊔ a = y ⊔ a)
    (h : off a x → off a y → x = y) : x = y :=
  le_antisymm (compare_proj hl.le hu.le (fun u v => (h u v).le))
    (compare_proj hl.ge hu.ge (fun u v => (h v u).ge))

omit [BoundedOrder L] in
theorem Fits.args (f : Fits a x y w) (hw : off a w) : off a x ∧ off a y := by
  have ht : ¬ hi a x y ≤ a := fun k => hw.1 (le_sup_left.trans (f.2.le.trans k))
  have hb : ¬ a ≤ lo a x y := fun k => hw.2 (k.trans (f.1.ge.trans inf_le_left))
  exact ⟨⟨fun h => ht (inf_le_left.trans_eq (sup_eq_right.mpr h)),
    fun h => hb ((inf_eq_right.mpr h).symm.trans_le le_sup_left)⟩,
    ⟨fun h => ht (inf_le_right.trans_eq (sup_eq_right.mpr h)),
    fun h => hb ((inf_eq_right.mpr h).symm.trans_le le_sup_right)⟩⟩


theorem build_null (hf : ∀ x y, Fits a x y (V x y))
    (hs : ∀ x y, V x y = V y x) (hd : ∀ x, V x x = x)
    (hc : ∀ x y z, off a x → off a y → off a z → x ≤ y → V x z ≤ V y z)
    (ha : ∀ x y z, off a x → off a y → off a z →
      V (V x y) z = V x (V y z)) : IdNull a V := by
  refine ⟨⟨hs,?_,?_,?_,?_⟩,hd⟩
  · intro x y z
    apply proj_ident (a := a)
    · rw [(hf _ _).1, (hf x _).1]
      unfold lo
      rw [(hf x y).1,(hf y z).1]
      exact sup_assoc _ _ _
    · rw [(hf _ _).2, (hf x _).2]
      unfold hi
      rw [(hf x y).2,(hf y z).2]
      exact inf_assoc _ _ _
    · intro h _
      obtain ⟨g,r⟩ := (hf _ _).args h
      obtain ⟨u,v⟩ := (hf _ _).args g
      exact ha _ _ _ u v r
  · intro x y z h
    apply compare_proj (a := a)
    · rw [(hf x z).1,(hf y z).1]
      exact sup_le_sup (inf_le_inf h le_rfl) le_rfl
    · rw [(hf x z).2,(hf y z).2]
      exact inf_le_inf (sup_le_sup h le_rfl) le_rfl
    · intro hx hy
      exact hc _ _ _ ((hf _ _).args hx).1 ((hf _ _).args hy).1 ((hf _ _).args hy).2 h
  · intro x hx
    apply proj_ident (a := a)
    · simp [(hf x ⊥).1,lo]
    · simp [(hf x ⊥).2,hi,sup_eq_right.mpr hx]
    · exact fun _ h => (h.1 hx).elim
  · intro x hx
    apply proj_ident (a := a)
    · simp [(hf x ⊤).1,lo,inf_eq_right.mpr hx]
    · simp [(hf x ⊤).2,hi]
    · exact fun _ h => (h.2 hx).elim

noncomputable def glue (a b : L) (x y : L) : L :=
  if x ≤ a ∨ y ≤ a then lo a x y else
  if a ≤ x ∨ a ≤ y then hi a x y else
  if x = y then x else b

omit [BoundedOrder L] in
theorem glue_off (b : L) (hx : off a x) (hy : off a y) :
    glue a b x y = if x = y then x else b := by
  simp [glue,hx.1,hx.2,hy.1,hy.2]

omit [BoundedOrder L] in
theorem glue_sym (a b x y : L) : glue a b x y = glue a b y x := by
  by_cases h : x = y
  · rw [h]
  simp only [glue,lo,hi,h,Ne.symm h,ite_false,or_comm,sup_comm,inf_comm]

omit [BoundedOrder L] in
theorem glue_same (a b x : L) : glue a b x x = x := by
  by_cases h : x ≤ a
  · simp [glue,h,lo]
  by_cases g : a ≤ x
  · simp [glue,h,g,hi]
  simp [glue,h,g]

omit [BoundedOrder L] in
theorem fits_comm (f : Fits a x y t) : Fits a y x t := by
  simpa only [Fits,lo,hi,sup_comm (x ⊓ a),inf_comm (x ⊔ a)] using f

omit [BoundedOrder L] in
theorem glue_fits (hb : ∀ x y, off a x → off a y → x ≠ y → Fits a x y t) (x y : L) :
    Fits a x y (glue a t x y) := by
  have lb : lo a x y ≤ a := sup_le inf_le_right inf_le_right
  have ub : a ≤ hi a x y := le_inf le_sup_right le_sup_right
  by_cases h : x ≤ a ∨ y ≤ a
  · rw [glue,ite_eq_left h]
    refine ⟨inf_eq_left.mpr lb, (sup_eq_right.mpr lb).trans (le_antisymm ub ?_)⟩
    exact h.elim (fun f => inf_le_left.trans_eq (sup_eq_right.mpr f))
      (fun f => inf_le_right.trans_eq (sup_eq_right.mpr f))
  by_cases k : a ≤ x ∨ a ≤ y
  · rw [glue,ite_eq_right h,ite_eq_left k]
    refine ⟨(inf_eq_right.mpr ub).trans (le_antisymm ?_ lb),sup_eq_left.mpr ub⟩
    exact k.elim (fun f => (inf_eq_right.mpr f).symm.trans_le le_sup_left)
      (fun f => (inf_eq_right.mpr f).symm.trans_le le_sup_right)
  by_cases hx : x = y
  · subst y; rw [glue_same]; simp [Fits,lo,hi]
  have u : off a x := ⟨fun f => h (.inl f),fun f => k (.inl f)⟩
  have v : off a y := ⟨fun f => h (.inr f),fun f => k (.inr f)⟩
  rw [glue_off _ u v, ite_eq_right hx]
  exact hb _ _ u v hx

theorem flat_null (hb : ∀ x y, off a x → off a y → x ≠ y → Fits a x y t)
    (hc : ∀ x y z, off a x → off a y → off a z → x ≤ y → glue a t x z ≤ glue a t y z) :
    IdNull a (glue a t) := by
  have hf := glue_fits hb
  refine build_null hf (glue_sym _ _) (glue_same _ _) hc ?_
  intro x y z hx hy hz
  apply proj_ident (a := a)
  · rw [(hf _ _).1,(hf x _).1];unfold lo
    rw [(hf _ _).1,(hf y _).1]
    exact sup_assoc _ _ _
  · rw [(hf _ _).2,(hf x _).2];unfold hi
    rw [(hf _ _).2,(hf y _).2]
    exact inf_assoc _ _ _
  intro f g
  have f₁ := ((hf _ _).args f).1
  have g₂ := ((hf _ _).args g).2
  rw [glue_off _ f₁ hz, glue_off _ hx g₂, glue_off _ hx hy,glue_off _ hy hz]
  split_ifs <;> grind

theorem PairAt.swapped (h : PairAt a p q) : PairAt a q p :=
  ⟨h.inner,Ne.symm h.ne,h.right,h.left,fun x hx => (h.only x hx).symm⟩

theorem PairAt.ordered (h : PairAt a p q) (hx : off a x) (hy : off a y) (hne : x ≠ y) :
    (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
  have := h.only x hx
  have := h.only y hy
  grind

theorem PairAt.fit_iff (h : PairAt a p q) : IdNull a (glue a t) ↔ Fits a p q t := by
  constructor
  · intro f
    have k := f.fit p q
    rwa [glue_off _ h.left h.right,ite_eq_right h.ne] at k
  intro u
  have mixed : ∀ x y, off a x → off a y → x ≠ y → Fits a x y t := by
    intro x y hx hy hne
    rcases h.ordered hx hy hne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact u
    · exact fits_comm u
  apply flat_null mixed
  intro x y z hx hy hz k
  by_cases f : x = y
  · rw [f]
  have v := mixed x y hx hy f
  have r : off a t := by
    have vl : t ⊓ a = y ⊓ a := v.1.trans (sup_eq_right.mpr (inf_le_inf k le_rfl))
    have vu : t ⊔ a = x ⊔ a := v.2.trans (inf_eq_left.mpr (sup_le_sup k le_rfl))
    exact ⟨fun w => hx.1 (le_sup_left.trans (vu.symm.trans (sup_eq_right.mpr w)).le),
      fun w => hy.2 (((inf_eq_right.mpr w).symm.trans vl).trans_le inf_le_left)⟩
  have ht : t = x ∨ t = y := by
    have i := h.only t r
    have j := h.ordered hx hy f
    grind
  rw [glue_off _ hx hz,glue_off _ hy hz]
  split_ifs <;> grind

theorem PairAt.unique_formula (h : PairAt a p q) (f : IdNull a V) :
    V = glue a (V p q) := by
  have g : IdNull a (glue a (V p q)) := h.fit_iff.mpr (f.fit _ _)
  funext x y
  apply proj_ident (a := a) ((f.fit _ _).1.trans (g.fit _ _).1.symm)
    ((f.fit _ _).2.trans (g.fit _ _).2.symm)
  intro hx _
  obtain ⟨u,v⟩ := (f.fit _ _).args hx
  rw [glue_off _ u v]
  by_cases w : x = y
  · subst y; simp [f.idem]
  rw [ite_eq_right w]
  rcases h.ordered u v w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact f.comm _ _

def Picks (a p q : L) : Prop := p ⊔ a ≤ q ⊔ a ∧ q ⊓ a ≤ p ⊓ a

omit [BoundedOrder L] in
theorem fits_left : Fits a p q p ↔ Picks a p q := by
  rw [Fits,lo,hi,eq_comm,eq_comm (a := p ⊔ a),sup_eq_left,inf_eq_left]
  exact and_comm

theorem PairAt.select (h : PairAt a p q) : IdNull a (glue a p) ↔ Picks a p q :=
  h.fit_iff.trans fits_left

theorem PairAt.classify (h : PairAt a p q) (f : IdNull a V) :
    lo a p q = a ∨ hi a p q = a ∨ Picks a p q ∨ Picks a q p := by
  have k := f.fit p q
  by_cases x : V p q ≤ a
  · exact .inr (.inl (k.2.symm.trans (sup_eq_right.mpr x)))
  by_cases y : a ≤ V p q
  · exact .inl (k.1.symm.trans (inf_eq_right.mpr y))
  rcases h.only _ ⟨x,y⟩ with hp|hq
  · rw [hp] at k
    exact .inr (.inr (.inl (fits_left.mp k)))
  · rw [hq] at k
    exact .inr (.inr (.inr (fits_left.mp (fits_comm k))))

def claim_4 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a p q : X), PairAt a p q →
    ((∃ V, IdNull a V) ↔
    lo a p q = a ∨ hi a p q = a ∨ Picks a p q ∨ Picks a q p)

theorem high_choice (h : PairAt a p q) (u : lo a p q = a) :
    IdNull a (glue a (hi a p q)) := by
  have b : a ≤ hi a p q := le_inf le_sup_right le_sup_right
  exact h.fit_iff.mpr ⟨(inf_eq_right.mpr b).trans u.symm,sup_eq_left.mpr b⟩

theorem low_choice (h : PairAt a p q) (u : hi a p q = a) :
    IdNull a (glue a (lo a p q)) := by
  have b : lo a p q ≤ a := sup_le inf_le_right inf_le_right
  exact h.fit_iff.mpr ⟨inf_eq_left.mpr b,(sup_eq_right.mpr b).trans u.symm⟩

theorem prove_claim_4 : claim_4 := by
  intro X _ _ a p q h
  constructor
  · rintro ⟨V,f⟩
    exact h.classify f
  · rintro (e|e|e|e)
    · exact ⟨_, high_choice h e⟩
    · exact ⟨_, low_choice h e⟩
    · exact ⟨_, h.select.mpr e⟩
    · exact ⟨_, h.swapped.select.mpr e⟩

def claim_5 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a p q : X), PairAt a p q →
    (lo a p q = a → IdNull a (glue a (hi a p q))) ∧
    (hi a p q = a → IdNull a (glue a (lo a p q))) ∧
    (Picks a p q → IdNull a (glue a p)) ∧
    (Picks a q p → IdNull a (glue a q))

theorem prove_claim_5 : claim_5 := fun _ _ _ _ _ _ h =>
  ⟨high_choice h,low_choice h,h.select.mpr,h.swapped.select.mpr⟩

theorem comparable_pick (h : PairAt a p q) (k : p ≤ q) :
    p ⊓ a = q ⊓ a ∨ p ⊔ a = q ⊔ a := by
  let w := p ⊔ (q ⊓ a)
  have pw : p ≤ w := le_sup_left
  have wq : w ≤ q := sup_le k inf_le_left
  have g : off a w := ⟨fun v => h.left.1 (pw.trans v),fun v => h.right.2 (v.trans wq)⟩
  rcases h.only w g with e|e
  · exact .inl (le_antisymm (inf_le_inf k le_rfl)
      (le_inf (le_sup_right.trans_eq e) inf_le_right))
  · have b : w ≤ p ⊔ a := sup_le le_sup_left (inf_le_right.trans le_sup_right)
    exact .inr (le_antisymm (sup_le_sup k le_rfl) (sup_le (e.symm.trans_le b) le_sup_right))

def claim_6 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a p q : X), PairAt a p q →
    (p ≤ q ∨ q ≤ p) → p ⊓ a = q ⊓ a ∨ p ⊔ a = q ⊔ a

theorem prove_claim_6 : claim_6 := by
  intro X _ _ a p q h c
  rcases c with e|e
  · exact comparable_pick h e
  exact (comparable_pick h.swapped e).imp Eq.symm Eq.symm

def StrictPick (a p q : L) : Prop :=
  (p ⊔ a < q ⊔ a ∧ q ⊓ a ≤ p ⊓ a) ∨ (p ⊔ a ≤ q ⊔ a ∧ q ⊓ a < p ⊓ a)

def uniqueOp (a : L) (V : L → L → L) : Prop :=
  IdNull a V ∧ ∀ W, IdNull a W → W = V

omit [BoundedOrder L] in
theorem strict_iff : StrictPick a p q ↔ Picks a p q ∧ ¬ Picks a q p := by
  simp only [StrictPick,Picks,lt_iff_le_not_ge]
  tauto

theorem value_choices (h : PairAt a p q) (hf : IdNull a V) (k : Picks a p q) :
    V p q = p ∨ V p q = q := by
  have e := fits_left.mpr k
  have z := hf.fit p q
  apply h.only
  constructor
  · intro he
    apply h.left.1
    exact le_sup_left.trans ((e.2.trans z.2.symm).trans (sup_eq_right.mpr he)).le
  · intro he
    apply h.left.2
    exact ((inf_eq_right.mpr he).symm.trans (z.1.trans e.1.symm)).trans_le inf_le_left

theorem uniqueness (h : PairAt a p q) :
    StrictPick a p q ↔ uniqueOp a (glue a p) := by
  rw [strict_iff]
  constructor
  · rintro ⟨hp,hq⟩
    refine ⟨h.select.mpr hp,?_⟩
    intro W g
    have e := h.unique_formula g
    rcases value_choices h g hp with u|v
    · exact e.trans (congrArg (glue a) u)
    · have m := g.fit p q
      rw [v] at m
      exact (hq (fits_left.mp (fits_comm m))).elim
  · rintro ⟨hp,he⟩
    refine ⟨h.select.mp hp,fun hq => h.ne ?_⟩
    have bad := congrFun (congrFun (he _ (h.swapped.select.mpr hq)) p) q
    rw [glue_off _ h.left h.right,glue_off _ h.left h.right,ite_eq_right h.ne,
      ite_eq_right h.ne] at bad
    exact bad.symm

def claim_7 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a p q : X), PairAt a p q →
    (StrictPick a p q ↔ uniqueOp a (glue a p))

theorem prove_claim_7 : claim_7 := fun _ _ _ _ _ _ h => uniqueness h

def claim_8 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a p q : X), PairAt a p q →
    (((p ⊓ a < q ⊓ a ∧ q ⊔ a ≤ p ⊔ a) ∨ (p ⊓ a ≤ q ⊓ a ∧ q ⊔ a < p ⊔ a)) ↔
      uniqueOp a (glue a q))

theorem prove_claim_8 : claim_8 := by
  intro X _ _ a p q h
  rw [← uniqueness h.swapped,StrictPick]
  tauto

def Twin (a p q : L) : Prop := p ⊔ a = q ⊔ a ∧ q ⊓ a = p ⊓ a

omit [BoundedOrder L] in
theorem twin_pick : Twin a p q ↔ Picks a p q ∧ Picks a q p := by
  unfold Twin Picks
  constructor
  · rintro ⟨h,g⟩
    exact ⟨⟨h.le,g.le⟩,h.ge,g.ge⟩
  · rintro ⟨⟨u,v⟩,w,z⟩
    exact ⟨le_antisymm u w,le_antisymm v z⟩

def claim_9 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a p q : X), PairAt a p q →
    Picks a p q → (IdNull a (glue a q) ↔ Twin a p q)

theorem prove_claim_9 : claim_9 := by
  intro X _ _ a p q h f
  rw [h.swapped.select,twin_pick,and_iff_right f]

def claim_10 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a p q : X), PairAt a p q →
    Picks a q p → (IdNull a (glue a p) ↔ Twin a p q)

theorem prove_claim_10 : claim_10 := by
  intro X _ _ a p q h f
  rw [h.select,twin_pick,and_iff_left f]

def claim_11 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a p q : X), PairAt a p q →
    (IdNull a (glue a p) ∧ IdNull a (glue a q) ↔ Twin a p q)

theorem prove_claim_11 : claim_11 := by
  intro X _ _ a p q h
  rw [h.select,h.swapped.select,twin_pick]

def claim_12 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a p q : X), PairAt a p q →
    Twin a p q → glue a p ≠ glue a q ∧
      ∀ V, IdNull a V ↔ V = glue a p ∨ V = glue a q

theorem prove_claim_12 : claim_12 := by
  intro X _ _ a p q h t
  obtain ⟨hp,hq⟩ := twin_pick.mp t
  constructor
  · intro e
    have c := congrFun (congrFun e p) q
    simp only [glue_off _ h.left h.right,ite_eq_right h.ne] at c
    exact h.ne c
  intro V
  constructor
  · intro u
    have v := h.unique_formula u
    exact (value_choices h u hp).imp
      (fun e => v.trans (congrArg (glue a) e)) (fun e => v.trans (congrArg (glue a) e))
  · rintro (rfl|rfl)
    · exact h.select.mpr hp
    · exact h.swapped.select.mpr hq

def claim_13 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a p q : X), interior a →
    off a p → off a q → (p ≤ q ∨ q ≤ p) → p ⊓ a = q ⊓ a → p ⊔ a = q ⊔ a →
    (p ⊓ a) ⊔ (q ⊓ a) ⊔ (p ⊓ q) = p ⊓ q ∧
    (p ⊔ a) ⊓ (q ⊔ a) ⊓ (p ⊔ q) = p ⊔ q

theorem prove_claim_13 : claim_13 := by
  intro X _ _ a p q _ _ _ _ i j
  constructor
  · rw [i,sup_idem,sup_eq_right]
    exact le_inf (i.symm.trans_le inf_le_left) inf_le_left
  · rw [j,inf_idem,inf_eq_right]
    exact sup_le (le_sup_left.trans_eq j) le_sup_left

noncomputable def printedSquare (a b : L) (x y : L) : L :=
  if off a x ∧ off a y then b else glue a b x y

omit [BoundedOrder L] in
theorem square_value (hx : off a x) (hy : off a y) :
    printedSquare a t x y = t := by rw [printedSquare,ite_eq_left ⟨hx,hy⟩]

theorem never_square (h : PairAt a p q) (b : L) : ¬IdNull a (printedSquare a b) := by
  intro f
  exact h.ne (((f.idem p).symm.trans (square_value h.left h.left)).trans
    ((square_value h.right h.right).symm.trans (f.idem q)))

theorem square_differs (h : PairAt a p q) (b c : L) :
    printedSquare a b ≠ glue a c := by
  intro e
  have f (x) := (congrFun (congrFun e x) x).trans (glue_same _ _ x)
  exact h.ne (((f p).symm.trans (square_value h.left h.left)).trans
    ((square_value h.right h.right).symm.trans (f q)))

abbrev SixL := Bool × Fin 3
def capA : SixL := (false,2)
def capP : SixL := (true,0)
def capQ : SixL := (true,1)
def baseA : SixL := (true,0)
def baseP : SixL := (false,1)
def baseQ : SixL := (false,2)

theorem caps : PairAt capA capP capQ := by
  constructor
  · unfold interior; decide
  · decide
  · unfold off;decide
  · unfold off;decide
  · unfold off;decide

theorem bases : PairAt baseA baseP baseQ := by
  constructor
  · unfold interior; decide
  · decide
  · unfold off;decide
  · unfold off;decide
  · unfold off;decide

def claim_14 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a p q : X), PairAt a p q →
    (p ≤ q ∨ q ≤ p) → (IdNull a (printedSquare a (p ⊔ q)) ↔ p ⊔ a = q ⊔ a)

theorem refute_claim_14 : ¬claim_14 := by
  intro h
  exact never_square caps _ ((h _ _ _ _ caps (.inl (by decide))).mpr (by decide))

def claim_15 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a p q : X), PairAt a p q →
    (p ≤ q ∨ q ≤ p) → (IdNull a (printedSquare a (p ⊓ q)) ↔ p ⊓ a = q ⊓ a)

theorem refute_claim_15 : ¬claim_15 := by
  intro h
  exact never_square bases _ ((h _ _ _ _ bases (.inl (by decide))).mpr (by decide))

def claim_16 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a p q : X), PairAt a p q →
    (p ≤ q ∨ q ≤ p) → p ⊔ a = q ⊔ a →
    (p ≤ q → printedSquare a (p ⊔ q) = glue a q) ∧
    (q ≤ p → printedSquare a (p ⊔ q) = glue a p)

theorem refute_claim_16 : ¬claim_16 := by
  intro h
  exact square_differs caps _ _ ((h _ _ _ _ caps (.inl (by decide)) (by decide)).1 (by decide))

def claim_17 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a p q : X), PairAt a p q →
    (p ≤ q ∨ q ≤ p) → p ⊓ a = q ⊓ a →
    (p ≤ q → printedSquare a (p ⊓ q) = glue a p) ∧
    (q ≤ p → printedSquare a (p ⊓ q) = glue a q)

theorem refute_claim_17 : ¬claim_17 := by
  intro h
  exact square_differs bases _ _ ((h _ _ _ _ bases (.inl (by decide)) (by decide)).1 (by decide))

theorem corrected_both (h : PairAt a p q) (c : p ≤ q ∨ q ≤ p) :
    (IdNull a (glue a (p ⊔ q)) ↔ p ⊔ a = q ⊔ a) ∧
    (IdNull a (glue a (p ⊓ q)) ↔ p ⊓ a = q ⊓ a) := by
  cases c with
  | inl k =>
    rw [sup_eq_right.mpr k,inf_eq_left.mpr k,h.swapped.select,h.select]
    have u := sup_le_sup k (le_refl a)
    have v := inf_le_inf k (le_refl a)
    exact ⟨⟨fun f => le_antisymm u f.1,fun e => ⟨e.ge,v⟩⟩,
      ⟨fun f => le_antisymm v f.2,fun e => ⟨u,e.ge⟩⟩⟩
  | inr k =>
    rw [sup_eq_left.mpr k,inf_eq_right.mpr k,h.select,h.swapped.select]
    have u := sup_le_sup k (le_refl a)
    have v := inf_le_inf k (le_refl a)
    exact ⟨⟨fun f => le_antisymm f.1 u,fun e => ⟨e.le,v⟩⟩,
      ⟨fun f => le_antisymm f.2 v,fun e => ⟨u,e.le⟩⟩⟩

inductive Eight where
  | bt | bl | ax | cu | tp | pl | qr | mid
  deriving DecidableEq

instance : Fintype Eight where
  elems := {.bt,.bl,.ax,.cu,.tp,.pl,.qr,.mid}
  complete := by intro x; cases x <;> decide

def meetEight : Eight → Eight → Eight
  | .bt => fun
    | .bt => .bt
    | .bl => .bt
    | .ax => .bt
    | .cu => .bt
    | .tp => .bt
    | .pl => .bt
    | .qr => .bt
    | .mid => .bt
  | .bl => fun
    | .bt => .bt
    | .bl => .bl
    | .ax => .bl
    | .cu => .bl
    | .tp => .bl
    | .pl => .bl
    | .qr => .bt
    | .mid => .bl
  | .ax => fun
    | .bt => .bt
    | .bl => .bl
    | .ax => .ax
    | .cu => .ax
    | .tp => .ax
    | .pl => .bl
    | .qr => .bt
    | .mid => .bl
  | .cu => fun
    | .bt => .bt
    | .bl => .bl
    | .ax => .ax
    | .cu => .cu
    | .tp => .cu
    | .pl => .bl
    | .qr => .qr
    | .mid => .mid
  | .tp => fun
    | .bt => .bt
    | .bl => .bl
    | .ax => .ax
    | .cu => .cu
    | .tp => .tp
    | .pl => .pl
    | .qr => .qr
    | .mid => .mid
  | .pl => fun
    | .bt => .bt
    | .bl => .bl
    | .ax => .bl
    | .cu => .bl
    | .tp => .pl
    | .pl => .pl
    | .qr => .bt
    | .mid => .bl
  | .qr => fun
    | .bt => .bt
    | .bl => .bt
    | .ax => .bt
    | .cu => .qr
    | .tp => .qr
    | .pl => .bt
    | .qr => .qr
    | .mid => .bt
  | .mid => fun
    | .bt => .bt
    | .bl => .bl
    | .ax => .bl
    | .cu => .mid
    | .tp => .mid
    | .pl => .bl
    | .qr => .bt
    | .mid => .mid

def joinEight : Eight → Eight → Eight
  | .bt => fun
    | .bt => .bt
    | .bl => .bl
    | .ax => .ax
    | .cu => .cu
    | .tp => .tp
    | .pl => .pl
    | .qr => .qr
    | .mid => .mid
  | .bl => fun
    | .bt => .bl
    | .bl => .bl
    | .ax => .ax
    | .cu => .cu
    | .tp => .tp
    | .pl => .pl
    | .qr => .cu
    | .mid => .mid
  | .ax => fun
    | .bt => .ax
    | .bl => .ax
    | .ax => .ax
    | .cu => .cu
    | .tp => .tp
    | .pl => .tp
    | .qr => .cu
    | .mid => .cu
  | .cu => fun
    | .bt => .cu
    | .bl => .cu
    | .ax => .cu
    | .cu => .cu
    | .tp => .tp
    | .pl => .tp
    | .qr => .cu
    | .mid => .cu
  | .tp => fun
    | .bt => .tp
    | .bl => .tp
    | .ax => .tp
    | .cu => .tp
    | .tp => .tp
    | .pl => .tp
    | .qr => .tp
    | .mid => .tp
  | .pl => fun
    | .bt => .pl
    | .bl => .pl
    | .ax => .tp
    | .cu => .tp
    | .tp => .tp
    | .pl => .pl
    | .qr => .tp
    | .mid => .tp
  | .qr => fun
    | .bt => .qr
    | .bl => .cu
    | .ax => .cu
    | .cu => .cu
    | .tp => .tp
    | .pl => .tp
    | .qr => .qr
    | .mid => .cu
  | .mid => fun
    | .bt => .mid
    | .bl => .mid
    | .ax => .cu
    | .cu => .cu
    | .tp => .tp
    | .pl => .tp
    | .qr => .cu
    | .mid => .mid

def leEight (x y : Eight) := meetEight x y = x

instance : Lattice Eight where
  le := leEight
  le_refl := by unfold leEight; decide
  le_trans := by unfold leEight; decide
  le_antisymm := by unfold leEight; decide
  sup := joinEight
  le_sup_left := by unfold leEight; decide
  le_sup_right := by unfold leEight; decide
  sup_le := by unfold leEight; decide
  inf := meetEight
  inf_le_left := by unfold leEight; decide
  inf_le_right := by unfold leEight; decide
  le_inf := by unfold leEight; decide

instance : DecidableLE Eight := fun x y => inferInstanceAs (Decidable (meetEight x y = x))

instance : BoundedOrder Eight where
  bot := .bt
  top := .tp
  bot_le := by decide
  le_top := by decide

def shapeIndex : Fin 6 → Finset (Fin 11) :=
  ![Finset.univ,{0,4,5,6,7,8,9,10},{0,1,4,5,6,7,8,9,10},
    {0,1,2,3,4,8,9,10},{0,1,2,3,4,6,8,9,10},{0,1,4,7,8,9,10}]

def shapeLe : Fin 11 → Fin 11 → Bool :=
  ![![true,true,true,true,true,true,true,true,true,true,true],
    ![false,true,false,true,true,true,true,true,true,true,false],
    ![false,false,true,true,true,true,true,true,true,false,true],
    ![false,false,false,true,true,true,true,true,true,false,false],
    ![false,false,false,false,true,true,true,true,true,false,false],
    ![false,false,false,false,false,true,true,true,true,false,false],
    ![false,false,false,false,false,false,true,false,true,false,false],
    ![false,false,false,false,false,false,false,true,true,false,false],
    ![false,false,false,false,false,false,false,false,true,false,false],
    ![false,false,false,false,false,false,true,false,true,true,false],
    ![false,false,false,false,false,false,false,true,true,false,true]]

def diagramAt (a : L) (k : Fin 6) (e : Fin 11 → L) : Prop :=
  e 4 = a ∧
  (∀ i ∈ shapeIndex k, ∀ j ∈ shapeIndex k, e i = e j → i = j) ∧
  (∀ i ∈ shapeIndex k, ∀ j ∈ shapeIndex k, e i ≤ e j ↔ shapeLe i j = true) ∧
  (∀ i ∈ shapeIndex k, ∀ j ∈ shapeIndex k, ∃ m ∈ shapeIndex k, e m = e i ⊓ e j) ∧
  (∀ i ∈ shapeIndex k, ∀ j ∈ shapeIndex k, ∃ m ∈ shapeIndex k, e m = e i ⊔ e j)

def insertLast : Fin 11 → Eight :=
  ![.bt,.bl,.bt,.bt,.ax,.bt,.bt,.cu,.tp,.pl,.qr]

theorem last_occurs : diagramAt Eight.ax 5 insertLast := by
  unfold diagramAt
  refine ⟨rfl,?_,?_,?_,?_⟩ <;> decide

theorem on_eight : IdNull Eight.ax (glue Eight.ax Eight.mid) := by
  apply flat_null
  · unfold off Fits lo hi; decide
  · have anti : ∀ x y : Eight, off Eight.ax x → off Eight.ax y → x ≤ y → x = y := by
      unfold off;decide
    intro x y z hx hy _ h
    rw [anti _ _ hx hy h]

def claim_18 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a : X), interior a →
    (∃ k e, diagramAt a k e) → ¬ ∃ V, IdNull a V

theorem refute_claim_18 : ¬claim_18 := by
  intro h
  exact h Eight .ax (by unfold interior;decide) ⟨5,insertLast,last_occurs⟩ ⟨_,on_eight⟩

def diagramMeet (k : Fin 6) (x y m : Fin 11) : Prop :=
  m ∈ shapeIndex k ∧ shapeLe m x = true ∧ shapeLe m y = true ∧
  ∀ u ∈ shapeIndex k, shapeLe u x = true → shapeLe u y = true → shapeLe u m = true

def diagramJoin (k : Fin 6) (x y m : Fin 11) : Prop :=
  m ∈ shapeIndex k ∧ shapeLe x m = true ∧ shapeLe y m = true ∧
  ∀ u ∈ shapeIndex k, shapeLe x u = true → shapeLe y u = true → shapeLe m u = true

def joints : Fin 6 → Fin 6 → Fin 11 :=
  ![![1,2,6,7,3,5],![0,0,6,7,0,5],![1,0,6,7,1,5],![1,2,8,8,3,8],![1,2,6,8,3,6],![1,0,8,7,1,7]]

theorem geometry (k : Fin 6) :
    let d := joints k
    let S := shapeIndex k
    9 ∈ S ∧ 10 ∈ S ∧ 4 ∈ S ∧
    shapeLe 9 4 = false ∧ shapeLe 4 9 = false ∧
    shapeLe 10 4 = false ∧ shapeLe 4 10 = false ∧
    diagramMeet k 9 4 (d 0) ∧ diagramMeet k 10 4 (d 1) ∧
    diagramJoin k 9 4 (d 2) ∧ diagramJoin k 10 4 (d 3) ∧
    diagramJoin k (d 0) (d 1) (d 4) ∧ diagramMeet k (d 2) (d 3) (d 5) ∧
    d 4 ≠ 4 ∧ d 5 ≠ 4 ∧
    ¬(shapeLe (d 2) (d 3) = true ∧ shapeLe (d 1) (d 0) = true) ∧
    ¬(shapeLe (d 3) (d 2) = true ∧ shapeLe (d 0) (d 1) = true) := by
  dsimp only
  unfold diagramMeet diagramJoin
  fin_cases k <;> refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide

omit [BoundedOrder L] in
theorem read_meet {k : Fin 6} {e : Fin 11 → L} (g : diagramAt a k e)
    {i j m : Fin 11} (u : i ∈ shapeIndex k) (v : j ∈ shapeIndex k)
    (s : diagramMeet k i j m) : e i ⊓ e j = e m := by
  have t := g.2.2.1
  obtain ⟨h,l,r,f⟩ := s
  obtain ⟨b,hb,w⟩ := g.2.2.2.1 _ u _ v
  refine le_antisymm (w.symm.trans_le ((t _ hb _ h).mpr (f _ hb ?_ ?_)))
    (le_inf ((t _ h _ u).mpr l) ((t _ h _ v).mpr r))
  · exact (t _ hb _ u).mp (w.trans_le inf_le_left)
  · exact (t _ hb _ v).mp (w.trans_le inf_le_right)

omit [BoundedOrder L] in
theorem read_join {k : Fin 6} {e : Fin 11 → L} (g : diagramAt a k e)
    {i j m : Fin 11} (u : i ∈ shapeIndex k) (v : j ∈ shapeIndex k)
    (s : diagramJoin k i j m) : e i ⊔ e j = e m := by
  have t := g.2.2.1
  obtain ⟨h,l,r,f⟩ := s
  obtain ⟨b,hb,w⟩ := g.2.2.2.2 _ u _ v
  refine le_antisymm (sup_le ((t _ u _ h).mpr l) ((t _ v _ h).mpr r))
    (((t _ h _ hb).mpr (f _ hb ?_ ?_)).trans_eq w)
  · exact (t _ u _ hb).mp (le_sup_left.trans_eq w.symm)
  · exact (t _ v _ hb).mp (le_sup_right.trans_eq w.symm)

theorem obstruction_exact {k : Fin 6} {e : Fin 11 → L} (u : interior a)
    (g : diagramAt a k e) (onlyTwo : ∀ x, off a x → x = e 9 ∨ x = e 10) :
    ¬∃ V, IdNull a V := by
  obtain ⟨p,q,r,p1,p2,q1,q2,i,j,w,z,f,m,fn,mn,u1,u2⟩ := geometry k
  have ref := g.2.2.1
  have inj := g.2.1
  have e9 : off a (e 9) := by
    rw [← g.1,off,ref _ p _ r,ref _ r _ p,p1,p2]
    simp
  have e10 : off a (e 10) := by
    rw [← g.1,off,ref _ q _ r,ref _ r _ q,q1,q2]
    simp
  have pair : PairAt a (e 9) (e 10) := ⟨u,fun h => (by decide : (9:Fin 11) ≠ 10)
    (inj _ p _ q h),e9,e10,onlyTwo⟩
  rintro ⟨V,h⟩
  have o := pair.classify h
  rw [← g.1,lo,hi,Picks,Picks,read_meet g p r i,read_meet g q r j,
    read_join g p r w,read_join g q r z,read_join g i.1 j.1 f,read_meet g w.1 z.1 m,
    ref _ w.1 _ z.1,ref _ z.1 _ w.1,ref _ i.1 _ j.1,ref _ j.1 _ i.1] at o
  rcases o with c|c|c|c
  · exact fn (inj _ f.1 _ r c)
  · exact mn (inj _ m.1 _ r c)
  · exact u1 c
  · exact u2 c

theorem third_point : off Eight.ax Eight.mid ∧ Eight.mid ≠ Eight.pl ∧ Eight.mid ≠ Eight.qr := by
  unfold off
  decide

theorem on_pair (h : PairAt a p q) {u v : L} (hu : off a u) (hv : off a v) (ne : u ≠ v)
    (x : L) (hx : off a x) : x = u ∨ x = v := by
  rcases h.ordered hu hv ne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.only _ hx
  · exact (h.only _ hx).symm

theorem in_diagram {k : Fin 6} {e : Fin 11 → L} (h : PairAt a p q)
    (g : diagramAt a k e) : ¬∃ V, IdNull a V := by
  apply obstruction_exact h.inner g
  obtain ⟨i,j,m,p1,p2,q1,q2,_⟩ := geometry k
  apply on_pair h
  · rw [← g.1,off,g.2.2.1 _ i _ m,g.2.2.1 _ m _ i,p1,p2]; simp
  · rw [← g.1,off,g.2.2.1 _ j _ m,g.2.2.1 _ m _ j,q1,q2]; simp
  · intro u
    exact (by decide : (9:Fin 11) ≠ 10) (g.2.1 _ i _ j u)

theorem determine {F G : L → L → L} (f : IdNull a F) (g : IdNull a G)
    (e : ∀ x y, off a x → off a y → F x y = G x y) : F = G := by
  funext x y
  apply proj_ident (a := a) ((f.fit x y).1.trans (g.fit x y).1.symm)
    ((f.fit x y).2.trans (g.fit x y).2.symm)
  intro h _
  exact e x y ((f.fit _ _).args h).1 ((f.fit _ _).args h).2

def claim_19 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a : X), interior a →
    ∀ F G, IdNull a F → IdNull a G →
      (∀ x y, off a x → off a y → F x y = G x y) → F = G

theorem prove_claim_19 : claim_19 := fun _ _ _ _ _ _ _ => determine

def claim_20 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a : X), interior a →
    (∃! x, off a x) → ∃! V, IdNull a V

theorem prove_claim_20 : claim_20 := by
  rintro X _ _ a _ ⟨p,_,hp⟩
  have f : IdNull a (glue a p) := by
    apply flat_null
    · exact fun x y hx hy k => (k ((hp x hx).trans (hp y hy).symm)).elim
    · intro x y z hx hy _ _
      rw [hp x hx,hp y hy]
  refine ⟨_,f,fun V h => determine h f ?_⟩
  intro x y hx hy
  rw [hp x hx,hp y hy,h.idem,f.idem]

def claim_21 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (u v : X), u ≤ v →
    (∀ x ∈ Set.Icc u v, u ≤ x ∧ x ≤ v) ∧ u ∈ Set.Icc u v ∧ v ∈ Set.Icc u v ∧
    ∀ x ∈ Set.Icc u v, ∀ y ∈ Set.Icc u v, x ⊓ y ∈ Set.Icc u v ∧ x ⊔ y ∈ Set.Icc u v

theorem prove_claim_21 : claim_21 := by
  intro X _ _ u v h
  refine ⟨fun _ k => k,⟨le_rfl,h⟩,⟨h,le_rfl⟩,?_⟩
  intro x hx y hy
  exact ⟨⟨le_inf hx.1 hy.1,inf_le_left.trans hx.2⟩,
    ⟨hx.1.trans le_sup_left,sup_le hx.2 hy.2⟩⟩

theorem dist_proj {X : Type} [DistribLattice X] {a x y : X}
    (l : x ⊓ a = y ⊓ a) (u : x ⊔ a = y ⊔ a) : x = y := by
  have step (v w : X) (i : v ⊓ a = w ⊓ a) (j : v ⊔ a = w ⊔ a) : v ≤ w := by
    calc
      v = v ⊓ (w ⊔ a) := (inf_eq_left.mpr (le_sup_left.trans_eq j)).symm
      _ = v ⊓ w ⊔ w ⊓ a := by rw [inf_sup_left,i]
      _ ≤ w := sup_le inf_le_right inf_le_left
  exact le_antisymm (step x y l u) (step y x l.symm u.symm)

def medOp (a x y : L) : L := (x ⊓ y) ⊔ lo a x y

theorem med_fit {X : Type} [DistribLattice X] (a x y : X) : Fits a x y (medOp a x y) := by
  have b : lo a x y ≤ a := sup_le inf_le_right inf_le_right
  constructor
  · rw [medOp,inf_sup_right,inf_eq_left.mpr b,sup_eq_right]
    exact (inf_le_inf inf_le_left le_rfl).trans le_sup_left
  · rw [medOp,sup_assoc,sup_eq_right.mpr b,sup_inf_right]
    rfl

def claim_22 : Prop :=
  ∀ (X : Type) [DistribLattice X] [BoundedOrder X] (a : X), interior a →
    ∃! V, IdNull a V

theorem prove_claim_22 : claim_22 := by
  intro X _ _ a _
  have m := med_fit a
  have f : IdNull a (medOp a) := by
    apply build_null m
    · intro x y
      unfold medOp lo
      rw [inf_comm x y,sup_comm (x ⊓ a)]
    · intro x
      simp [medOp,lo]
    · intro x y z _ _ _ h
      exact sup_le_sup (inf_le_inf h le_rfl) (sup_le_sup (inf_le_inf h le_rfl) le_rfl)
    · intro x y z _ _ _
      apply dist_proj (a := a)
      · rw [(m _ _).1,(m x _).1]; unfold lo
        rw [(m _ _).1,(m y _).1]
        exact sup_assoc _ _ _
      · rw [(m _ _).2,(m x _).2]; unfold hi
        rw [(m _ _).2,(m y _).2]
        exact inf_assoc _ _ _
  refine ⟨_,f,?_⟩
  intro V h
  funext x y
  exact dist_proj ((h.fit x y).1.trans (m x y).1.symm)
    ((h.fit x y).2.trans (m x y).2.symm)

def seven : Sublattice Eight where
  carrier := {x | x ≠ Eight.mid}
  supClosed' := by
    have h : ∀ x y : Eight, x ≠ .mid → y ≠ .mid → x ⊔ y ≠ Eight.mid := by decide
    exact fun x i y j => h x y i j
  infClosed' := by
    have h : ∀ x y : Eight, x ≠ .mid → y ≠ .mid → x ⊓ y ≠ Eight.mid := by decide
    exact fun x i y j => h x y i j

instance : BoundedOrder seven where
  bot := ⟨.bt,show Eight.bt ≠ Eight.mid by decide⟩
  top := ⟨.tp,show Eight.tp ≠ Eight.mid by decide⟩
  bot_le x := show Eight.bt ≤ x.val from bot_le
  le_top x := show x.val ≤ Eight.tp from le_top

def axis7 : seven := ⟨.ax,show Eight.ax ≠ Eight.mid by decide⟩
def point7 : seven := ⟨.pl,show Eight.pl ≠ Eight.mid by decide⟩
def other7 : seven := ⟨.qr,show Eight.qr ≠ Eight.mid by decide⟩

def claim_23 : Prop :=
  ∃ (X : Type) (_ : Lattice X) (_ : BoundedOrder X) (a : X),
    interior a ∧ ¬∃ V, IdNull a V

theorem prove_claim_23 : claim_23 := by
  refine ⟨seven,inferInstance,inferInstance,axis7,⟨?_,?_⟩,?_⟩
  · exact fun h => (by decide : Eight.ax ≠ .bt) (congrArg Subtype.val h)
  · exact fun h => (by decide : Eight.ax ≠ .tp) (congrArg Subtype.val h)
  rintro ⟨V,h⟩
  obtain ⟨l,u⟩ := h.fit point7 other7
  have rigid : ∀ b : Eight, Fits .ax .pl .qr b → b = .mid := by unfold Fits lo hi; decide
  exact (show (V point7 other7).val ≠ Eight.mid from (V point7 other7).property)
    (rigid _ ⟨congrArg Subtype.val l,congrArg Subtype.val u⟩)

noncomputable def limitL (a x : L) := if x ≤ a then x else a
noncomputable def maxNull (a x y : L) :=
  if x = ⊥ then limitL a y else if y = ⊥ then limitL a x else hi a x y

omit [BoundedOrder L] in
theorem limit_bnd (a x : L) : limitL a x ≤ a := by
  unfold limitL
  split <;> order

omit [BoundedOrder L] in
theorem limit_fix (h : x ≤ a) : limitL a x = x := ite_eq_left h

theorem limit_zero (ha : a ≠ ⊥) (hx : x ≠ ⊥) : limitL a x ≠ ⊥ := by
  unfold limitL
  split <;> assumption

theorem max_comm (a x y : L) : maxNull a x y = maxNull a y x := by
  unfold maxNull hi
  rw [inf_comm]
  split_ifs <;> grind

theorem max_sup (a x y : L) (hx : x ≠ ⊥) (hy : y ≠ ⊥) :
    a ≤ maxNull a x y := by
  rw [maxNull,ite_eq_right hx,ite_eq_right hy]
  exact le_inf le_sup_right le_sup_right

theorem max_assoc_left (ha : a ≠ ⊥) (y z : L) :
    maxNull a (maxNull a ⊥ y) z = maxNull a ⊥ (maxNull a y z) := by
  have l (u : L) : maxNull a ⊥ u = limitL a u := by simp [maxNull]
  by_cases h : y = ⊥
  · rw [h,l,l,limit_fix bot_le,l,limit_fix (limit_bnd _ _)]
  rw [l,l]
  by_cases g : z = ⊥
  · rw [g,max_comm a _ ⊥,max_comm a y ⊥,l,l]
  have b := max_sup a y z h g
  have r : limitL a (maxNull a y z) = a := by
    unfold limitL
    split
    · exact le_antisymm (by assumption) b
    · rfl
  rw [r,maxNull,ite_eq_right (limit_zero ha h),ite_eq_right g,
    hi,sup_eq_right.mpr (limit_bnd a y),inf_eq_left.mpr le_sup_right]

theorem max_law (ha : interior a) : NullLaw a (maxNull a) := by
  refine ⟨max_comm a,?_,?_,?_,?_⟩
  · intro x y z
    by_cases h : x = ⊥
    · subst x;exact max_assoc_left ha.1 _ _
    by_cases g : y = ⊥
    · subst y
      rw [max_comm a x ⊥,max_assoc_left ha.1,max_comm a x z,← max_assoc_left ha.1,max_comm a _ x]
    by_cases k : z = ⊥
    · subst z
      rw [max_comm a _ ⊥,max_comm a y ⊥,max_comm a x y,← max_assoc_left ha.1,max_comm a _ x]
    have u : maxNull a x y ≠ ⊥ := fun w => ha.1 (bot_unique ((max_sup a _ _ h g).trans_eq w))
    have v : maxNull a y z ≠ ⊥ := fun w => ha.1 (bot_unique ((max_sup a _ _ g k).trans_eq w))
    have ev (r s : L) (er : r ≠ ⊥) (es : s ≠ ⊥) : maxNull a r s = hi a r s := by
      rw [maxNull,ite_eq_right er,ite_eq_right es]
    rw [ev _ _ u k,ev _ _ h v]
    unfold hi
    rw [sup_eq_left.mpr (max_sup a x y h g),sup_eq_left.mpr (max_sup a y z g k)]
    simp [maxNull,h,g,k,hi,inf_assoc]
  · intro x y z h
    by_cases e : z = ⊥
    · rw [e,max_comm _ x,max_comm _ y]
      simp only [maxNull,limitL]
      split_ifs <;> order
    by_cases k : y = ⊥
    · rw [show x = y from le_antisymm h (k.trans_le bot_le)]
    by_cases g : x = ⊥
    · rw [g,maxNull,ite_eq_left rfl]
      exact (limit_bnd _ _).trans (max_sup a y z k e)
    simp only [maxNull,ite_eq_right k,ite_eq_right e,ite_eq_right g,hi]
    exact inf_le_inf (sup_le_sup h le_rfl) le_rfl
  · intro x k
    rw [max_comm,maxNull,ite_eq_left rfl,limit_fix k]
  · intro x k
    have g : x ≠ ⊥ := fun w => ha.1 (bot_unique (k.trans_eq w))
    have z : (⊤ : L) ≠ ⊥ := fun w => ha.1 (bot_unique (le_top.trans_eq w))
    simp [maxNull,g,z,hi,k]

theorem max_dominates (f : NullLaw a V) (x y : L) : V x y ≤ maxNull a x y := by
  have c (v : L) : V v ⊥ ≤ limitL a v := by
    unfold limitL
    split
    · exact (f.bot v (by assumption)).le
    · exact (f.other v ⊥ a bot_le).trans_eq (f.zero v)
  have e (u v : L) : V u v ≤ u ⊔ a :=
    (f.mono u (u ⊔ a) v le_sup_left).trans
      ((f.other _ _ ⊤ le_top).trans_eq (f.top _ le_sup_right))
  unfold maxNull
  split
  · subst x; rw [f.comm];exact c _
  split
  · subst y; exact c _
  exact le_inf (e _ _) ((f.comm x y).trans_le (e _ _))

theorem dual_law (f : NullLaw a V) :
    NullLaw (L := Lᵒᵈ) a V := by
  refine ⟨f.comm,f.assoc,?_,f.top,f.bot⟩
  exact fun x y z e => f.mono y x z e

def claim_24 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a : X), interior a →
    ∃ F G, NullLaw a F ∧ NullLaw a G ∧
      ∀ V, NullLaw a V → ∀ x y, F x y ≤ V x y ∧ V x y ≤ G x y

theorem prove_claim_24 : claim_24 := by
  intro X _ _ a k
  refine ⟨maxNull (L := Xᵒᵈ) a,maxNull a,?_,max_law k,?_⟩
  · exact dual_law (L := Xᵒᵈ) (max_law (L := Xᵒᵈ) (a := a) ⟨k.2,k.1⟩)
  intro V h x y
  exact ⟨max_dominates (L := Xᵒᵈ) (dual_law h) x y,max_dominates h x y⟩

def claim_25 : Prop :=
  ∃ (X : Type) (_ : Lattice X) (_ : BoundedOrder X) (a : X),
    interior a ∧ ∃ F G, NullLaw a F ∧ NullLaw a G ∧
      (∀ V, NullLaw a V → ∀ x y, F x y ≤ V x y ∧ V x y ≤ G x y) ∧
      ¬IdNull a F ∧ ¬IdNull a G

theorem prove_claim_25 : claim_25 := by
  have i : interior axis7 := by
    exact ⟨fun h => (by decide : Eight.ax ≠ .bt) (congrArg Subtype.val h),
      fun h => (by decide : Eight.ax ≠ .tp) (congrArg Subtype.val h)⟩
  obtain ⟨F,G,h,g,p⟩ := prove_claim_24 seven axis7 i
  have no (V) (f : IdNull axis7 V) : False := by
    obtain ⟨l,u⟩ := f.fit point7 other7
    have rigid : ∀ b : Eight, Fits .ax .pl .qr b → b = .mid := by unfold Fits lo hi; decide
    exact (show (V point7 other7).val ≠ Eight.mid from (V point7 other7).property)
      (rigid _ ⟨congrArg Subtype.val l,congrArg Subtype.val u⟩)
  exact ⟨seven,inferInstance,inferInstance,axis7,i,F,G,h,g,p,no _,no _⟩

end Audit.A4171
