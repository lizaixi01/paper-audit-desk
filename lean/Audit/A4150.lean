import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4150

open scoped Classical

variable {L : Type} [Lattice L]

def opInterval (a b : L) (x : L) : Prop := a ≤ x ∧ x ≤ b

def highPart [BoundedOrder L] (a x : L) : Prop := a ≤ x ∧ x < ⊤

def offAxis (a x : L) : Prop := ¬ x ≤ a ∧ ¬ a ≤ x

def inside [BoundedOrder L] (a : L) : Prop := a ≠ ⊥ ∧ a ≠ ⊤

def incrOn (S : L → Prop) (f : L → L → L) : Prop :=
  ∀ ⦃x y z : L⦄, S x → S y → S z → x ≤ y → f x z ≤ f y z ∧ f z x ≤ f z y

def symOn (S : L → Prop) (f : L → L → L) : Prop :=
  ∀ ⦃x y : L⦄, S x → S y → f x y = f y x

def internalOn (S : L → Prop) (f : L → L → L) : Prop :=
  ∀ ⦃x y : L⦄, S x → S y → S (f x y)

def boundedOn (S : L → Prop) (f : L → L → L) : Prop :=
  ∀ ⦃x y : L⦄, S x → S y → f x y ≤ x ⊓ y

def assocOn (S : L → Prop) (f : L → L → L) : Prop :=
  ∀ ⦃x y z : L⦄, S x → S y → S z → f (f x y) z = f x (f y z)

structure OpLaws (S : L → Prop) (f : L → L → L) : Prop where
  closed : internalOn S f
  comm : symOn S f
  assoc : assocOn S f
  mono : incrOn S f

structure NormOn (S : L → Prop) (b : L) (f : L → L → L) : Prop extends OpLaws S f where
  unit : ∀ ⦃x : L⦄, S x → f b x = x

structure SubOn (S : L → Prop) (f : L → L → L) : Prop extends OpLaws S f where
  bound : boundedOn S f

def univP (_ : L) : Prop := True
def above (a x : L) : Prop := a ≤ x
def below (a x : L) : Prop := x ≤ a

variable {a b : L} {f g : L → L → L} {S : L → Prop}

theorem symmetric_mono (hc : symOn S f)
    (hm : ∀ ⦃x y z⦄, S x → S y → S z → x ≤ y → f x z ≤ f y z) :
    incrOn S f := by
  intro x y z hx hy hz h
  refine ⟨hm hx hy hz h,?_⟩
  rw [hc hz hx,hc hz hy]
  exact hm hx hy hz h

theorem tnorm_sub (h : NormOn S b f) (hb : S b) (ht : ∀ x, S x → x ≤ b) :
    SubOn S f := by
  refine ⟨h.toOpLaws,?_⟩
  intro x y hx hy
  apply le_inf
  · simpa only [h.comm hx hb,h.unit hx] using (h.mono hy hb hx (ht y hy)).2
  · simpa only [h.unit hy] using (h.mono hx hb hy (ht x hx)).1

theorem sub_lower (h : SubOn S f) (ha : S a) (hl : ∀ x, S x → a ≤ x) :
    ∀ ⦃x⦄, S x → f a x = a := by
  intro x hx
  exact le_antisymm ((h.bound ha hx).trans inf_le_left) (hl _ (h.closed ha hx))

theorem meet_norm (_hab : a ≤ b) : NormOn (opInterval a b) b (fun x y => x ⊓ y) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro x y hx hy
    exact ⟨le_inf hx.1 hy.1,inf_le_left.trans hx.2⟩
  · exact fun _ _ _ _ => inf_comm _ _
  · exact fun _ _ _ _ _ _ => inf_assoc _ _ _
  · intro x y z _ _ _ h
    exact ⟨inf_le_inf h le_rfl,inf_le_inf le_rfl h⟩
  · intro x hx
    exact inf_eq_right.mpr hx.2

noncomputable def drastic (a b x y : L) : L :=
  if x = b ∨ y = b then x ⊓ y else a

theorem drastic_norm (hab : a ≤ b) : NormOn (opInterval a b) b (drastic a b) := by
  have u : ∀ x, opInterval a b x → drastic a b b x = x :=
    fun x hx => by simp [drastic,inf_eq_right.mpr hx.2]
  have v : ∀ x, opInterval a b x → drastic a b x b = x :=
    fun x hx => by simp [drastic,inf_eq_left.mpr hx.2]
  have cl : internalOn (opInterval a b) (drastic a b) := by
    intro x y hx hy
    unfold drastic
    split
    · exact ⟨le_inf hx.1 hy.1,inf_le_left.trans hx.2⟩
    · exact ⟨le_rfl,hab⟩
  have cm : symOn (opInterval a b) (drastic a b) := by
    intro x y _ _
    simp [drastic,or_comm,inf_comm]
  refine ⟨⟨cl,cm,?_,symmetric_mono cm ?_⟩,fun x hx => u x hx⟩
  · intro x y z hx hy hz
    by_cases e : x=b
    · subst x
      rw [u y hy,u _ (cl hy hz)]
    by_cases d : y=b
    · subst y
      rw [v x hx,u z hz]
    by_cases c : z=b
    · subst z
      rw [v _ (cl hx hy),v y hy]
    by_cases f : a=b
    · exact (e (le_antisymm hx.2 (f ▸ hx.1))).elim
    simp [drastic,e,d,c,f]
  · intro x y z hx hy hz h
    by_cases c : z=b
    · subst z
      rwa [v x hx,v y hy]
    by_cases d : x=b
    · have e := le_antisymm hy.2 (d ▸ h)
      rw [d,e]
    simpa only [drastic,ite_eq_right (not_or.mpr ⟨d,c⟩)] using (cl hy hz).1

variable [BoundedOrder L]

def claim_1 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (u v : X), u ≤ v →
    NormOn (opInterval u v) v (fun x y => x ⊓ y) ∧
    NormOn (opInterval u v) v (drastic u v) ∧
    ∀ T, NormOn (opInterval u v) v T →
      (∀ x, opInterval u v x → T u x = u) ∧
      (∀ x y, opInterval u v x → opInterval u v y → drastic u v x y ≤ T x y ∧ T x y ≤ x ⊓ y)

theorem prove_claim_1 : claim_1 := by
  intro X _ _ u v h
  refine ⟨meet_norm h,drastic_norm h,?_⟩
  intro T hn
  have hs := tnorm_sub hn ⟨h,le_rfl⟩ (fun _ hl => hl.2)
  refine ⟨fun _ hx => sub_lower hs ⟨le_rfl,h⟩ (fun _ hl => hl.1) hx,?_⟩
  intro x y hx hy
  refine ⟨?_,hs.bound hx hy⟩
  unfold drastic
  split
  · rename_i hm
    rcases hm with rfl|rfl
    · rw [hn.unit hy]
      exact inf_le_right
    · rw [hn.comm hx hy,hn.unit hx]
      exact inf_le_left
  · exact (hn.closed hx hy).1

noncomputable def sum31 (a : L) (f g : L → L → L) (x y : L) : L :=
  if a ≤ x ∧ a ≤ y then f x y else
  if x ≤ a ∧ y ≤ a then g x y else x ⊓ y

def isSum31 (a : L) (f g H : L → L → L) : Prop :=
  ∀ x y, ((a ≤ x ∧ a ≤ y) → H x y = f x y) ∧
    ((x ≤ a ∧ y ≤ a) → H x y = g x y) ∧
    (¬(a ≤ x ∧ a ≤ y) → ¬(x ≤ a ∧ y ≤ a) → H x y = x ⊓ y)

def claim_2 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a : X), inside a →
    ∀ f g, NormOn (above a) ⊤ f → NormOn (below a) a g →
    isSum31 a f g (sum31 a f g)

theorem prove_claim_2 : claim_2 := by
  intro X _ _ a _ f g hf hg x y
  refine ⟨fun h => ite_eq_left h,?_,fun hi hj => by simp only [sum31,ite_eq_right hi,ite_eq_right hj]⟩
  intro h
  by_cases p : a ≤ x ∧ a ≤ y
  · have hx := le_antisymm h.1 p.1
    have hy := le_antisymm h.2 p.2
    subst x y
    have hs := tnorm_sub hf le_top (fun _ _ => le_top)
    have ht : f a a = a := sub_lower hs le_rfl (fun _ h => h) le_rfl
    rw [sum31,ite_eq_left p,ht,hg.unit (show below a a from le_rfl)]
  · simp only [sum31,ite_eq_right p,ite_eq_left h]

def separated31 (a : L) : Prop :=
  ∀ x, offAxis a x →
    (∀ y, highPart a y → offAxis y x) ∧
    (∀ y, ⊥ < y → y ≤ a → offAxis y x)

def claim_3 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a : X), inside a →
  ∀ f g, NormOn (above a) ⊤ f → NormOn (below a) a g →
    (NormOn univP ⊤ (sum31 a f g) ↔ separated31 a)

theorem upper_meet (a : L) : NormOn (above a) ⊤ (fun x y => x ⊓ y) := by
  have e : above a = opInterval a ⊤ := by ext; simp [above,opInterval]
  rw [e]
  exact meet_norm le_top

theorem lower_meet (a : L) : NormOn (below a) a (fun x y => x ⊓ y) := by
  have e : below a = opInterval ⊥ a := by ext; simp [below,opInterval]
  rw [e]
  exact meet_norm bot_le

theorem global_meet : NormOn (univP : L → Prop) ⊤ (fun x y => x ⊓ y) := by
  have e : (univP : L → Prop) = above ⊥ := by ext; simp [univP,above]
  rw [e]
  exact upper_meet _

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  let a : Fin 3 × Fin 3 := (1,1)
  let x : Fin 3 × Fin 3 := (2,0)
  let y : Fin 3 × Fin 3 := (2,1)
  have hi : inside a := by unfold inside a; decide
  have e : sum31 a (fun r s => r ⊓ s) (fun r s => r ⊓ s) = (fun r s => r ⊓ s) := by
    ext r s <;> simp [sum31]
  have z := (h _ a hi _ _ (upper_meet a) (lower_meet a)).mp (e.symm ▸ global_meet)
  have hx : offAxis a x := by unfold offAxis x a; decide
  have hy : highPart a y := by
    refine ⟨by unfold a y; decide,lt_of_le_of_ne le_top ?_⟩
    unfold y
    decide
  exact ((z x hx).1 y hy).1 (by unfold x y; decide)

noncomputable def sum32 (a : L) (f g : L → L → L) (x y : L) : L :=
  if highPart a x ∧ highPart a y then f x y else
  if x < a ∧ y < a then g x y else
  if (x < a ∧ highPart a y) ∨ (highPart a x ∧ y < a) ∨ x = ⊤ ∨ y = ⊤ then
    x ⊓ y else g (x ⊓ a) (y ⊓ a)

variable {x y z : L}

theorem left_top32 : sum32 a f g ⊤ x = x := by
  simp [sum32,highPart,not_top_lt]

theorem right_top32 : sum32 a f g x ⊤ = x := by
  simp [sum32,highPart,not_top_lt]

theorem upper_pair32 (hx : highPart a x) (hy : highPart a y) :
    sum32 a f g x y = f x y := by
  exact ite_eq_left ⟨hx,hy⟩

theorem lower_pair32 (hx : x < a) (hy : y < a) :
    sum32 a f g x y = g x y := by
  rw [sum32,ite_eq_right (fun h => hx.not_ge h.1.1),ite_eq_left ⟨hx,hy⟩]

theorem global_bound32 (h : incrOn univP (sum32 a f g)) :
    ∀ x y, sum32 a f g x y ≤ x ⊓ y := by
  intro x y
  apply le_inf
  · simpa only [right_top32] using (h (x:=y) (y:=⊤) (z:=x) trivial trivial trivial le_top).2
  · simpa only [left_top32] using (h (x:=x) (y:=⊤) (z:=y) trivial trivial trivial le_top).1

theorem half_bounds32 (h : incrOn univP (sum32 a f g)) :
    boundedOn (highPart a) f ∧ boundedOn (· < a) g := by
  constructor
  · intro x y hx hy
    rw [← upper_pair32 (f:=f) (g:=g) hx hy]
    exact global_bound32 h _ _
  · intro x y hx hy
    rw [← lower_pair32 (g:=g) (f:=f) hx hy]
    exact global_bound32 h _ _

def claim_4 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a : X), inside a →
  ∀ f g, internalOn (above a) f → internalOn (below a) g →
    incrOn univP (sum32 a f g) →
    boundedOn (highPart a) f ∧ boundedOn (· < a) g

theorem prove_claim_4 : claim_4 :=
  fun _ _ _ _ _ _ _ _ _ => half_bounds32

omit [BoundedOrder L] in
theorem cap_strict (hx : ¬a ≤ x) : x ⊓ a < a :=
  lt_of_le_of_ne inf_le_right (fun e => hx (e ▸ inf_le_left : a ≤ x))

def claim_5 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a : X), inside a →
    ∀ x, offAxis a x → x ⊓ a < a

theorem prove_claim_5 : claim_5 := fun _ _ _ _ _ _ h => cap_strict h.2

def gapFixed (a : L) (g : L → L → L) : Prop :=
  ∀ x, offAxis a x → g (x ⊓ a) a = x ⊓ a

def noGapLoss (a : L) (g : L → L → L) : Prop :=
  {x | offAxis a x ∧ g (x ⊓ a) a < x ⊓ a} = ∅

def gapOptions (a : L) (g : L → L → L) : Prop :=
  {x | offAxis a x} = ∅ ∨ gapFixed a g

omit [BoundedOrder L] in
theorem options_iff_fixed : gapOptions a g ↔ gapFixed a g := by
  refine ⟨?_,Or.inr⟩
  rintro (e|h)
  · intro x hx
    have t : x ∈ {x | offAxis a x} := hx
    rw [e] at t
    exact t.elim
  · exact h

omit [BoundedOrder L] in
theorem no_gap_iff (hb : boundedOn (below a) g) :
    noGapLoss a g ↔ gapFixed a g := by
  constructor
  · intro h x hx
    have le := (hb (x:=x ⊓ a) (y:=a) inf_le_right le_rfl).trans inf_le_left
    apply le_antisymm le
    by_contra h'
    have t : x ∈ {z | offAxis a z ∧ g (z ⊓ a) a < z ⊓ a} := ⟨hx,lt_of_le_not_ge le h'⟩
    rw [show _ = (∅ : Set L) from h] at t
    exact t.elim
  · intro h
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨hx,hd⟩
    exact hd.ne (h x hx)

theorem inherits32 (h : incrOn univP (sum32 a f g)) :
    incrOn (highPart a) f ∧ incrOn (· < a) g := by
  constructor
  · intro x y z hx hy hz hxy
    have d := h (z:=z) trivial trivial trivial hxy
    rwa [upper_pair32 hx hz,upper_pair32 hy hz,upper_pair32 hz hx,upper_pair32 hz hy] at d
  · intro x y z hx hy hz hxy
    have d := h (z:=z) trivial trivial trivial hxy
    rwa [lower_pair32 hx hz,lower_pair32 hy hz,lower_pair32 hz hx,lower_pair32 hz hy] at d

theorem fixed_of_incr32 (ha : a ≠ ⊤) (h : incrOn univP (sum32 a f g)) :
    gapFixed a g := by
  intro x hx
  have hxa : x ⊓ a < a := cap_strict hx.2
  have hp : highPart a a := ⟨le_rfl,lt_of_le_of_ne le_top ha⟩
  have hn : x ≠ ⊤ := fun e => hx.2 (e.symm ▸ le_top)
  have hh : ¬highPart a x := fun h => hx.2 h.1
  have he : sum32 a f g x a = g (x ⊓ a) a := by
    simp [sum32,hh,show ¬x<a from fun l => hx.1 l.le,hn,ha]
  have hc : sum32 a f g (x ⊓ a) a = x ⊓ a := by
    have ht : ¬ highPart a (x ⊓ a) := fun h => hxa.not_ge h.1
    simp [sum32,ht,hxa,hp]
  have upper := global_bound32 h x a
  have lower := (h (x:=x ⊓ a) (y:=x) (z:=a) trivial trivial trivial inf_le_left).1
  rw [he] at upper
  rw [hc,he] at lower
  exact le_antisymm upper lower

theorem lower_low32 (hx : ¬a ≤ x) (hy : ¬a ≤ y) :
    sum32 a f g x y = g (x ⊓ a) (y ⊓ a) := by
  have nx : ¬highPart a x := fun h => hx h.1
  have ny : ¬highPart a y := fun h => hy h.1
  have xt : x ≠ ⊤ := fun e => hx (e.symm ▸ le_top)
  have yt : y ≠ ⊤ := fun e => hy (e.symm ▸ le_top)
  by_cases h : x < a ∧ y < a
  · rw [lower_pair32 h.1 h.2,inf_eq_left.mpr h.1.le,inf_eq_left.mpr h.2.le]
  · simp [sum32,nx,ny,xt,yt,h]

theorem low_high32 (h : gapFixed a g) (hx : ¬a ≤ x) (hy : highPart a y) :
    sum32 a f g x y = x ⊓ a := by
  have nx : ¬highPart a x := fun m => hx m.1
  have xt : x ≠ ⊤ := fun e => hx (e.symm ▸ le_top)
  by_cases hx' : x ≤ a
  · have hl := lt_of_le_not_ge hx' hx
    simp [sum32,nx,hy.1.not_gt,hl,hy,inf_eq_left.mpr (hx'.trans hy.1),inf_eq_left.mpr hx']
  · have nl : ¬ x < a := fun l => hx' l.le
    simp [sum32,nx,nl,xt,hy.2.ne,inf_eq_right.mpr hy.1,h x ⟨hx',hx⟩]

theorem high_low32 (h : gapFixed a g) (hg : symOn (below a) g)
    (hx : highPart a x) (hy : ¬a ≤ y) :
    sum32 a f g x y = y ⊓ a := by
  have ny : ¬highPart a y := fun m => hy m.1
  have yt : y ≠ ⊤ := fun e => hy (e.symm ▸ le_top)
  by_cases hy' : y ≤ a
  · have hl := lt_of_le_not_ge hy' hy
    simp [sum32,ny,hx.1.not_gt,hl,hx,inf_eq_right.mpr (hy'.trans hx.1),inf_eq_left.mpr hy']
  · have nl : ¬ y < a := fun l => hy' l.le
    simp [sum32,ny,nl,yt,hx.2.ne,inf_eq_right.mpr hx.1]
    rw [hg (x:=a) (y:=y ⊓ a) le_rfl inf_le_right,h y ⟨hy',hy⟩]

theorem split32 (a x : L) : x = ⊤ ∨ highPart a x ∨ ¬a ≤ x := by
  by_cases he : x=⊤
  · exact Or.inl he
  by_cases h : a ≤ x
  · exact Or.inr (Or.inl ⟨h,lt_of_le_of_ne le_top he⟩)
  exact Or.inr (Or.inr h)

theorem sym32 (hf : symOn (above a) f) (hg : symOn (below a) g)
    (h : gapFixed a g) : symOn univP (sum32 a f g) := by
  intro x y _ _
  rcases split32 a x with rfl|hx|hx
  · rw [left_top32,right_top32]
  · rcases split32 a y with rfl|hy|hy
    · rw [left_top32,right_top32]
    · rw [upper_pair32 hx hy,upper_pair32 hy hx]
      exact hf hx.1 hy.1
    · rw [high_low32 h hg hx hy,low_high32 h hy hx]
  · rcases split32 a y with rfl|hy|hy
    · rw [left_top32,right_top32]
    · rw [low_high32 h hx hy,high_low32 h hg hy hx]
    · rw [lower_low32 hx hy,lower_low32 hy hx]
      exact hg inf_le_right inf_le_right

theorem bounds_from_half32 (bf : boundedOn (highPart a) f)
    (bg : boundedOn (· < a) g) (hg : symOn (below a) g)
    (h : gapFixed a g) : boundedOn univP (sum32 a f g) := by
  intro x y _ _
  rcases split32 a x with rfl|hx|hx
  · simp [left_top32]
  · rcases split32 a y with rfl|hy|hy
    · simp [right_top32]
    · rw [upper_pair32 hx hy]
      exact bf hx hy
    · rw [high_low32 h hg hx hy]
      exact le_inf (inf_le_right.trans hx.1) inf_le_left
  · rcases split32 a y with rfl|hy|hy
    · simp [right_top32]
    · rw [low_high32 h hx hy]
      exact le_inf inf_le_left (inf_le_right.trans hy.1)
    · rw [lower_low32 hx hy]
      exact (bg (cap_strict hx) (cap_strict hy)).trans (inf_le_inf inf_le_left inf_le_left)

theorem mono32 (hf : symOn (above a) f) (hg : symOn (below a) g)
    (cl : internalOn (above a) f) (bf : boundedOn (highPart a) f)
    (bg : boundedOn (· < a) g) (mf : incrOn (highPart a) f) (mg : incrOn (· < a) g)
    (h : gapFixed a g) : incrOn univP (sum32 a f g) := by
  have bd := bounds_from_half32 bf bg hg h
  apply symmetric_mono (sym32 hf hg h)
  intro x y z _ _ _ hxy
  by_cases hy : y = ⊤
  · rw [hy,left_top32]
    exact (bd (x:=x) (y:=z) trivial trivial).trans inf_le_right
  have yt := lt_of_le_of_ne le_top hy
  have xt := lt_of_le_of_ne (hxy.trans le_top) (ne_of_lt (lt_of_le_of_lt hxy yt))
  rcases split32 a z with rfl|hz|hz
  · rwa [right_top32,right_top32]
  · by_cases hx : a ≤ x
    · have ux : highPart a x := ⟨hx,xt⟩
      have uy : highPart a y := ⟨hx.trans hxy,yt⟩
      rw [upper_pair32 ux hz,upper_pair32 uy hz]
      exact (mf ux uy hz hxy).1
    · rw [low_high32 h hx hz]
      by_cases ay : a ≤ y
      · rw [upper_pair32 ⟨ay,yt⟩ hz]
        exact inf_le_right.trans (cl ay hz.1)
      · rw [low_high32 h ay hz]
        exact inf_le_inf hxy le_rfl
  · by_cases ay : a ≤ y
    · rw [high_low32 h hg ⟨ay,yt⟩ hz]
      by_cases hx : a ≤ x
      · rw [high_low32 h hg ⟨hx,xt⟩ hz]
      · rw [lower_low32 hx hz]
        exact (bg (cap_strict hx) (cap_strict hz)).trans inf_le_right
    · have hx : ¬a ≤ x := fun e => ay (e.trans hxy)
      rw [lower_low32 hx hz,lower_low32 ay hz]
      exact (mg (cap_strict hx) (cap_strict ay) (cap_strict hz) (inf_le_inf hxy le_rfl)).1

def claim_6 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a : X), inside a →
    ∀ f g, internalOn (above a) f → internalOn (below a) g →
      symOn (above a) f → symOn (below a) g →
      boundedOn (above a) f → boundedOn (below a) g →
      let I := incrOn univP (sum32 a f g)
      let J := incrOn (highPart a) f ∧ incrOn (· < a) g
      (I ↔ J ∧ noGapLoss a g) ∧ (J ∧ noGapLoss a g ↔ J ∧ gapOptions a g) ∧
        (J ∧ gapOptions a g ↔ I)

theorem prove_claim_6 : claim_6 := by
  intro X _ _ a ha f g cf _ hf hg bf bg
  have b1 : boundedOn (highPart a) f := fun _ _ hx hy => bf hx.1 hy.1
  have b2 : boundedOn (· < a) g := fun _ _ hx hy => bg hx.le hy.le
  dsimp only
  rw [no_gap_iff bg,options_iff_fixed]
  have e : incrOn univP (sum32 a f g) ↔
      (incrOn (highPart a) f ∧ incrOn (· < a) g) ∧ gapFixed a g :=
    ⟨fun h => ⟨inherits32 h,fixed_of_incr32 ha.2 h⟩,
     fun h => mono32 hf hg cf b1 b2 h.1.1 h.1.2 h.2⟩
  exact ⟨e,Iff.rfl,e.symm⟩

theorem assoc32 (cf : internalOn (above a) f) (af : assocOn (above a) f)
    (ag : assocOn (below a) g) (hg : symOn (below a) g)
    (bf : boundedOn (highPart a) f) (bg : boundedOn (· < a) g)
    (h : gapFixed a g) : assocOn univP (sum32 a f g) := by
  have hot (u v : L) (hu : highPart a u) (hv : highPart a v) :
      highPart a (f u v) :=
    ⟨cf hu.1 hv.1,lt_of_le_of_lt ((bf hu hv).trans inf_le_left) hu.2⟩
  have cold (u v : L) (hu : ¬a ≤ u) (hv : ¬a ≤ v) :
      g (u ⊓ a) (v ⊓ a) < a :=
    lt_of_le_of_lt ((bg (cap_strict hu) (cap_strict hv)).trans inf_le_left) (cap_strict hu)
  intro x y z _ _ _
  rcases split32 a x with rfl|hx|hx <;> rcases split32 a y with rfl|hy|hy <;>
    rcases split32 a z with rfl|hz|hz <;> try simp only [left_top32,right_top32]
  · rw [upper_pair32 hx hy,upper_pair32 hy hz,upper_pair32 (hot _ _ hx hy) hz,
        upper_pair32 hx (hot _ _ hy hz)]
    exact af hx.1 hy.1 hz.1
  · rw [upper_pair32 hx hy,high_low32 h hg hy hz,high_low32 h hg (hot _ _ hx hy) hz,
        high_low32 h hg hx (cap_strict hz).not_ge,inf_eq_left.mpr (cap_strict hz).le]
  · rw [high_low32 h hg hx hy,low_high32 h hy hz,
        low_high32 h (cap_strict hy).not_ge hz,high_low32 h hg hx (cap_strict hy).not_ge]
  · rw [high_low32 h hg hx hy,lower_low32 hy hz,
        lower_low32 (cap_strict hy).not_ge hz,
        high_low32 h hg hx (cold y z hy hz).not_ge,
        inf_eq_left.mpr (cap_strict hy).le,inf_eq_left.mpr (cold y z hy hz).le]
  · rw [low_high32 h hx hy,upper_pair32 hy hz,low_high32 h (cap_strict hx).not_ge hz,
        low_high32 h hx (hot _ _ hy hz),inf_eq_left.mpr (cap_strict hx).le]
  · rw [low_high32 h hx hy,high_low32 h hg hy hz,lower_low32 (cap_strict hx).not_ge hz,
        lower_low32 hx (cap_strict hz).not_ge,inf_eq_left.mpr (cap_strict hz).le,
        inf_eq_left.mpr (cap_strict hx).le]
  · rw [lower_low32 hx hy,low_high32 h hy hz,low_high32 h (cold x y hx hy).not_ge hz,
        lower_low32 hx (cap_strict hy).not_ge,inf_eq_left.mpr (cap_strict hy).le,
        inf_eq_left.mpr (cold x y hx hy).le]
  · rw [lower_low32 hx hy,lower_low32 hy hz,
        lower_low32 (cold x y hx hy).not_ge hz,lower_low32 hx (cold y z hy hz).not_ge,
        inf_eq_left.mpr (cold x y hx hy).le,inf_eq_left.mpr (cold y z hy hz).le]
    exact ag inf_le_right inf_le_right inf_le_right

theorem iff_operational32 (ha : a ≠ ⊤) (hf : OpLaws (above a) f)
    (hg : OpLaws (below a) g) :
    NormOn univP ⊤ (sum32 a f g) ↔
    boundedOn (highPart a) f ∧ boundedOn (· < a) g ∧ gapFixed a g := by
  constructor
  · intro p
    exact ⟨(half_bounds32 p.mono).1,(half_bounds32 p.mono).2,fixed_of_incr32 ha p.mono⟩
  · rintro ⟨bf,bg,h⟩
    refine ⟨⟨fun _ _ _ _ => trivial,sym32 hf.comm hg.comm h,
      assoc32 hf.closed hf.assoc hg.assoc hg.comm bf bg h,?_⟩,fun _ _ => left_top32⟩
    exact mono32 hf.comm hg.comm hf.closed bf bg
      (fun _ _ _ hx hy hz => hf.mono hx.1 hy.1 hz.1)
      (fun _ _ _ hx hy hz => hg.mono hx.le hy.le hz.le) h

def claim_7 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a : X), inside a →
  ∀ f g, SubOn (above a) f → SubOn (below a) g →
    (NormOn univP ⊤ (sum32 a f g) ↔ noGapLoss a g) ∧
    (noGapLoss a g ↔ gapOptions a g) ∧
    (gapOptions a g ↔ NormOn univP ⊤ (sum32 a f g))

theorem prove_claim_7 : claim_7 := by
  intro X _ _ a ha f g hf hg
  rw [no_gap_iff hg.bound,options_iff_fixed]
  have e : NormOn univP ⊤ (sum32 a f g) ↔ gapFixed a g := by
    rw [iff_operational32 ha.2 hf.toOpLaws hg.toOpLaws]
    have bf : boundedOn (highPart a) f := fun _ _ hx hy => hf.bound hx.1 hy.1
    have bg : boundedOn (· < a) g := fun _ _ hx hy => hg.bound hx.le hy.le
    simp only [bf,bg,true_and]
  exact ⟨e,Iff.rfl,e.symm⟩

def claim_8 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a : X), inside a →
    ∀ f g, NormOn (above a) ⊤ f → NormOn (below a) a g → NormOn univP ⊤ (sum32 a f g)

theorem prove_claim_8 : claim_8 := by
  intro X _ _ a ha f g hf hg
  have sf := tnorm_sub hf le_top (fun _ _ => le_top)
  have sg := tnorm_sub hg le_rfl (fun _ h => h)
  apply (prove_claim_7 X a ha f g sf sg).2.2.mp
  right
  intro x _
  have hx : below a (x ⊓ a) := inf_le_right
  rw [hg.comm hx (show below a a from le_rfl),hg.unit hx]

noncomputable def sum51 (a : L) (f : L → L → L) (x y : L) : L :=
  if x = ⊤ ∨ y = ⊤ then x ⊓ y else
  if highPart a x ∧ highPart a y then f x y else x ⊓ y ⊓ a

noncomputable def sum52 (a : L) (f : L → L → L) (x y : L) : L :=
  if x = ⊤ ∨ y = ⊤ then x ⊓ y else
  if (x < a ∧ y < a) ∨ (x < a ∧ offAxis a y) ∨ (offAxis a x ∧ y < a) ∨
      (offAxis a x ∧ offAxis a y) then ⊥ else
  if highPart a x ∧ highPart a y then f x y else x ⊓ y ⊓ a

omit [BoundedOrder L] in
theorem cap_other {t : L} (ht : a ≤ t) :
    x ⊓ t ⊓ a = x ⊓ a := by rw [inf_assoc,inf_eq_right.mpr ht]

theorem reduce51 (a : L) (f : L → L → L) :
    sum32 a f (fun u v => u ⊓ v) = sum51 a f := by
  have fix : gapFixed a (fun u v => u ⊓ v) := fun _ _ => inf_eq_left.mpr inf_le_right
  funext x y
  rcases split32 a x with rfl|hx|hx <;> rcases split32 a y with rfl|hy|hy <;>
    simp only [sum51,left_top32,right_top32,or_true,true_or,ite_true,inf_top_eq,top_inf_eq]
  · rw [upper_pair32 hx hy,ite_eq_right (not_or.mpr ⟨hx.2.ne,hy.2.ne⟩),ite_eq_left ⟨hx,hy⟩]
  · have nt : y ≠ ⊤ := fun e => hy (e.symm ▸ le_top)
    rw [high_low32 fix (lower_meet a).comm hx hy,ite_eq_right (not_or.mpr ⟨hx.2.ne,nt⟩),
      ite_eq_right (fun h => hy h.2.1),inf_comm x y,cap_other hx.1]
  · have nt : x ≠ ⊤ := fun e => hx (e.symm ▸ le_top)
    rw [low_high32 fix hx hy,ite_eq_right (not_or.mpr ⟨nt,hy.2.ne⟩),
      ite_eq_right (fun h => hx h.1.1),cap_other hy.1]
  · have nt : x ≠ ⊤ := fun e => hx (e.symm ▸ le_top)
    have mt : y ≠ ⊤ := fun e => hy (e.symm ▸ le_top)
    rw [lower_low32 hx hy,ite_eq_right (not_or.mpr ⟨nt,mt⟩),
      ite_eq_right (fun h => hx h.1.1)]
    rw [show x ⊓ a ⊓ (y ⊓ a) = x ⊓ y ⊓ (a ⊓ a) by ac_rfl,inf_idem]

theorem lower_drastic (a : L) : NormOn (below a) a (drastic ⊥ a) := by
  have e : below a = opInterval ⊥ a := by ext; simp [below,opInterval]
  rw [e]
  exact drastic_norm bot_le

omit [BoundedOrder L] in
theorem box52 (a x y : L) :
    ((x < a ∧ y < a) ∨ (x < a ∧ offAxis a y) ∨ (offAxis a x ∧ y < a) ∨
      (offAxis a x ∧ offAxis a y)) ↔ (¬ a ≤ x ∧ ¬ a ≤ y) := by
  have h (z : L) : z < a ∨ offAxis a z ↔ ¬ a ≤ z := by
    rw [lt_iff_le_not_ge,offAxis]
    tauto
  rw [← h x,← h y]
  tauto

theorem reduce52 (a : L) (f : L → L → L) :
    sum32 a f (drastic ⊥ a) = sum52 a f := by
  have fix : gapFixed a (drastic ⊥ a) := by
    intro z _
    simp [drastic]
  funext x y
  simp only [sum52,box52]
  rcases split32 a x with rfl|hx|hx <;> rcases split32 a y with rfl|hy|hy <;>
    try simp only [left_top32,right_top32,or_true,true_or,ite_true,inf_top_eq,top_inf_eq]
  · rw [upper_pair32 hx hy,ite_eq_right (not_or.mpr ⟨hx.2.ne,hy.2.ne⟩),
      ite_eq_right (fun h => h.1 hx.1),ite_eq_left ⟨hx,hy⟩]
  · have nt : y ≠ ⊤ := fun e => hy (e.symm ▸ le_top)
    rw [high_low32 fix (lower_drastic a).comm hx hy,ite_eq_right (not_or.mpr ⟨hx.2.ne,nt⟩),
      ite_eq_right (fun h => h.1 hx.1),ite_eq_right (fun h => hy h.2.1),
      inf_comm x y,cap_other hx.1]
  · have nt : x ≠ ⊤ := fun e => hx (e.symm ▸ le_top)
    rw [low_high32 fix hx hy,ite_eq_right (not_or.mpr ⟨nt,hy.2.ne⟩),
      ite_eq_right (fun h => h.2 hy.1),ite_eq_right (fun h => hx h.1.1),cap_other hy.1]
  · have nt : x ≠ ⊤ := fun e => hx (e.symm ▸ le_top)
    have mt : y ≠ ⊤ := fun e => hy (e.symm ▸ le_top)
    rw [lower_low32 hx hy,ite_eq_right (not_or.mpr ⟨nt,mt⟩),ite_eq_left ⟨hx,hy⟩,
      drastic,ite_eq_right (not_or.mpr ⟨(cap_strict hx).ne,(cap_strict hy).ne⟩)]

def claim_9 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a : X), inside a →
    ∀ f, NormOn (above a) ⊤ f → NormOn univP ⊤ (sum51 a f)

theorem prove_claim_9 : claim_9 := by
  intro X _ _ a ha f hf
  rw [← reduce51]
  exact prove_claim_8 _ _ ha _ _ hf (lower_meet a)

def claim_10 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a : X), inside a →
    ∀ f, NormOn (above a) ⊤ f → NormOn univP ⊤ (sum52 a f)

theorem prove_claim_10 : claim_10 := by
  intro X _ _ a ha f hf
  rw [← reduce52]
  exact prove_claim_8 _ _ ha _ _ hf (lower_drastic a)

omit [BoundedOrder L] in
theorem constant_laws (v : L) (hv : S v) :
    OpLaws S (fun _ _ => v) :=
  ⟨fun _ _ _ _ => hv,fun _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ => ⟨le_rfl,le_rfl⟩⟩

omit [BoundedOrder L] in
theorem trivial_high (a : L) : SubOn (above a) (fun _ _ => a) :=
  ⟨constant_laws a le_rfl,fun _ _ hx hy => le_inf hx hy⟩

theorem trivial_low (a : L) : SubOn (below a) (fun _ _ => ⊥) :=
  ⟨constant_laws ⊥ bot_le,fun _ _ _ _ => bot_le⟩

def claim_11 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a : X), inside a →
    ∀ f g, OpLaws (above a) f → OpLaws (below a) g → NormOn univP ⊤ (sum32 a f g)

abbrev UnitL := ↥(Set.Icc (0:ℝ) 1)
noncomputable def halfL : UnitL := ⟨1/2,by norm_num⟩
noncomputable def smallL : UnitL := ⟨1/4,by norm_num⟩
noncomputable def bigL : UnitL := ⟨2/3,by norm_num⟩

noncomputable def exampleII := sum32 halfL (fun x y => x ⊓ y) (fun _ _ => halfL)

theorem real_chain : ⊥ < smallL ∧ smallL < halfL ∧ halfL < bigL ∧ bigL < ⊤ := by
  change (0:ℝ) < 1/4 ∧ (1:ℝ)/4 < 1/2 ∧ (1:ℝ)/2 < 2/3 ∧ (2:ℝ)/3 < 1
  norm_num

def claim_12 : Prop :=
  inside halfL ∧ NormOn (above halfL) ⊤ (fun x y => x ⊓ y) ∧
  OpLaws (below halfL) (fun _ _ => halfL) ∧
  smallL ≤ bigL ∧ exampleII smallL smallL = halfL ∧ exampleII bigL smallL = smallL ∧
  exampleII bigL smallL < exampleII smallL smallL ∧
  ¬ incrOn univP exampleII ∧ ¬ NormOn univP ⊤ exampleII

theorem prove_claim_12 : claim_12 := by
  obtain ⟨ho,hs,hb,ht⟩ := real_chain
  have he : exampleII smallL smallL = halfL := lower_pair32 hs hs
  have hi : exampleII bigL smallL = smallL := by
    have hp : highPart halfL bigL := ⟨hb.le,ht⟩
    have ha : ¬highPart halfL smallL := fun h => hs.not_ge h.1
    simp [exampleII,sum32,hp,ha,hs,hb.not_gt,inf_eq_right.mpr (hs.trans hb).le]
  have ht' : exampleII bigL smallL < exampleII smallL smallL := by rw [he,hi]; exact hs
  have hm : ¬ incrOn univP exampleII :=
    fun h => ht'.not_ge (h (z:=smallL) trivial trivial trivial (hs.trans hb).le).1
  exact ⟨⟨(ho.trans hs).ne',(hb.trans ht).ne⟩,upper_meet _,constant_laws _ le_rfl,
    (hs.trans hb).le,he,hi,ht',hm,fun h => hm h.mono⟩

theorem refute_claim_11 : ¬ claim_11 := by
  intro h
  obtain ⟨ha,hf,hg,_,_,_,_,_,hn⟩ := prove_claim_12
  exact hn (h _ _ ha _ _ hf.toOpLaws hg)

def claim_13 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (u v : X), u ≤ v →
    (∀ f, NormOn (opInterval u v) v f → SubOn (opInterval u v) f) ∧
    (∀ f, SubOn (opInterval u v) f → ∀ x, opInterval u v x → f u x = u) ∧
    (u ≠ v → SubOn (opInterval u v) (fun _ _ => u) ∧
      ¬ ∃ e, opInterval u v e ∧ ∀ x, opInterval u v x → (fun _ _ : X => u) e x = x)

theorem prove_claim_13 : claim_13 := by
  intro X _ _ u v huv
  refine ⟨fun _ h => tnorm_sub h ⟨huv,le_rfl⟩ (fun _ hx => hx.2),
    fun _ h _ hx => sub_lower h ⟨le_rfl,huv⟩ (fun _ hx => hx.1) hx,?_⟩
  intro hne
  refine ⟨⟨constant_laws _ ⟨le_rfl,huv⟩,fun _ _ hx hy => le_inf hx.1 hy.1⟩,?_⟩
  rintro ⟨e,_,he⟩
  exact hne (he v ⟨huv,le_rfl⟩)

omit [BoundedOrder L] in
theorem sum31_off (hx : offAxis a x) : sum31 a f g x y = x ⊓ y := by
  simp [sum31,hx.1,hx.2]

theorem sum31_bound (hf : NormOn (above a) ⊤ f) (hg : NormOn (below a) a g) :
    sum31 a f g x y ≤ x ⊓ y := by
  unfold sum31
  split
  · rename_i h
    exact (tnorm_sub hf le_top (fun _ _ => le_top)).bound h.1 h.2
  split
  · rename_i h
    exact (tnorm_sub hg le_rfl (fun _ h => h)).bound h.1 h.2
  · exact le_rfl

theorem sum31_sym (hf : NormOn (above a) ⊤ f) (hg : NormOn (below a) a g) :
    symOn univP (sum31 a f g) := by
  intro x y _ _
  unfold sum31
  by_cases h : a ≤ x ∧ a ≤ y
  · rw [ite_eq_left h,ite_eq_left (And.symm h)]
    exact hf.comm h.1 h.2
  rw [ite_eq_right h,ite_eq_right (mt And.symm h)]
  by_cases u : x ≤ a ∧ y ≤ a
  · rw [ite_eq_left u,ite_eq_left (And.symm u)]
    exact hg.comm u.1 u.2
  rw [ite_eq_right u,ite_eq_right (mt And.symm u),inf_comm]

theorem sum31_bot (hf : NormOn (above a) ⊤ f) (hg : NormOn (below a) a g) :
    sum31 a f g ⊥ y = ⊥ :=
  le_bot_iff.mp ((sum31_bound hf hg).trans inf_le_left)

theorem sum31_top (ha : inside a) (hf : NormOn (above a) ⊤ f) :
    sum31 a f g ⊤ y = y := by
  by_cases h : a ≤ y
  · rw [sum31,ite_eq_left ⟨le_top,h⟩,hf.unit h]
  · have nt : ¬(⊤ : L) ≤ a := fun e => ha.2 (top_le_iff.mp e)
    simp [sum31,h,nt]

theorem below_off (hs : separated31 a) (hx : offAxis a x) (hy : y ≤ x) :
    y = ⊥ ∨ offAxis a y := by
  by_cases e : y = ⊥
  · exact Or.inl e
  exact Or.inr ⟨fun h => ((hs x hx).2 y (bot_lt_iff_ne_bot.mpr e) h).2 hy,
    fun h => hx.2 (h.trans hy)⟩

theorem off_meet_zero (hs : separated31 a) (hx : offAxis a x)
    (hy : ¬offAxis a y) (ht : y ≠ ⊤) : x ⊓ y = ⊥ := by
  rcases below_off hs hx (show x ⊓ y ≤ x from inf_le_left) with h|h
  · exact h
  by_cases e : a ≤ y
  · exact (((hs _ h).1 y ⟨e,lt_top_iff_ne_top.mpr ht⟩).1 inf_le_right).elim
  · have hy' : y ≤ a := Classical.byContradiction (fun hh => hy ⟨hh,e⟩)
    exact (h.1 (inf_le_right.trans hy')).elim

theorem off_product (hs : separated31 a) (hx : offAxis a x)
    (hf : NormOn (above a) ⊤ f) (hg : NormOn (below a) a g) :
    sum31 a f g (sum31 a f g x y) z = x ⊓ y ⊓ z := by
  rw [sum31_off hx]
  rcases below_off hs hx (show x ⊓ y ≤ x from inf_le_left) with h|h
  · rw [h,sum31_bot hf hg,bot_inf_eq]
  · exact sum31_off h

theorem product_off (ha : inside a) (hs : separated31 a) (hx : offAxis a x)
    (hf : NormOn (above a) ⊤ f) (hg : NormOn (below a) a g) :
    sum31 a f g x (sum31 a f g y z) = x ⊓ (y ⊓ z) := by
  rw [sum31_off hx]
  by_cases hy : offAxis a y
  · rw [sum31_off hy]
  by_cases h : y = ⊤
  · rw [h,sum31_top ha hf,top_inf_eq]
  apply le_antisymm (inf_le_inf le_rfl (sum31_bound hf hg))
  rw [← inf_assoc,off_meet_zero hs hx hy h,bot_inf_eq]
  exact bot_le

theorem clean_product (hf : NormOn (above a) ⊤ f) (hg : NormOn (below a) a g)
    (hx : ¬offAxis a x) (hy : ¬offAxis a y) : ¬offAxis a (sum31 a f g x y) := by
  intro h
  by_cases e : x ≤ a
  · exact h.1 (((sum31_bound hf hg).trans inf_le_left).trans e)
  have ax : a ≤ x := Classical.byContradiction (fun u => hx ⟨e,u⟩)
  by_cases ay : a ≤ y
  · apply h.2
    rw [sum31,ite_eq_left ⟨ax,ay⟩]
    exact hf.closed ax ay
  · exact h.1 (((sum31_bound hf hg).trans inf_le_right).trans
      (Classical.byContradiction (fun u => hy ⟨u,ay⟩)))

theorem clean_same (ha : inside a) (hf : NormOn (above a) ⊤ f) (hg : NormOn (below a) a g)
    (hx : ¬offAxis a x) (hy : ¬offAxis a y) :
    sum31 a f g x y = sum32 a f g x y := by
  have eq := prove_claim_2 _ _ ha f g hf hg x y
  have fix : gapFixed a g := by
    intro z _
    have t : below a (z ⊓ a) := inf_le_right
    rw [hg.comm t (show below a a from le_rfl),hg.unit t]
  rcases split32 a x with rfl|ux|lx
  · rw [sum31_top ha hf,left_top32]
  · rcases split32 a y with rfl|uy|ly
    · rw [sum31_sym hf hg (x:=x) (y:=⊤) trivial trivial,sum31_top ha hf,right_top32]
    · rw [eq.1 ⟨ux.1,uy.1⟩,upper_pair32 ux uy]
    · have hya : y ≤ a := Classical.byContradiction (fun d => hy ⟨d,ly⟩)
      rw [high_low32 fix hg.comm ux ly,inf_eq_left.mpr hya]
      by_cases e : x ≤ a
      · rw [eq.2.1 ⟨e,hya⟩,le_antisymm e ux.1,hg.unit hya]
      rw [eq.2.2 (fun t => ly t.2) (fun t => e t.1),inf_eq_right.mpr (hya.trans ux.1)]
  · have hxa : x ≤ a := Classical.byContradiction (fun d => hx ⟨d,lx⟩)
    rcases split32 a y with rfl|uy|ly
    · rw [sum31_sym hf hg (x:=x) (y:=⊤) trivial trivial,sum31_top ha hf,right_top32]
    · rw [low_high32 fix lx uy,inf_eq_left.mpr hxa]
      by_cases e : y ≤ a
      · rw [eq.2.1 ⟨hxa,e⟩,le_antisymm e uy.1,hg.comm hxa (show below a a from le_rfl),
            hg.unit hxa]
      rw [eq.2.2 (fun t => lx t.1) (fun t => e t.2),inf_eq_left.mpr (hxa.trans uy.1)]
    · have hya : y ≤ a := Classical.byContradiction (fun d => hy ⟨d,ly⟩)
      rw [eq.2.1 ⟨hxa,hya⟩,lower_low32 lx ly,inf_eq_left.mpr hxa,inf_eq_left.mpr hya]

theorem universal_forward31 (ha : inside a) (hs : separated31 a)
    (hf : NormOn (above a) ⊤ f) (hg : NormOn (below a) a g) :
    NormOn univP ⊤ (sum31 a f g) := by
  have ht := prove_claim_8 _ _ ha f g hf hg
  have cm := sum31_sym hf hg
  have flip (x y : L) : sum31 a f g x y = sum31 a f g y x := cm trivial trivial
  refine ⟨⟨fun _ _ _ _ => trivial,cm,?_,symmetric_mono cm ?_⟩,
    fun _ _ => sum31_top ha hf⟩
  · intro x y z _ _ _
    by_cases hx : offAxis a x
    · rw [off_product hs hx hf hg,product_off ha hs hx hf hg,inf_assoc]
    by_cases hz : offAxis a z
    · rw [flip _ z,product_off ha hs hz hf hg,flip y z,flip x,off_product hs hz hf hg,
          inf_assoc,inf_comm y x]
    by_cases hy : offAxis a y
    · rw [flip x y,off_product hs hy hf hg,flip x,off_product hs hy hf hg]
      rw [inf_assoc,inf_assoc,inf_comm x z]
    rw [clean_same ha hf hg (clean_product hf hg hx hy) hz,
        clean_same ha hf hg hx (clean_product hf hg hy hz),
        clean_same ha hf hg hx hy,clean_same ha hf hg hy hz]
    exact ht.assoc trivial trivial trivial
  · intro x y z _ _ _ hxy
    by_cases hz : offAxis a z
    · rw [flip x z,flip y z,sum31_off hz,sum31_off hz]
      exact inf_le_inf le_rfl hxy
    by_cases hy : offAxis a y
    · rcases below_off hs hy hxy with he|ho
      · rw [he,sum31_bot hf hg]
        exact bot_le
      · rw [sum31_off ho,sum31_off hy]
        exact inf_le_inf hxy le_rfl
    by_cases hx : offAxis a x
    · have huy : a ≤ y := Classical.byContradiction fun u =>
        hy ⟨fun l => hx.1 (hxy.trans l),u⟩
      have ht' : y = ⊤ := Classical.byContradiction fun e =>
        ((hs x hx).1 y ⟨huy,lt_top_iff_ne_top.mpr e⟩).1 hxy
      rw [ht',sum31_top ha hf]
      exact (sum31_bound hf hg).trans inf_le_right
    rw [clean_same ha hf hg hx hz,clean_same ha hf hg hy hz]
    exact (ht.mono trivial trivial trivial hxy).1

theorem universal_31 (ha : inside a) :
    (∀ f g, NormOn (above a) ⊤ f → NormOn (below a) a g →
      NormOn univP ⊤ (sum31 a f g)) ↔ separated31 a := by
  refine ⟨?_,fun h _ _ hf hg => universal_forward31 ha h hf hg⟩
  intro h x hx
  constructor
  · intro y hy
    refine ⟨?_,fun hyx => hx.2 (hy.1.trans hyx)⟩
    intro hxy
    have tf : NormOn (above a) ⊤ (drastic a ⊤) := by
      have e : above a = opInterval a ⊤ := by ext; simp [above,opInterval]
      rw [e]
      exact drastic_norm le_top
    have hm := ((h _ _ tf (lower_meet a)).mono (z:=y) trivial trivial trivial hxy).1
    rw [sum31_off hx,inf_eq_left.mpr hxy,sum31,ite_eq_left ⟨hy.1,hy.1⟩,
        drastic,ite_eq_right (not_or.mpr ⟨hy.2.ne,hy.2.ne⟩)] at hm
    exact hx.1 hm
  · intro y hy hya
    refine ⟨fun e => hx.1 (e.trans hya),?_⟩
    intro hyx
    let G := drastic ⊥ a
    let F := fun x y : L => x ⊓ y
    have tg : NormOn (below a) a G := lower_drastic a
    have tf : NormOn (above a) ⊤ F := upper_meet a
    have hc : x ⊓ a < a := cap_strict hx.2
    have yn : y ≠ a := fun he => hx.2 (he ▸ hyx)
    have heq := (h F G tf tg).assoc (x:=x) (y:=a) (z:=y) trivial trivial trivial
    have sq := prove_claim_2 _ _ ha F G tf tg
    rw [sum31_off hx,(sq (x ⊓ a) y).2.1 ⟨hc.le,hya⟩,(sq a y).2.1 ⟨le_rfl,hya⟩,
        tg.unit hya,sum31_off hx,inf_eq_right.mpr hyx] at heq
    change drastic ⊥ a (x ⊓ a) y = y at heq
    rw [drastic,ite_eq_right (not_or.mpr ⟨hc.ne,yn⟩)] at heq
    exact hy.ne heq

abbrev Five := WithBot (Bool × Bool)
abbrev Four := Bool × Bool

def bFive : Five := ↑((false,false) : Bool × Bool)
def aFive : Five := ↑((true,false) : Bool × Bool)
def cFive : Five := ↑((false,true) : Bool × Bool)
def aFour : Four := (true,false)
def bFour : Four := (false,true)

def namesFive : Fin 5 → Five := ![⊥,bFive,aFive,cFive,⊤]
def tableFive : Fin 5 → Fin 5 → Five :=
  ![![⊥,⊥,⊥,⊥,⊥], ![⊥,⊥,bFive,⊥,bFive], ![⊥,bFive,aFive,⊥,aFive],
    ![⊥,⊥,⊥,⊥,cFive], ![⊥,bFive,aFive,cFive,⊤]]

def namesFour : Fin 4 → Four := ![⊥,aFour,bFour,⊤]
def tableFour : Fin 4 → Fin 4 → Four :=
  ![![⊥,⊥,⊥,⊥], ![⊥,aFour,⊥,aFour], ![⊥,⊥,⊥,bFour], ![⊥,aFour,bFour,⊤]]

noncomputable def exThree := sum32 aFive (fun _ _ => aFive) (fun _ _ => ⊥)
noncomputable def exFour := sum32 aFour (fun _ _ => aFour) (fun _ _ => ⊥)

def finiteSum32 [DecidableLE L] [DecidableEq L] (a : L) (f g : L → L → L) (x y : L) : L :=
  let H := fun z => a ≤ z ∧ ¬ ⊤ ≤ z
  let J := fun z => z ≤ a ∧ ¬ a ≤ z
  if H x ∧ H y then f x y else
  if J x ∧ J y then g x y else
  if (J x ∧ H y) ∨ (H x ∧ J y) ∨ x = ⊤ ∨ y = ⊤ then x ⊓ y else g (x ⊓ a) (y ⊓ a)

theorem compute32 [DecidableLE L] [DecidableEq L] :
    sum32 a f g x y = finiteSum32 a f g x y := by
  simp only [sum32,finiteSum32,highPart,lt_iff_le_not_ge,le_top,true_and]

theorem checkTableOne : ∀ i j : Fin 5, exThree (namesFive i) (namesFive j) = tableFive i j := by
  unfold exThree
  simp_rw [compute32]
  decide

theorem checkTableTwo : ∀ i j : Fin 4, exFour (namesFour i) (namesFour j) = tableFour i j := by
  unfold exFour
  simp_rw [compute32]
  decide

theorem five_names (x : Five) :
    x = ⊥ ∨ x = bFive ∨ x = aFive ∨ x = cFive ∨ x = ⊤ := by
  induction x using WithBot.recBotCoe with
  | bot => exact Or.inl rfl
  | coe t =>
    rcases t with ⟨u,v⟩
    cases u <;> cases v <;> unfold bFive aFive cFive <;> decide

theorem only_c : {x | offAxis aFive x} = {cFive} := by
  ext x
  simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff,offAxis]
  rcases five_names x with rfl|rfl|rfl|rfl|rfl <;> unfold aFive cFive <;> decide

theorem only_b : {x | offAxis aFour x} = {bFour} := by
  ext x
  simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff,offAxis]
  rcases x with ⟨u,v⟩
  cases u <;> cases v <;> unfold aFour bFour <;> decide

def claim_14 : Prop :=
  inside aFive ∧ {x | offAxis aFive x} = {cFive} ∧
  cFive ⊓ aFive = bFive ∧ bFive ≤ cFive ∧
  SubOn (above aFive) (fun _ _ => aFive) ∧ SubOn (below aFive) (fun _ _ => ⊥) ∧
  ¬ gapOptions aFive (fun _ _ => ⊥) ∧
  (∀ i j : Fin 5, exThree (namesFive i) (namesFive j) = tableFive i j) ∧
  exThree bFive aFive = bFive ∧ exThree cFive aFive = ⊥ ∧ ⊥ < bFive ∧
  ¬incrOn univP exThree ∧ ¬NormOn univP ⊤ exThree

theorem prove_claim_14 : claim_14 := by
  have h : cFive ⊓ aFive = bFive := by unfold cFive aFive bFive; decide
  have ix : offAxis aFive cFive := by unfold offAxis aFive cFive; decide
  have bh : bFive ≤ cFive := by unfold bFive cFive; decide
  have he : exThree bFive aFive = bFive := checkTableOne 1 2
  have hc : exThree cFive aFive = ⊥ := checkTableOne 3 2
  have bp : ⊥ < bFive := bot_lt_iff_ne_bot.mpr (by unfold bFive; decide)
  have bad : ¬incrOn univP exThree := by
    intro hm
    have e := (hm (z:=aFive) trivial trivial trivial bh).1
    rw [he,hc] at e
    exact bp.not_ge e
  refine ⟨by unfold inside aFive; decide,only_c,h,bh,trivial_high _,trivial_low _,
    ?_,checkTableOne,he,hc,bp,bad,fun h => bad h.mono⟩
  intro hx
  exact bp.ne (((options_iff_fixed.mp hx) _ ix).trans h)

def claim_15 : Prop :=
  inside aFour ∧ {x | offAxis aFour x} = {bFour} ∧ bFour ⊓ aFour = ⊥ ∧
  SubOn (above aFour) (fun _ _ => aFour) ∧ SubOn (below aFour) (fun _ _ => ⊥) ∧
  ¬NormOn (above aFour) ⊤ (fun _ _ => aFour) ∧ ¬NormOn (below aFour) aFour (fun _ _ => ⊥) ∧
  gapOptions aFour (fun _ _ => ⊥) ∧
  (∀ i j : Fin 4, exFour (namesFour i) (namesFour j) = tableFour i j) ∧
  NormOn univP ⊤ exFour

theorem prove_claim_15 : claim_15 := by
  have hi : inside aFour := by unfold inside aFour; decide
  have hb : bFour ⊓ aFour = ⊥ := by unfold bFour aFour; decide
  have ok : gapOptions aFour (fun _ _ => ⊥) := by
    right
    intro x hx
    have ex : x ∈ {x | offAxis aFour x} := hx
    rw [only_b,Set.mem_singleton_iff] at ex
    exact ex.symm ▸ hb.symm
  refine ⟨hi,only_b,hb,trivial_high _,trivial_low _,?_,?_,ok,checkTableTwo,?_⟩
  · exact fun h => hi.2 (h.unit (x:=⊤) le_top)
  · exact fun h => hi.1 (h.unit (x:=aFour) le_rfl).symm
  · exact (prove_claim_7 _ _ hi _ _ (trivial_high _) (trivial_low _)).2.2.mp ok

def claim_16 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a : X), inside a →
    ∀ f g, internalOn (above a) f → internalOn (below a) g →
      symOn (above a) f → symOn (below a) g →
      boundedOn (above a) f → boundedOn (below a) g →
      (incrOn univP (sum32 a f g) ↔ incrOn (highPart a) f ∧ incrOn (· < a) g)

theorem refute_claim_16 : ¬claim_16 := by
  intro h
  obtain ⟨hi,_,_,_,hf,hg,_,_,_,_,_,bad,_⟩ := prove_claim_14
  apply bad
  apply (h Five aFive hi _ _ hf.closed hg.closed hf.comm hg.comm hf.bound hg.bound).mpr
  exact ⟨fun _ _ _ hx hy hz => hf.mono hx.1 hy.1 hz.1,
    fun _ _ _ hx hy hz => hg.mono hx.le hy.le hz.le⟩

def claim_17 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a : X), inside a →
    ∀ f g, internalOn (above a) f → internalOn (below a) g →
      symOn (above a) f → symOn (below a) g →
      boundedOn (above a) f → boundedOn (below a) g →
      incrOn (highPart a) f → incrOn (· < a) g → gapOptions a g →
      incrOn univP (sum32 a f g) ∧ symOn univP (sum32 a f g) ∧
        ∀ x, sum32 a f g ⊤ x = x ∧ sum32 a f g x ⊤ = x

theorem prove_claim_17 : claim_17 := by
  intro X _ _ a ha f g cf cg sf sg bf bg mf mg h
  exact ⟨(prove_claim_6 X a ha f g cf cg sf sg bf bg).2.2.mp ⟨⟨mf,mg⟩,h⟩,
    sym32 sf sg (options_iff_fixed.mp h),fun _ => ⟨left_top32,right_top32⟩⟩

def gapRange (a x : L) : Prop := ∃ z, offAxis a z ∧ z ⊓ a = x

def claim_18 : Prop :=
  ∀ (X : Type) [Lattice X] [BoundedOrder X] (a : X), inside a →
    ∀ f g f' g', internalOn (above a) f → internalOn (below a) g →
      internalOn (above a) f' → internalOn (below a) g' →
      (∀ x y, highPart a x → highPart a y → f x y = f' x y) →
      (∀ x y, x < a → y < a → g x y = g' x y) →
      (∀ t, gapRange a t → g a t = g' a t ∧ g t a = g' t a) →
      sum32 a f g = sum32 a f' g'

theorem prove_claim_18 : claim_18 := by
  intro X _ _ a _ f g f' g' _ _ _ _ ef eg eq
  funext x y
  rcases split32 a x with rfl|hx|hx <;> rcases split32 a y with rfl|hy|hy <;>
    try simp only [left_top32,right_top32]
  · rw [upper_pair32 hx hy,upper_pair32 hx hy,ef _ _ hx hy]
  · by_cases hb : y ≤ a
    · have hl := lt_of_le_not_ge hb hy
      simp [sum32,hx,hl,hx.1.not_gt,show ¬ highPart a y from fun h => hy h.1]
    · have he := (eq _ ⟨y,⟨hb,hy⟩,rfl⟩).1
      have hn : y ≠ ⊤ := fun e => hy (e.symm ▸ le_top)
      simp [sum32,hx.1.not_gt,show ¬y<a from fun h => hb h.le,hx.2.ne,hn,
        show ¬ highPart a y from fun h => hy h.1,inf_eq_right.mpr hx.1,he]
  · by_cases hb : x ≤ a
    · have hl := lt_of_le_not_ge hb hx
      simp [sum32,hy,hl,hy.1.not_gt,show ¬ highPart a x from fun h => hx h.1]
    · have he := (eq _ ⟨x,⟨hb,hx⟩,rfl⟩).2
      have hn : x ≠ ⊤ := fun e => hx (e.symm ▸ le_top)
      simp [sum32,hy.1.not_gt,show ¬x<a from fun h => hb h.le,hy.2.ne,hn,
        show ¬ highPart a x from fun h => hx h.1,inf_eq_right.mpr hy.1,he]
  · rw [lower_low32 hx hy,lower_low32 hx hy,eg _ _ (cap_strict hx) (cap_strict hy)]

def claim_19 : Prop :=
  ∃ (X : Type) (_ : Lattice X) (_ : BoundedOrder X) (a : X) (f g : X → X → X),
    inside a ∧ NormOn (above a) ⊤ f ∧ NormOn (below a) a g ∧ ¬NormOn univP ⊤ (sum31 a f g)

theorem prove_claim_19 : claim_19 := by
  obtain ⟨hi,_,hb,hl,_,_,_,_,_,_,hp,_⟩ := prove_claim_14
  have hx : offAxis aFive cFive := by unfold offAxis aFive cFive; decide
  have ne : ¬separated31 aFive := by
    intro h
    exact ((h _ hx).2 _ hp (by rw [← hb]; exact inf_le_right)).2 hl
  have ht := mt (universal_31 hi).mp ne
  push Not at ht
  obtain ⟨f,g,hf,hg,bad⟩ := ht
  exact ⟨Five,_,_,aFive,f,g,hi,hf,hg,bad⟩

theorem endpoint_example : ∃ (X : Type) (_ : Lattice X) (_ : BoundedOrder X)
    (e : X), (∀ y : X, (fun _ _ : X => ⊥) e y = y) := by
  exact ⟨Fin 1,inferInstance,inferInstance,0,fun _ => Subsingleton.elim _ _⟩

end Audit.A4150
