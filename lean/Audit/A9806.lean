import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9806

open Set
open scoped Classical

abbrev Op (L : Type) := L → L → L

def TriNorm {P : Type} [PartialOrder P] [OrderTop P] (T : Op P) :=
  (∀ x, T x ⊤ = x) ∧ (∀ x y, T x y = T y x) ∧
  (∀ x y z, y ≤ z → T x y ≤ T x z) ∧ (∀ x y z, T (T x y) z = T x (T y z))

def Size2 (L : Type) [PartialOrder L] [BoundedOrder L] :=
  ∃ x : L, ⊥ < x ∧ x < ⊤

def ClosedOn {P : Type} (K : Set P) (T : Op P) :=
  ∀ x ∈ K, ∀ y ∈ K, T x y ∈ K

def NormOn {P : Type} [PartialOrder P] [OrderTop P] (K : Set P) (T : Op P) :=
  ClosedOn K T ∧ (∀ x ∈ K, T x ⊤ = x) ∧ (∀ x ∈ K, ∀ y ∈ K, T x y = T y x) ∧
  (∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, y ≤ z → T x y ≤ T x z) ∧
  (∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, T (T x y) z = T x (T y z))

theorem norm_restrict {P : Type} [PartialOrder P] [OrderTop P] {T : Op P}
    (t : TriNorm T) (K : Set P) (h : ClosedOn K T) : NormOn K T :=
  ⟨h,fun x _ => t.1 x,fun x _ y _ => t.2.1 x y,
    fun x _ y _ z _ => t.2.2.1 x y z,fun x _ y _ z _ => t.2.2.2 x y z⟩

variable {L : Type} [Lattice L] [BoundedOrder L]
abbrev Atoms (L : Type) [PartialOrder L] [OrderBot L] := {a : L // IsAtom a}

def core (L : Type) [PartialOrder L] [BoundedOrder L] : Set L :=
  {x | x = ⊥ ∨ x = ⊤ ∨ IsAtom x}

def Supports (α : Set (Atoms L)) (x : L) := ∃ h : IsAtom x, (⟨x,h⟩ : Atoms L) ∈ α

noncomputable def basic (α : Set (Atoms L)) (x y : L) : L :=
  if x = ⊤ ∨ y = ⊤ then x ⊓ y else if x = y ∧ Supports α x then x else ⊥

def active (T : Op L) : Set (Atoms L) := {a | T a.val a.val = a.val}

def Same (K : Set L) (T U : Op L) := ∀ x ∈ K, ∀ y ∈ K, T x y = U x y

theorem atom_proper (h : Size2 L) {a : L} (ha : IsAtom a) : a ≠ ⊤ := by
  obtain ⟨x,hx,hx'⟩ := h
  rintro rfl
  exact hx.ne' (ha.2 x hx')

theorem on_le {K : Set L} {T : Op L} (t : NormOn K T) (ht : ⊤ ∈ K)
    {x y : L} (hx : x ∈ K) (hy : y ∈ K) : T x y ≤ x ⊓ y := by
  apply le_inf
  · exact (t.2.2.2.1 x hx y hy _ ht le_top).trans_eq (t.2.1 x hx)
  · rw [t.2.2.1 x hx y hy]
    exact (t.2.2.2.1 y hy x hx _ ht le_top).trans_eq (t.2.1 y hy)

theorem norm_le {T : Op L} (t : TriNorm T) (x y : L) : T x y ≤ x ⊓ y :=
  on_le (norm_restrict t univ (fun _ _ _ _ => trivial)) (mem_univ _) (mem_univ _) (mem_univ _)

theorem basic_top (α : Set (Atoms L)) (x) : basic α x ⊤ = x := by simp [basic]

theorem top_basic (α : Set (Atoms L)) (x) : basic α ⊤ x = x := by simp [basic]

theorem basic_bot (α : Set (Atoms L)) (x) : basic α ⊥ x = ⊥ := by
  by_cases h : (⊥ : L) = ⊤ ∨ x = ⊤ <;> simp [basic,h]

theorem basic_comm (α : Set (Atoms L)) (x y) : basic α x y = basic α y x := by
  by_cases h : x = y
  · rw [h]
  simp [basic,h,Ne.symm h,or_comm,inf_comm]

theorem basic_le (α : Set (Atoms L)) (x y) : basic α x y ≤ x := by
  unfold basic
  split
  · exact inf_le_left
  split <;> simp

theorem basic_mem (α : Set (Atoms L)) : ClosedOn (core L) (basic α) := by
  intro x hx y hy
  by_cases h : x = ⊤
  · simpa [h,top_basic] using hy
  by_cases e : y = ⊤
  · simpa [e,basic_top] using hx
  rw [basic,ite_eq_right (by simp [h,e])]
  split
  · exact hx
  · exact Or.inl rfl

theorem basic_eq {α : Set (Atoms L)} {x y : L} (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    basic α x y = if x = y ∧ Supports α x then x else ⊥ := by simp [basic,hx,hy]

theorem basic_assoc (α : Set (Atoms L)) (x y z) :
    basic α (basic α x y) z = basic α x (basic α y z) := by
  by_cases hx : x = ⊤
  · simp [hx,top_basic]
  by_cases hy : y = ⊤
  · simp [hy,top_basic,basic_top]
  by_cases hz : z = ⊤
  · simp [hz,basic_top]
  by_cases h : x = y ∧ Supports α x
  · obtain ⟨rfl,h⟩ := h
    have e : basic α x x = x := by simp [basic,hx,h]
    rw [e]
    by_cases u : x = z
    · rw [← u,e,e]
    · rw [basic_eq hx hz,ite_eq_right (by simp [u]),basic_comm _ x _,basic_bot]
  · have b : basic α x y = ⊥ := by rw [basic_eq hx hy,ite_eq_right h]
    rw [b,basic_bot,basic_eq hy hz]
    split
    · exact b.symm
    · rw [basic_comm,basic_bot]

theorem core_basic (α : Set (Atoms L)) : NormOn (core L) (basic α) := by
  refine ⟨basic_mem α,fun x _ => basic_top α x,fun x _ y _ => basic_comm α x y,
    ?_,fun x _ y _ z _ => basic_assoc α x y z⟩
  intro x _ y _ z hz e
  by_cases ht : z = ⊤
  · rw [ht,basic_top]
    exact basic_le _ _ _
  rcases hz with rfl|rfl|hz
  · rw [bot_unique e]
  · exact (ht rfl).elim
  rcases hz.le_iff.mp e with rfl|rfl
  · rw [basic_comm _ x ⊥,basic_bot]
    exact bot_le
  · exact le_rfl

theorem core_classify {T : Op L} (h : NormOn (core L) T) :
    Same (core L) T (basic (active T)) := by
  intro x hx y hy
  have topC : (⊤ : L) ∈ core L := Or.inr (Or.inl rfl)
  by_cases ht : x = ⊤
  · subst x
    rw [top_basic,h.2.2.1 _ topC _ hy,h.2.1 y hy]
  by_cases hu : y = ⊤
  · subst y
    rw [basic_top,h.2.1 x hx]
  rw [basic_eq ht hu]
  split
  · rename_i E
    obtain ⟨rfl,_,e⟩ := E
    exact e
  · rename_i ne
    by_contra h0
    have e := (le_inf_iff.mp (on_le h topC hx hy))
    have ax : IsAtom x := (hx.resolve_left (fun b => h0 (bot_unique (e.1.trans_eq b)))).resolve_left ht
    have ay : IsAtom y := (hy.resolve_left (fun b => h0 (bot_unique (e.2.trans_eq b)))).resolve_left hu
    have a := (ax.le_iff_eq h0).mp e.1
    have b := (ay.le_iff_eq h0).mp e.2
    have eq := a.symm.trans b
    subst y
    exact ne ⟨rfl,ax,a⟩

def Kappa (x u : L) := u ∈ core L ∧ u ≠ ⊥ ∧ u ≤ x

def ExtendsBy (T U : Op L) := ∀ x y z, U x y ≤ z ↔
    ∀ u, Kappa x u → ∀ v, Kappa y v → T u v ≤ z

def AtomicRule (α : Set (Atoms L)) (U : Op L) :=
  (∀ x, U x ⊤ = x) ∧ (∀ x, U ⊤ x = x) ∧
  ∀ x y, x ≠ ⊤ → y ≠ ⊤ → ∀ z, U x y ≤ z ↔
    ∀ a ∈ α, a.val ≤ x → a.val ≤ y → a.val ≤ z

def Generated (U : Op L) := ∃ T, NormOn (core L) T ∧ ExtendsBy T U

theorem k_atom {u x : L} (h : Kappa x u) (hx : x ≠ ⊤) : IsAtom u :=
  (h.1.resolve_left h.2.1).resolve_left fun e => hx (top_unique (e ▸ h.2.2))

theorem atom_k {u x : L} (h : IsAtom u) (e : u ≤ x) : Kappa x u :=
  ⟨Or.inr (Or.inr h),h.ne_bot,e⟩

theorem top_k (h : Size2 L) : Kappa (⊤ : L) ⊤ := by
  obtain ⟨x,hx,hx'⟩ := h
  exact ⟨Or.inr (Or.inl rfl),(hx.trans hx').ne',le_rfl⟩

theorem atom_test [IsAtomistic L] {x z : L}
    (h : ∀ a : Atoms L, a.val ≤ x → a.val ≤ z) : x ≤ z :=
  (isLUB_atoms_le x).2 fun u hu => h ⟨u,hu.1⟩ hu.2

theorem support_iff (α : Set (Atoms L)) (a : Atoms L) :
    Supports α a.val ↔ a ∈ α := ⟨fun ⟨_,h⟩ => h,fun h => ⟨a.property,h⟩⟩

theorem rule_diag {α : Set (Atoms L)} {U : Op L} (h : AtomicRule α U) (ht : Size2 L)
    (a : Atoms L) : U a.val a.val = if a ∈ α then a.val else ⊥ := by
  have e := h.2.2 _ _ (atom_proper ht a.property) (atom_proper ht a.property)
  split
  · rename_i ha
    exact le_antisymm ((e _).mpr fun _ _ r _ => r) ((e _).mp le_rfl a ha le_rfl le_rfl)
  · rename_i ha
    apply bot_unique
    apply (e _).mpr
    intro b hb r _
    have eq : b = a := Subtype.ext ((a.property.le_iff_eq b.property.ne_bot).mp r)
    exact (ha (eq ▸ hb)).elim

theorem basic_diag (ht : Size2 L) (α : Set (Atoms L)) (a : Atoms L) :
    basic α a.val a.val = if a ∈ α then a.val else ⊥ := by
  rw [basic_eq (atom_proper ht a.property) (atom_proper ht a.property)]
  simp [support_iff]

theorem generated_iff_rule [IsAtomistic L] (ht : Size2 L)
    {T U : Op L} (t : NormOn (core L) T) :
    ExtendsBy T U ↔ AtomicRule (active T) U := by
  have left (x z) : (∀ u, Kappa x u → ∀ v, Kappa ⊤ v → T u v ≤ z) ↔ x ≤ z := by
    refine ⟨fun h => atom_test fun a ha => ?_,fun h _ hu _ hv =>
      (on_le t (top_k ht).1 hu.1 hv.1).trans (inf_le_left.trans (hu.2.2.trans h))⟩
    have k := atom_k a.property ha
    simpa only [t.2.1 _ k.1] using h _ k _ (top_k ht)
  have right (x z) : (∀ u, Kappa ⊤ u → ∀ v, Kappa x v → T u v ≤ z) ↔ x ≤ z := by
    refine ⟨fun h => atom_test fun a ha => ?_,fun h _ hu _ hv =>
      (on_le t (top_k ht).1 hu.1 hv.1).trans (inf_le_right.trans (hv.2.2.trans h))⟩
    have k := atom_k a.property ha
    simpa only [t.2.2.1 _ (top_k ht).1 _ k.1,t.2.1 _ k.1] using h _ (top_k ht) _ k
  have low (x y z) (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
      (∀ u, Kappa x u → ∀ v, Kappa y v → T u v ≤ z) ↔
      (∀ a ∈ active T, a.val ≤ x → a.val ≤ y → a.val ≤ z) := by
    constructor
    · intro h a ha p q
      exact (show T a.val a.val = a.val from ha).symm.le.trans
        (h _ (atom_k a.property p) _ (atom_k a.property q))
    intro h u hu v hv
    have ha := k_atom hu hx
    have hb := k_atom hv hy
    rw [core_classify t _ hu.1 _ hv.1,basic_eq (atom_proper ht ha) (atom_proper ht hb)]
    split
    · rename_i e
      obtain ⟨rfl,h',s⟩ := e
      exact h ⟨u,h'⟩ s hu.2.2 hv.2.2
    · exact bot_le
  constructor
  · intro h
    refine ⟨fun x => ?_,fun x => ?_,fun x y a b z => (h _ _ _).trans (low x y z a b)⟩
    · exact le_antisymm (((h _ _ _).trans (left x _)).mpr le_rfl)
        (((h _ _ _).trans (left x _)).mp le_rfl)
    · exact le_antisymm (((h _ _ _).trans (right x _)).mpr le_rfl)
        (((h _ _ _).trans (right x _)).mp le_rfl)
  intro h x y z
  by_cases hx : x = ⊤
  · rw [hx,h.2.1,right]
  by_cases hy : y = ⊤
  · rw [hy,h.1,left]
  exact (h.2.2 _ _ hx hy z).trans (low x y z hx hy).symm

theorem active_basic (ht : Size2 L) (α : Set (Atoms L)) :
    active (basic α) = α := by
  ext a
  change basic α a.val a.val = a.val ↔ _
  by_cases ha : a ∈ α <;> simp [basic_diag ht,ha,a.property.ne_bot.symm]

theorem generated_rule [IsAtomistic L] (ht : Size2 L) {U : Op L} :
    Generated U ↔ ∃ α, AtomicRule α U := by
  constructor
  · rintro ⟨T,t,h⟩
    exact ⟨_,(generated_iff_rule ht t).mp h⟩
  rintro ⟨α,h⟩
  refine ⟨_,core_basic α,(generated_iff_rule ht (core_basic α)).mpr ?_⟩
  rwa [active_basic ht]

variable {α β : Set (Atoms L)} {U V : Op L}

theorem AtomicRule.le (h : AtomicRule α U) (x y : L) : U x y ≤ x ⊓ y := by
  by_cases hx : x = ⊤
  · simp [hx,h.2.1]
  by_cases hy : y = ⊤
  · simp [hy,h.1]
  exact (h.2.2 x y hx hy _).mpr (fun _ _ p q => le_inf p q)

theorem AtomicRule.keeps (h : AtomicRule α U) {a : Atoms L} (ha : a ∈ α) (x y) :
    a.val ≤ U x y ↔ a.val ≤ x ∧ a.val ≤ y := by
  refine ⟨fun t => le_inf_iff.mp (t.trans (h.le x y)),?_⟩
  rintro ⟨p,q⟩
  by_cases hx : x = ⊤
  · rwa [hx,h.2.1]
  by_cases hy : y = ⊤
  · rwa [hy,h.1]
  exact (h.2.2 x y hx hy _).mp le_rfl a ha p q

theorem AtomicRule.comm (h : AtomicRule α U) (x y) : U x y = U y x := by
  by_cases hx : x = ⊤
  · rw [hx,h.2.1,h.1]
  by_cases hy : y = ⊤
  · rw [hy,h.2.1,h.1]
  exact le_antisymm ((h.2.2 x y hx hy _).mpr fun a ha p q =>
    (h.keeps ha _ _).mpr ⟨q,p⟩) ((h.2.2 y x hy hx _).mpr fun a ha p q =>
    (h.keeps ha _ _).mpr ⟨q,p⟩)

theorem AtomicRule.norm (h : AtomicRule α U) : TriNorm U := by
  refine ⟨h.1,h.comm,?_,?_⟩
  · intro x y z e
    by_cases hx : x = ⊤
    · rwa [hx,h.2.1,h.2.1]
    by_cases hy : y = ⊤
    · have hz := top_unique (hy ▸ e)
      rw [hy,hz]
    exact (h.2.2 _ _ hx hy _).mpr (fun a ha p q => (h.keeps ha _ _).mpr ⟨p,q.trans e⟩)
  intro x y z
  by_cases hx : x = ⊤
  · rw [hx,h.2.1,h.2.1]
  by_cases hy : y = ⊤
  · rw [hy,h.2.1,h.1]
  by_cases hz : z = ⊤
  · rw [hz,h.1,h.1]
  have hxy : U x y ≠ ⊤ := fun e => hx (top_unique (e ▸ (h.le x y).trans inf_le_left))
  have hyz : U y z ≠ ⊤ := fun e => hy (top_unique (e ▸ (h.le y z).trans inf_le_left))
  apply le_antisymm
  · apply (h.2.2 _ _ hxy hz _).mpr
    intro a ha p q
    obtain ⟨px,py⟩ := (h.keeps ha x y).mp p
    exact (h.keeps ha _ _).mpr ⟨px,(h.keeps ha _ _).mpr ⟨py,q⟩⟩
  · apply (h.2.2 _ _ hx hyz _).mpr
    intro a ha p q
    obtain ⟨py,pz⟩ := (h.keeps ha y z).mp q
    exact (h.keeps ha _ _).mpr ⟨(h.keeps ha _ _).mpr ⟨p,py⟩,pz⟩

theorem rule_order (h : AtomicRule α U) (g : AtomicRule β V) (ht : Size2 L) :
    U ≤ V ↔ α ⊆ β := by
  constructor
  · intro e a ha
    have d := e a.val a.val
    rw [rule_diag h ht,rule_diag g ht,ite_eq_left ha] at d
    by_contra hb
    rw [ite_eq_right hb] at d
    exact a.property.ne_bot (bot_unique d)
  intro e x y
  by_cases hx : x = ⊤
  · rw [hx,h.2.1,g.2.1]
  by_cases hy : y = ⊤
  · rw [hy,h.1,g.1]
  exact (h.2.2 x y hx hy _).mpr (fun a ha p q => (g.keeps (e ha) _ _).mpr ⟨p,q⟩)

theorem AtomicRule.unique (h : AtomicRule α U) (g : AtomicRule α V) (ht : Size2 L) :
    U = V :=
  le_antisymm ((rule_order h g ht).mpr le_rfl) ((rule_order g h ht).mpr le_rfl)

noncomputable def drastic (x y : L) := if x = ⊤ ∨ y = ⊤ then x ⊓ y else ⊥

theorem drastic_rule : AtomicRule (∅ : Set (Atoms L)) drastic := by
  refine ⟨fun x => by simp [drastic],fun x => by simp [drastic],?_⟩
  intro x y hx hy z
  simp [drastic,hx,hy]

variable {B : Type} [BooleanAlgebra B]
variable {X : Type} [CompleteLattice X]
def LeftJoin (T : Op X) := ∀ (a : X) (S : Set X), T a (sSup S) = sSup (T a '' S)

def LeftSemi (T : Op X) := ∀ (a : X) (S : Set X), sSup S ≠ ⊤ →
    T a (sSup S) = sSup (T a '' S)

theorem miss_zero (h : TriNorm U) (a : Atoms L) {x} (e : ¬ a.val ≤ x) :
    U a.val x = ⊥ := by
  have p := norm_le h a.val x
  exact (a.property.le_iff.mp (p.trans inf_le_left)).resolve_right
    (fun eq => e (eq.ge.trans (p.trans inf_le_right)))

variable {F : Op X}

theorem semi_expand [IsAtomistic X] (c : LeftSemi F) (a x : X) (hx : x ≠ ⊤) (z) :
    F a x ≤ z ↔ ∀ b : Atoms X, b.val ≤ x → F a b.val ≤ z := by
  have e := c a _ (show sSup {u : X | IsAtom u ∧ u ≤ x} ≠ ⊤ by
    rw [sSup_atoms_le_eq]; exact hx)
  rw [sSup_atoms_le_eq] at e
  rw [e,sSup_le_iff]
  constructor
  · intro h b hb
    exact h _ (mem_image_of_mem _ ⟨b.property,hb⟩)
  · rintro h _ ⟨u,⟨p,q⟩,rfl⟩
    exact h ⟨u,p⟩ q

theorem semi_rule [IsAtomistic X] (h : TriNorm F) (c : LeftSemi F) :
    AtomicRule (active F) F := by
  refine ⟨h.1,fun x => (h.2.1 _ _).trans (h.1 x),?_⟩
  intro x y hx hy z
  rw [semi_expand c x y hy]
  constructor
  · intro e a ha p q
    have l := e a q
    rw [h.2.1] at l
    have r := (semi_expand c _ _ hx _).mp l a p
    rwa [show F a.val a.val = a.val from ha] at r
  intro e a ha
  rw [h.2.1,semi_expand c _ _ hx]
  intro b hb
  by_cases p : a.val ≤ b.val
  · have eq : a = b := Subtype.ext ((b.property.le_iff_eq a.property.ne_bot).mp p)
    subst b
    rcases a.property.le_iff.mp ((norm_le h a.val a.val).trans inf_le_left) with t|t
    · exact t.le.trans bot_le
    · exact t.le.trans (e a t hb ha)
  rw [miss_zero h a p]
  exact bot_le

abbrev Irreds (P : Type) [SemilatticeSup P] := {p : P // SupIrred p}

abbrev Extra (P : Type) [SemilatticeSup P] [OrderBot P] :=
  {p : P // SupIrred p ∧ ¬ IsAtom p}

def jBelow (x : L) : Set (Irreds L) := {p | p.val ≤ x}

theorem j_detect [Finite L] {x y : L} (h : jBelow x ⊆ jBelow y) : x ≤ y := by
  obtain ⟨s,eq,hs⟩ := exists_supIrred_decomposition x
  rw [← eq, Finset.sup_le_iff]
  intro b hb
  apply @h ⟨b,hs hb⟩
  change b ≤ x
  rw [← eq]
  exact Finset.le_sup (f := id) hb

theorem j_bottom : jBelow (⊥ : L) = ∅ := by
  exact eq_empty_of_forall_notMem fun p hp => p.property.ne_bot (le_bot_iff.mp hp)

theorem j_small [Finite L] (p : Extra L) (x : L) :
    jBelow x ⊆ {⟨p.val,p.property.1⟩} ↔ x = ⊥ := by
  constructor
  · intro h
    have mono : ∀ z : L, z ≤ x → z ≠ ⊥ → z = p.val := by
      intro z hz hn
      have sub : jBelow z ⊆ {⟨p.val,p.property.1⟩} :=
        fun q hq => h (show q.val ≤ x from le_trans hq hz)
      obtain ⟨q,hq⟩ : (jBelow z).Nonempty := by
        by_contra! hem
        exact hn (le_bot_iff.mp (j_detect (by rw [hem]; exact empty_subset _)))
      have eq : q.val = p.val := congrArg Subtype.val (mem_singleton_iff.mp (sub hq))
      refine le_antisymm (j_detect (sub.trans (singleton_subset_iff.mpr le_rfl))) ?_
      exact eq.symm.le.trans hq
    by_contra e
    have ex := mono x le_rfl e
    apply p.property.2
    refine ⟨p.property.1.ne_bot,fun y hy => ?_⟩
    by_contra ey
    exact hy.ne (mono y (hy.le.trans_eq ex.symm) ey)
  · rintro rfl
    rw [j_bottom]
    exact empty_subset _

-- The extended order in L454 and Theorem 6.1. Every old point above
-- w_p is above p: meet that point with p in the old sublattice and use
-- the cover w_p < p. Conversely old points above p are above w_p.
structure InsertOrder {P Y : Type} [Lattice P] [BoundedOrder P] [PartialOrder Y]
    (i : P → Y) (w : Extra P → Y) : Prop where
  old_le : ∀ x y, i x ≤ i y ↔ x ≤ y
  small_le : ∀ p x, w p ≤ i x ↔ p.val ≤ x
  old_small : ∀ x p, i x ≤ w p ↔ x = ⊥
  distinct : ∀ p q, w p ≤ w q ↔ p = q
  exhaustive : ∀ y, (∃ x, i x = y) ∨ ∃ p, w p = y

variable {i : L → X} {w : Extra L → X}
theorem InsertOrder.inj (e : InsertOrder i w) : Function.Injective i :=
  fun _ _ h => le_antisymm ((e.old_le _ _).mp h.le) ((e.old_le _ _).mp h.ge)

theorem InsertOrder.separate (e : InsertOrder i w) (p : Extra L) (x : L) : w p ≠ i x := by
  intro h
  have b := (e.old_small _ _).mp h.ge
  exact p.property.1.ne_bot (le_bot_iff.mp (((e.small_le _ _).mp h.le).trans_eq b))

theorem InsertOrder.bot_eq (e : InsertOrder i w) : i ⊥ = ⊥ := by
  apply eq_bot_iff.mpr
  rcases e.exhaustive ⊥ with ⟨x,hx⟩ | ⟨p,hp⟩
  · exact ((e.old_le _ _).mpr bot_le).trans_eq hx
  · exact ((e.old_small _ _).mpr rfl).trans_eq hp

theorem InsertOrder.top_eq (e : InsertOrder i w) : i ⊤ = ⊤ := by
  apply eq_top_iff.mpr
  rcases e.exhaustive ⊤ with ⟨x,hx⟩ | ⟨p,hp⟩
  · exact hx.ge.trans ((e.old_le _ _).mpr le_top)
  · exact hp.ge.trans ((e.small_le _ _).mpr le_top)

theorem InsertOrder.lt_iff (e : InsertOrder i w) (x y) : i x < i y ↔ x < y := by
  simp only [lt_iff_le_not_ge,e.old_le]

theorem InsertOrder.size (e : InsertOrder i w) (ht : Size2 L) : Size2 X := by
  obtain ⟨x,hx,hy⟩ := ht
  exact ⟨i x,e.bot_eq ▸ (e.lt_iff _ _).mpr hx,e.top_eq ▸ (e.lt_iff _ _).mpr hy⟩

theorem InsertOrder.inf_eq (e : InsertOrder i w) (x y) :
    i (x ⊓ y) = i x ⊓ i y := by
  refine le_antisymm (le_inf ((e.old_le _ _).mpr inf_le_left)
    ((e.old_le _ _).mpr inf_le_right)) ?_
  have a : i x ⊓ i y ≤ i x := inf_le_left
  have b : i x ⊓ i y ≤ i y := inf_le_right
  rcases e.exhaustive (i x ⊓ i y) with ⟨z,h⟩ | ⟨p,h⟩
  · rw [← h] at a b ⊢
    exact (e.old_le _ _).mpr (le_inf ((e.old_le _ _).mp a) ((e.old_le _ _).mp b))
  · rw [← h] at a b ⊢
    exact (e.small_le _ _).mpr (le_inf ((e.small_le _ _).mp a) ((e.small_le _ _).mp b))

theorem InsertOrder.sup_eq (e : InsertOrder i w) (x y) :
    i (x ⊔ y) = i x ⊔ i y := by
  refine le_antisymm ?_ (sup_le ((e.old_le _ _).mpr le_sup_left)
    ((e.old_le _ _).mpr le_sup_right))
  have a : i x ≤ i x ⊔ i y := le_sup_left
  have b : i y ≤ i x ⊔ i y := le_sup_right
  rcases e.exhaustive (i x ⊔ i y) with ⟨z,h⟩ | ⟨p,h⟩
  · rw [← h] at a b ⊢
    exact (e.old_le _ _).mpr (sup_le ((e.old_le _ _).mp a) ((e.old_le _ _).mp b))
  · rw [← h] at a b ⊢
    rw [(e.old_small _ _).mp a,(e.old_small _ _).mp b,sup_idem]
    exact (e.old_small _ _).mpr rfl

theorem InsertOrder.new_atom (e : InsertOrder i w) (p) : IsAtom (w p) := by
  refine ⟨e.bot_eq ▸ e.separate p ⊥, ?_⟩
  intro y h
  rcases e.exhaustive y with ⟨x,rfl⟩ | ⟨q,rfl⟩
  · rw [(e.old_small _ _).mp h.le,e.bot_eq]
  · exact (h.ne (congrArg w ((e.distinct _ _).mp h.le))).elim

theorem InsertOrder.new_cover (e : InsertOrder i w) (p) : w p ⋖ i p.val := by
  refine ⟨lt_of_le_of_ne ((e.small_le _ _).mpr le_rfl) (e.separate _ _), ?_⟩
  intro y hy hz
  rcases e.exhaustive y with ⟨x,rfl⟩ | ⟨q,rfl⟩
  · exact hz.not_ge ((e.old_le _ _).mpr ((e.small_le _ _).mp hy.le))
  · exact hy.ne (congrArg w ((e.distinct _ _).mp hy.le))

theorem InsertOrder.cover (e : InsertOrder i w) {x y} (h : x ⋖ y) : i x ⋖ i y := by
  refine ⟨(e.lt_iff _ _).mpr h.1, ?_⟩
  intro z ha hb
  rcases e.exhaustive z with ⟨t,rfl⟩ | ⟨q,rfl⟩
  · exact h.2 ((e.lt_iff _ _).mp ha) ((e.lt_iff _ _).mp hb)
  have eq := (e.old_small _ _).mp ha.le
  have qy := (e.small_le _ _).mp hb.le
  have xq : x < q.val := eq.symm ▸ bot_lt_iff_ne_bot.mpr q.property.1.ne_bot
  have eq' := qy.eq_or_lt.resolve_right (h.2 xq)
  apply q.property.2
  refine ⟨q.property.1.ne_bot,fun t ht => ?_⟩
  by_contra hn
  exact h.2 (show x < t from eq.symm ▸ bot_lt_iff_ne_bot.mpr hn) (ht.trans_eq eq')

theorem InsertOrder.old_atom (e : InsertOrder i w) (x : L) : IsAtom (i x) ↔ IsAtom x := by
  constructor
  · intro a
    refine ⟨fun h => a.ne_bot ((congrArg i h).trans e.bot_eq), fun y hy =>
      e.inj ((a.lt_iff.mp ((e.lt_iff _ _).mpr hy)).trans e.bot_eq.symm)⟩
  · intro a
    exact CovBy.isAtom (e.bot_eq ▸ e.cover a.bot_covBy)

theorem InsertOrder.atomistic [Finite L] (e : InsertOrder i w) : IsAtomistic X := by
  constructor
  intro a
  refine ⟨{z | IsAtom z ∧ z ≤ a}, ⟨fun _ h => h.2, ?_⟩,fun _ h => h.1⟩
  intro b hb
  rcases e.exhaustive a with ⟨x,rfl⟩ | ⟨q,rfl⟩
  · rcases e.exhaustive b with ⟨y,rfl⟩ | ⟨p,rfl⟩
    · apply (e.old_le _ _).mpr
      apply j_detect
      intro q hq
      by_cases ha : IsAtom q.val
      · exact (e.old_le _ _).mp (hb ⟨(e.old_atom _).mpr ha,(e.old_le _ _).mpr hq⟩)
      let u : Extra L := ⟨q.val,q.property,ha⟩
      exact (e.small_le u y).mp (hb ⟨e.new_atom u,(e.small_le u x).mpr hq⟩)
    · apply (e.old_small _ _).mpr
      apply (j_small p x).mp
      intro q hq
      by_cases ha : IsAtom q.val
      · exact (ha.ne_bot ((e.old_small _ _).mp
          (hb ⟨(e.old_atom _).mpr ha,(e.old_le _ _).mpr hq⟩))).elim
      let u : Extra L := ⟨q.val,q.property,ha⟩
      have eq := (e.distinct u p).mp (hb ⟨e.new_atom u,(e.small_le u x).mpr hq⟩)
      exact mem_singleton_iff.mpr (Subtype.ext (congrArg (fun t : Extra L => t.val) eq))
  · exact hb ⟨e.new_atom q,le_rfl⟩

def ConditionC (f : L → X) (v : Extra L → X) (T : Op X) :=
  ∀ p : Extra L, p.val ≠ ⊤ → T (v p) (v p) ≠ ⊥ →
  ∃ a : Atoms X, a.val ≤ f p.val ∧ a.val ≠ v p ∧ T a.val a.val ≠ ⊥

theorem active_iff {T : Op X} (t : NormOn (core X) T) (a : Atoms X) :
    a ∈ active T ↔ T a.val a.val ≠ ⊥ := by
  have ha : a.val ∈ core X := .inr (.inr a.property)
  have h := (on_le t (Or.inr (Or.inl rfl)) ha ha).trans inf_le_left
  exact ⟨fun h' => fun hz => a.property.ne_bot ((show T a.val a.val = a.val from h').symm.trans hz),
    fun h' => (a.property.le_iff.mp h).resolve_left h'⟩

theorem InsertOrder.non_top (e : InsertOrder i w) {x : L} (h : x ≠ ⊤) : i x ≠ ⊤ :=
  fun hx => h (e.inj (hx.trans e.top_eq.symm))

theorem restrict_condition (e : InsertOrder i w) {T : Op X} (t : NormOn (core X) T)
    (r : AtomicRule (active T) F) : ClosedOn (range i) F ↔ ConditionC i w T := by
  constructor
  · intro h p hp hn
    by_contra! no
    let u : Atoms X := ⟨w p,e.new_atom p⟩
    have hu := (active_iff t u).mpr hn
    have le := (e.small_le p p.val).mpr le_rfl
    have he : F (i p.val) (i p.val) = w p := by
      refine le_antisymm ((r.2.2 _ _ (e.non_top hp) (e.non_top hp) _).mpr ?_)
        ((r.keeps hu _ _).mpr ⟨le,le⟩)
      intro a ha ax _
      by_contra nh
      exact ((active_iff t a).mp ha) (no a ax (fun heq => nh heq.le))
    obtain ⟨x,hx⟩ := h _ (mem_range_self p.val) _ (mem_range_self p.val)
    exact e.separate p x (hx.trans he).symm
  · rintro c _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    by_cases hx : i x = ⊤
    · rw [hx,r.2.1]
      exact mem_range_self _
    by_cases hy : i y = ⊤
    · rw [hy,r.1]
      exact mem_range_self _
    rcases e.exhaustive (F (i x) (i y)) with h | ⟨p,hp⟩
    · exact h
    exfalso
    have le := hp.le.trans (r.le _ _)
    have hpx := (e.small_le p x).mp (le.trans inf_le_left)
    have hpy := (e.small_le p y).mp (le.trans inf_le_right)
    have ht : p.val ≠ ⊤ := fun heq => hx
      ((congrArg i (eq_top_iff.mpr (heq.ge.trans hpx))).trans e.top_eq)
    have nz : ¬ F (i x) (i y) ≤ ⊥ :=
      fun l => (e.new_atom p).ne_bot (le_bot_iff.mp (hp.le.trans l))
    rw [r.2.2 _ _ hx hy] at nz
    push Not at nz
    obtain ⟨b,bh,bx,by',_⟩ := nz
    have hb : b.val = w p := ((e.new_atom p).le_iff.mp
      (((r.keeps bh _ _).mpr ⟨bx,by'⟩).trans_eq hp.symm)).resolve_left b.property.ne_bot
    obtain ⟨a,ap,an,az⟩ := c p ht (hb ▸ (active_iff t b).mp bh)
    have ha := (active_iff t a).mpr az
    have low := (r.keeps ha _ _).mpr ⟨ap.trans ((e.old_le _ _).mpr hpx),
      ap.trans ((e.old_le _ _).mpr hpy)⟩
    exact an (((e.new_atom p).le_iff.mp (low.trans_eq hp.symm)).resolve_left a.property.ne_bot)

variable {P : Type} [CompleteLattice P] {f : P → X} {v : Extra P → X}
def Pullback (g : P → X) (U : Op X) (R : Op P) :=
  ∀ x y, U (g x) (g y) = g (R x y)

theorem InsertOrder.norm_pull (e : InsertOrder f v) (t : TriNorm F)
    {R : Op P} (h : Pullback f F R) : TriNorm R := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    exact e.inj (by rw [← h,e.top_eq,t.1])
  · intro x y
    exact e.inj (by rw [← h,← h,t.2.1])
  · intro x y z hy
    apply (e.old_le _ _).mp
    rw [← h,← h]
    exact t.2.2.1 _ _ _ ((e.old_le _ _).mpr hy)
  · intro x y z
    exact e.inj (by rw [← h,← h,← h,← h,t.2.2.2])

theorem InsertOrder.sup_all [Finite P] (e : InsertOrder f v) (s : Set P) :
    f (sSup s) = sSup (f '' s) := by
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty => rw [image_empty,sSup_empty,sSup_empty,e.bot_eq]
  | @insert a s _ _ ih => rw [image_insert_eq,sSup_insert,sSup_insert,e.sup_eq,ih]

theorem InsertOrder.semi_pull [Finite P] (e : InsertOrder f v) (c : LeftSemi F)
    {R : Op P} (h : Pullback f F R) : LeftSemi R := by
  intro a s hs
  apply e.inj
  rw [← h,e.sup_all,c _ _ (by rw [← e.sup_all]; exact e.non_top hs),e.sup_all]
  simp only [image_image,h a]

theorem sup_irred_member [Finite P] (j : SupIrred (⊤ : P)) (s : Set P) :
    sSup s = ⊤ → ⊤ ∈ s := by
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty =>
    intro h
    exact (j.ne_bot (h.symm.trans sSup_empty)).elim
  | @insert a s _ _ ih =>
    rw [sSup_insert]
    intro h
    rcases j.2 h with ha | hs
    · exact mem_insert_iff.mpr (.inl ha.symm)
    · exact mem_insert_of_mem _ (ih hs)

theorem semi_continuous [Finite P] (j : SupIrred (⊤ : P)) {R : Op P}
    (t : TriNorm R) (c : LeftSemi R) : LeftJoin R := by
  intro a s
  by_cases h : sSup s = ⊤
  · rw [h]
    refine le_antisymm (le_sSup (mem_image_of_mem _ (sup_irred_member j s h))) ?_
    apply sSup_le
    rintro _ ⟨x,_,rfl⟩
    exact t.2.2.1 _ _ _ le_top
  exact c _ _ h

def Restricted (g : P → X) (u : Extra P → X) : Set (Op P) :=
  {R | ∃ T F : Op X, NormOn (core X) T ∧ ExtendsBy T F ∧ ConditionC g u T ∧ Pullback g F R}

theorem pull_closed {P X : Type} {f : P → X} {F : Op X} {R : Op P} (h : Pullback f F R) : ClosedOn (range f) F := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  exact ⟨R x y,(h x y).symm⟩

theorem restricted_iff [Finite P] (e : InsertOrder f v) (ht : Size2 P) {R : Op P} :
    R ∈ Restricted f v ↔ ∃ (s : Set (Atoms X)) (U : Op X), AtomicRule s U ∧ Pullback f U R := by
  let _ := e.atomistic
  have h := e.size ht
  constructor
  · rintro ⟨T,U,t,ex,_,pb⟩
    exact ⟨_,U,(generated_iff_rule h t).mp ex,pb⟩
  · rintro ⟨s,U,r,pb⟩
    obtain ⟨T,t,ex⟩ := (generated_rule h).mpr ⟨s,r⟩
    exact ⟨T,U,t,ex,(restrict_condition e t ((generated_iff_rule h t).mp ex)).mp
      (pull_closed pb),pb⟩

theorem atomic_union (h : AtomicRule α U) (g : AtomicRule β V) :
    AtomicRule (α ∪ β) (U ⊔ V) := by
  refine ⟨fun x => ?_,fun x => ?_,?_⟩
  · change U x ⊤ ⊔ V x ⊤ = x
    rw [h.1,g.1,sup_idem]
  · change U ⊤ x ⊔ V ⊤ x = x
    rw [h.2.1,g.2.1,sup_idem]
  intro x y hx hy z
  change U x y ⊔ V x y ≤ z ↔ _
  rw [sup_le_iff,h.2.2 _ _ hx hy,g.2.2 _ _ hx hy]
  exact ⟨fun ⟨m,n⟩ a ha => Or.elim ha (m a) (n a),
    fun k => ⟨fun a ha => k a (.inl ha),fun a ha => k a (.inr ha)⟩⟩

theorem restricted_norm [Finite P] (e : InsertOrder f v) (ht : Size2 P)
    {R : Op P} (h : R ∈ Restricted f v) : TriNorm R := by
  obtain ⟨_,_,r,pb⟩ := (restricted_iff e ht).mp h
  exact e.norm_pull r.norm pb

theorem restricted_sup [Finite P] (e : InsertOrder f v) (ht : Size2 P)
    {R S : Op P} (h : R ∈ Restricted f v) (g : S ∈ Restricted f v) :
    R ⊔ S ∈ Restricted f v := by
  obtain ⟨s,U,r,pb⟩ := (restricted_iff e ht).mp h
  obtain ⟨t,V,a,pc⟩ := (restricted_iff e ht).mp g
  apply (restricted_iff e ht).mpr
  refine ⟨s ∪ t,U ⊔ V,atomic_union r a,?_⟩
  intro x y
  change U (f x) (f y) ⊔ V (f x) (f y) = f (R x y ⊔ S x y)
  rw [pb,pc,e.sup_eq]

theorem restricted_bottom [Finite P] (e : InsertOrder f v) (ht : Size2 P) :
    drastic ∈ Restricted f v ∧ ∀ R ∈ Restricted f v, drastic ≤ R := by
  have b : Pullback f drastic drastic := by
    intro x y
    have h : ∀ a, f a = ⊤ ↔ a = ⊤ :=
      fun a => ⟨fun h => e.inj (h.trans e.top_eq.symm),fun h => (congrArg f h).trans e.top_eq⟩
    unfold drastic
    simp only [h]
    split
    · exact (e.inf_eq x y).symm
    · exact e.bot_eq.symm
  refine ⟨(restricted_iff e ht).mpr ⟨_,_,drastic_rule,b⟩,?_⟩
  intro R h x y
  obtain ⟨s,U,r,pb⟩ := (restricted_iff e ht).mp h
  apply (e.old_le _ _).mp
  rw [← b,← pb]
  exact ((rule_order drastic_rule r (e.size ht)).mpr (empty_subset _)) _ _

def HasLatticeOrder {A : Type} [PartialOrder A] (S : Set A) :=
  ∀ x y : S, (∃ z : S, IsLUB {x,y} z) ∧ ∃ z : S, IsGLB {x,y} z

theorem finite_join_lattice {A : Type} [SemilatticeSup A] [Finite A]
    {S : Set A} {b : A} (h : b ∈ S ∧ ∀ z ∈ S, b ≤ z)
    (j : ∀ {x y}, x ∈ S → y ∈ S → x ⊔ y ∈ S) : HasLatticeOrder S := by
  intro x y
  constructor
  · refine ⟨⟨x.val ⊔ y.val,j x.property y.property⟩,?_,?_⟩
    · intro a ha
      rcases mem_insert_iff.mp ha with rfl | ha
      · exact le_sup_left (a := a.val) (b := y.val)
      rw [mem_singleton_iff] at ha
      subst a
      exact le_sup_right (a := x.val) (b := y.val)
    · intro z hz
      exact sup_le (show x.val ≤ z.val from hz (by simp : x ∈ ({x,y} : Set S)))
        (show y.val ≤ z.val from hz (by simp : y ∈ ({x,y} : Set S)))
  let D := {a : A | a ∈ S ∧ a ≤ x.val ∧ a ≤ y.val}
  obtain ⟨z,hz,hmax⟩ := D.toFinite.exists_maximal
    ⟨b,h.1,h.2 _ x.property,h.2 _ y.property⟩
  refine ⟨⟨z,hz.1⟩,?_,?_⟩
  · intro a ha
    rcases mem_insert_iff.mp ha with rfl | ha
    · exact hz.2.1
    rw [mem_singleton_iff] at ha
    subst a
    exact hz.2.2
  · intro a ha
    have hx : a.val ≤ x.val := ha (by simp : x ∈ ({x,y} : Set S))
    have hy : a.val ≤ y.val := ha (by simp : y ∈ ({x,y} : Set S))
    have hm : z ⊔ a.val ∈ D :=
      ⟨j hz.1 a.property,sup_le hz.2.1 hx,sup_le hz.2.2 hy⟩
    exact le_sup_right.trans (hmax hm le_sup_left)

-- L158 fixes length at least two. L268 defines the overline by L210.
-- Complete lattice structures on both finite lattices supply their joins.
def claim_1 : Prop :=
  ∀ (P X : Type) [CompleteLattice P] [Finite P] [CompleteLattice X],
    Size2 P → ∀ (f : P → X) (v : Extra P → X), InsertOrder f v →
    ∀ (F : Op X) (R : Op P), Generated F → TriNorm F → LeftSemi F →
      Pullback f F R → TriNorm R → LeftSemi R

theorem prove_claim_1 : claim_1 :=
  fun _ _ _ _ _ _ _ _ e _ _ _ _ c h _ => e.semi_pull c h

-- L158 fixes length at least two. L268 defines the overline by L210.
-- Complete lattice structures on both finite lattices supply their joins.
def claim_2 : Prop :=
  ∀ (P X : Type) [CompleteLattice P] [Finite P] [CompleteLattice X],
    Size2 P → ∀ (f : P → X) (v : Extra P → X), InsertOrder f v → SupIrred (⊤ : P) →
    ∀ (F : Op X) (R : Op P), Generated F → TriNorm F → LeftSemi F →
      Pullback f F R → TriNorm R → LeftJoin R

theorem prove_claim_2 : claim_2 :=
  fun _ _ _ _ _ _ _ _ e j _ _ _ _ c h t => semi_continuous j t (e.semi_pull c h)

-- L158 fixes length at least two. L268 defines the overline by L210.
-- Complete lattice structures on both finite lattices supply their joins.
def claim_3 : Prop :=
  ∀ (P X : Type) [CompleteLattice P] [Finite P] [CompleteLattice X],
    Size2 P → ∀ (f : P → X) (v : Extra P → X), InsertOrder f v →
    ((Restricted f v).Nonempty ∧ HasLatticeOrder (Restricted f v)) ∧
      ∀ R ∈ Restricted f v, TriNorm R

theorem prove_claim_3 : claim_3 := by
  intro P X _ _ _ ht f v e
  exact ⟨⟨⟨drastic,(restricted_bottom e ht).1⟩,
    finite_join_lattice (restricted_bottom e ht) (restricted_sup e ht)⟩,
    fun _ => restricted_norm e ht⟩

variable {P X : Type} [CompleteLattice P] [Finite P] [CompleteLattice X]
  {f : P → X} {v : Extra P → X}

theorem generated_semi (e : InsertOrder f v) (ht : Size2 P) {T : Op X}
    (hT : TriNorm T) (hs : LeftSemi T) : Generated T := by
  let _ := e.atomistic
  exact (generated_rule (e.size ht)).mpr ⟨active T,semi_rule hT hs⟩

theorem separate_closure (e : InsertOrder f v) (ht : Size2 P)
    {R S : Op P} (hr : R ∈ Restricted f v) (hs : S ∈ Restricted f v) :
    R ⊔ S ∈ Restricted f v := restricted_sup e ht hr hs

end Audit.A9806
