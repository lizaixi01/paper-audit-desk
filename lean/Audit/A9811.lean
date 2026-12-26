import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9811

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

noncomputable def assemble {X : Type} [CompleteLattice X] (s : Set (Atoms X)) (x y : X) : X :=
  if x = ⊤ then y else if y = ⊤ then x else
  sSup {u : X | Supports s u ∧ u ≤ x ∧ u ≤ y}

theorem assemble_rule {X : Type} [CompleteLattice X] (s : Set (Atoms X)) :
    AtomicRule s (assemble s) := by
  refine ⟨fun x => by by_cases h : x = ⊤ <;> simp [assemble,h],
    fun x => by simp [assemble],?_⟩
  intro x y hx hy z
  simp only [assemble,ite_eq_right hx,ite_eq_right hy]
  constructor
  · intro e a ha p q
    exact (le_sSup (show a.val ∈ {u : X | Supports s u ∧ u ≤ x ∧ u ≤ y}
      from ⟨⟨a.property,ha⟩,p,q⟩)).trans e
  intro h
  apply sSup_le
  rintro u ⟨⟨a,b⟩,p,q⟩
  exact h ⟨u,a⟩ b p q

abbrev Family (X : Type) [Lattice X] [BoundedOrder X] := {U : Op X // Generated U}

variable {B : Type} [BooleanAlgebra B]
variable {X : Type} [CompleteLattice X]
variable {F : Op X}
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

theorem j_atom {x : L} (hx : IsAtom x) : SupIrred x := by
  refine ⟨fun h => hx.ne_bot (isMin_iff_eq_bot.mp h), ?_⟩
  intro b c e
  rcases hx.le_iff.mp (le_sup_left.trans_eq e) with rfl | hb
  · right
    simpa using e
  exact .inl hb

theorem j_single {x : L} (hx : IsAtom x) :
    jBelow x = {⟨x,j_atom hx⟩} := by
  ext p
  change p.val ≤ x ↔ p = _
  rw [hx.le_iff, or_iff_right p.property.ne_bot, Subtype.ext_iff]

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

abbrev Pieces (P : Type) [Lattice P] :=
  {s : Set (Irreds P) // (∃ x, s = jBelow x) ∨ s.Subsingleton}

def oldPoint (x : X) : Pieces X := ⟨jBelow x,.inl ⟨x,rfl⟩⟩

def freshPoint (p : Extra X) : Pieces X :=
  ⟨{⟨p.val,p.property.1⟩},.inr subsingleton_singleton⟩

noncomputable def closeJ (s : Set (Irreds X)) : Pieces X :=
  if h : s.Subsingleton then ⟨s,.inr h⟩ else oldPoint (sSup (Subtype.val '' s))

theorem closeJ_le (s : Set (Irreds X)) (y : Pieces X) :
    closeJ s ≤ y ↔ s ⊆ y.val := by
  have hs : s ⊆ (closeJ s).val := by
    intro p hp
    unfold closeJ
    split
    · exact hp
    exact le_sSup (mem_image_of_mem _ hp)
  refine ⟨fun h => hs.trans h,fun h => ?_⟩
  unfold closeJ
  split
  · exact h
  next e =>
    rcases y.property with ⟨x,hx⟩ | hu
    · change jBelow _ ⊆ y.val
      rw [hx] at h ⊢
      intro p hp
      exact le_trans hp (sSup_le (by rintro _ ⟨q,hq,rfl⟩; exact h hq))
    exact (e (hu.anti h)).elim

noncomputable abbrev piecesLattice (P : Type) [CompleteLattice P] : CompleteLattice (Pieces P) :=
  letI : SupSet (Pieces P) := ⟨fun s => closeJ {q | ∃ y ∈ s, q ∈ y.val}⟩
  completeLatticeOfSup _ (by
    intro s
    constructor
    · intro z hz q hq
      exact (closeJ_le _ _).mp le_rfl (show ∃ y ∈ s, q ∈ (y : Pieces P).val from ⟨z,hz,hq⟩)
    · intro y hy
      apply (closeJ_le _ _).mpr
      rintro q ⟨z,hz,hq⟩
      exact hy hz hq)

structure InsertOrder {P Y : Type} [Lattice P] [BoundedOrder P] [PartialOrder Y]
    (i : P → Y) (w : Extra P → Y) : Prop where
  old_le : ∀ x y, i x ≤ i y ↔ x ≤ y
  small_le : ∀ p x, w p ≤ i x ↔ p.val ≤ x
  old_small : ∀ x p, i x ≤ w p ↔ x = ⊥
  distinct : ∀ p q, w p ≤ w q ↔ p = q
  exhaustive : ∀ y, (∃ x, i x = y) ∨ ∃ p, w p = y

theorem pieces_order [Finite X] : InsertOrder (oldPoint (X := X)) freshPoint := by
  constructor
  · intro x y
    exact ⟨j_detect,fun h _ hp => le_trans hp h⟩
  · intro p x
    exact singleton_subset_iff
  · exact fun x p => j_small p x
  · intro p q
    apply Iff.intro
    · intro h
      apply Subtype.ext
      have hq : (⟨p.val,p.property.1⟩ : Irreds X) ∈ {(⟨q.val,q.property.1⟩ : Irreds X)} :=
        h (mem_singleton _)
      exact congrArg (fun t : Irreds X => t.val) (mem_singleton_iff.mp hq)
    exact fun e => e ▸ le_rfl
  · rintro ⟨s,⟨x,rfl⟩ | hs⟩
    · exact .inl ⟨x,rfl⟩
    rcases s.eq_empty_or_nonempty with rfl | ⟨p,hp⟩
    · exact .inl ⟨⊥,Subtype.ext j_bottom⟩
    have eq := hs.eq_singleton_of_mem hp
    by_cases a : IsAtom p.val
    · exact .inl ⟨p.val,Subtype.ext ((j_single a).trans eq.symm)⟩
    exact .inr ⟨⟨p.val,p.property,a⟩,Subtype.ext eq.symm⟩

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

def Restricted (g : P → X) (u : Extra P → X) : Set (Op P) :=
  {R | ∃ T F : Op X, NormOn (core X) T ∧ ExtendsBy T F ∧ ConditionC g u T ∧ Pullback g F R}

theorem pull_closed {P X : Type} {f : P → X} {F : Op X} {R : Op P} (h : Pullback f F R) : ClosedOn (range f) F := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  exact ⟨R x y,(h x y).symm⟩

theorem closed_pull {P X : Type} {f : P → X} {F : Op X} (h : ClosedOn (range f) F) : ∃ R, Pullback f F R := by
  have sub : ∀ x y, ∃ z, f z = F (f x) (f y) :=
    fun x y => h (f x) (mem_range_self x) (f y) (mem_range_self y)
  choose R hR using sub
  exact ⟨R,fun x y => (hR x y).symm⟩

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

theorem withTop_atom {A : Type} [PartialOrder A] [OrderBot A] {x : A} (a : IsAtom x) :
    IsAtom (x : WithTop A) := by
  refine ⟨fun h => a.ne_bot (WithTop.coe_eq_coe.mp h),?_⟩
  intro y h
  obtain ⟨z,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h)
  rw [a.lt_iff.mp (WithTop.coe_lt_coe.mp h),WithTop.coe_bot]

abbrev ForkBase := WithTop (Set Bool)
abbrev Fork := WithTop ForkBase

def forkAtom (b : Bool) : Atoms Fork :=
  ⟨↑(↑({b} : Set Bool) : ForkBase),withTop_atom (withTop_atom (isAtom_singleton b))⟩

def forkStem : Extra Fork :=
  ⟨↑(⊤ : ForkBase),by
    have l : (forkAtom false).val < (↑(⊤ : ForkBase) : Fork) :=
      WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top _)
    refine ⟨⟨fun m => l.not_ge (le_of_eq_of_le (isMin_iff_eq_bot.mp m) bot_le),?_⟩,
      fun h => (forkAtom false).property.ne_bot (h.lt_iff.mp l)⟩
    intro x y e
    have hx : x ≤ (↑(⊤ : ForkBase) : Fork) := le_sup_left.trans_eq e
    have hy : y ≤ (↑(⊤ : ForkBase) : Fork) := le_sup_right.trans_eq e
    obtain ⟨x,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hx)
    obtain ⟨y,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hy)
    rw [← WithTop.coe_sup,WithTop.coe_eq_coe] at e
    by_cases h : x = ⊤
    · exact .inl (congrArg WithTop.some h)
    by_cases g : y = ⊤
    · exact .inr (congrArg WithTop.some g)
    obtain ⟨x,rfl⟩ := WithTop.ne_top_iff_exists.mp h
    obtain ⟨y,rfl⟩ := WithTop.ne_top_iff_exists.mp g
    rw [← WithTop.coe_sup] at e
    exact (WithTop.coe_ne_top e).elim⟩

theorem fork_nontrivial : Size2 Fork :=
  ⟨forkStem.val,bot_lt_iff_ne_bot.mpr forkStem.property.1.ne_bot,WithTop.coe_lt_top _⟩

def Clean (f : P → X) (_v : Extra P → X) (s : Set (Atoms X)) :=
  ClosedOn (range f) (assemble s)

theorem clean_iff (e : InsertOrder f v) (ht : Size2 P) (s : Set (Atoms X)) :
    Clean f v s ↔ ConditionC f v (basic s) := by
  have r : AtomicRule (active (basic s)) (assemble s) := by
    rw [active_basic (e.size ht)]
    exact assemble_rule s
  exact restrict_condition e (core_basic _) r

theorem clean_union (e : InsertOrder f v) {s t : Set (Atoms X)} (ht : Size2 P)
    (cs : Clean f v s) (ct : Clean f v t) : Clean f v (s ∪ t) := by
  have u := (assemble_rule (s ∪ t)).unique (atomic_union (assemble_rule s)
    (assemble_rule t)) (e.size ht)
  unfold Clean
  rw [u]
  intro x hx y hy
  obtain ⟨z,hz⟩ := cs x hx y hy
  obtain ⟨a,ha⟩ := ct x hx y hy
  exact ⟨z ⊔ a,by rw [e.sup_eq,hz,ha];rfl⟩

theorem not_clean_intersection {g : Fork → X} {u : Extra Fork → X} (e : InsertOrder g u) :
    ∃ s t : Set (Atoms X), Clean g u s ∧ Clean g u t ∧ ¬ Clean g u (s ∩ t) := by
  let a : Bool → Atoms X := fun b => ⟨g (forkAtom b).val,(e.old_atom _).mpr (forkAtom b).property⟩
  let z : Atoms X := ⟨u forkStem,e.new_atom _⟩
  let S := fun b => ({z,a b} : Set (Atoms X))
  have h := e.size fork_nontrivial
  have activeAt : ∀ (s : Set (Atoms X)) (x : Atoms X),
      basic s x.val x.val ≠ ⊥ ↔ x ∈ s := by
    intro s x
    rw [← active_iff (core_basic s),active_basic h]
  have cl : ∀ b, Clean g u (S b) := by
    intro b
    apply (clean_iff e fork_nontrivial _).mpr
    intro p _ ac
    let w' : Atoms X := ⟨u p,e.new_atom p⟩
    have m := (activeAt (S b) w').mp ac
    rcases mem_insert_iff.mp m with eq | eq
    · have ep : p = forkStem := (e.distinct p forkStem).mp
        (congrArg (fun x : Atoms X => x.val) eq).le
      subst p
      have le : (forkAtom b).val ≤ forkStem.val := WithTop.coe_le_coe.mpr le_top
      exact ⟨a b,(e.old_le _ _).mpr le,(e.separate _ _).symm,
        (activeAt _ _).mpr (mem_insert_of_mem _ (mem_singleton _))⟩
    exact (e.separate p _ (congrArg (fun x : Atoms X => x.val)
      (mem_singleton_iff.mp eq))).elim
  refine ⟨S false,S true,cl _,cl _,?_⟩
  intro clean
  have c := (clean_iff e fork_nontrivial _).mp clean
  have mz : z ∈ S false ∩ S true := ⟨mem_insert _ _,mem_insert _ _⟩
  obtain ⟨x,_,ne,nz⟩ := c forkStem WithTop.coe_ne_top ((activeAt _ _).mpr mz)
  obtain ⟨l,r⟩ := (activeAt _ _).mp nz
  have neq : x ≠ z := fun eq => ne (congrArg Subtype.val eq)
  have eq : a false = a true :=
    (mem_singleton_iff.mp ((mem_insert_iff.mp l).resolve_left neq)).symm.trans
      (mem_singleton_iff.mp ((mem_insert_iff.mp r).resolve_left neq))
  have eqb := e.inj (show g (forkAtom false).val = g (forkAtom true).val from
    congrArg (fun x : Atoms X => x.val) eq)
  have hfalse : ({false} : Set Bool) = {true} :=
    WithTop.coe_eq_coe.mp (WithTop.coe_eq_coe.mp eqb)
  simp at hfalse

variable {P X : Type} [CompleteLattice P] [Finite P] [CompleteLattice X]
  {f : P → X} {v : Extra P → X}
  {s t : Set (Atoms X)} {R S : Op P}

theorem irreducible_member18 {p : P} (j : SupIrred p) (A : Set P) :
    sSup A = p → p ∈ A := by
  induction A, A.toFinite using Set.Finite.induction_on with
  | empty =>
    intro h
    exact (j.ne_bot (h.symm.trans sSup_empty)).elim
  | @insert a A _ _ ih =>
    rw [sSup_insert]
    intro h
    rcases j.2 h with ha|hs
    · exact mem_insert_iff.mpr (.inl ha.symm)
    · exact mem_insert_of_mem _ (ih hs)

theorem strict_predecessor18 (p : Extra P) :
    sSup (Iio p.val) < p.val := by
  refine lt_of_le_of_ne (sSup_le (fun y hy => (mem_Iio.mp hy).le)) ?_
  intro e
  exact (lt_irrefl p.val) (irreducible_member18 p.property.1 _ e)

omit [Finite P] in
theorem other_below18 (e : InsertOrder f v) (p : Extra P) (a : Atoms X)
    (ha : a.val ≤ f p.val) (hne : a.val ≠ v p) :
    a.val ≤ f (sSup (Iio p.val)) := by
  rcases e.exhaustive a.val with ⟨x,hx⟩|⟨q,hq⟩
  · have hxa : IsAtom x := (e.old_atom _).mp (hx.symm ▸ a.property)
    have hlt : x < p.val := lt_of_le_of_ne ((e.old_le _ _).mp (hx.le.trans ha))
      fun he => p.property.2 (he ▸ hxa)
    exact hx.ge.trans ((e.old_le _ _).mpr (le_sSup (mem_Iio.mpr hlt)))
  · have hlt : q.val < p.val := lt_of_le_of_ne ((e.small_le _ _).mp (hq.le.trans ha))
      fun he => hne (hq.symm.trans (congrArg v (Subtype.ext he)))
    exact hq.ge.trans ((e.small_le _ _).mpr (le_sSup (mem_Iio.mpr hlt)))

def visible18 (f : P → X) : Set (Atoms X) :=
  {a | ∃ x : P, x ≠ ⊤ ∧ a.val ≤ f x}

theorem extra_test18 (e : InsertOrder f v) (p : Extra P) (hp : p.val ≠ ⊤)
    (s : Set (Atoms X)) :
    v p ≤ assemble s (f p.val) (f p.val) ↔ (⟨v p,e.new_atom p⟩ : Atoms X) ∈ s := by
  constructor
  · intro h
    by_contra hn
    have hh : assemble s (f p.val) (f p.val) ≤ f (sSup (Iio p.val)) := by
      apply ((assemble_rule s).2.2 _ _ (e.non_top hp) (e.non_top hp) _).mpr
      intro a ha hl _
      exact other_below18 e p a hl (fun he => hn (by
        rw [show (⟨v p,e.new_atom p⟩ : Atoms X) = a from Subtype.ext he.symm]
        exact ha))
    exact (strict_predecessor18 p).not_ge ((e.small_le _ _).mp (h.trans hh))
  · intro ha
    have h := (e.small_le p p.val).mpr le_rfl
    exact ((assemble_rule s).keeps ha _ _).mpr ⟨h,h⟩

theorem diagonal18 (e : InsertOrder f v) (p : Extra P) (hp : p.val ≠ ⊤)
    (pb : Pullback f (assemble s) R) :
    R p.val p.val = p.val ↔ (⟨v p,e.new_atom p⟩ : Atoms X) ∈ s := by
  rw [← extra_test18 e p hp,pb,e.small_le]
  exact ⟨fun h => h.ge,fun h => le_antisymm ((e.old_le _ _).mp (by
    rw [← pb]
    exact ((assemble_rule s).le _ _).trans inf_le_left)) h⟩

omit [Finite P] in
theorem trim18 (e : InsertOrder f v) (s : Set (Atoms X)) (x y : P) :
    assemble (s ∩ visible18 f) (f x) (f y) = assemble s (f x) (f y) := by
  by_cases hx : f x = ⊤
  · rw [hx,(assemble_rule _).2.1,(assemble_rule _).2.1]
  by_cases hy : f y = ⊤
  · rw [hy,(assemble_rule _).1,(assemble_rule _).1]
  have hn : x ≠ ⊤ := fun he => hx ((congrArg f he).trans e.top_eq)
  apply le_antisymm
  · exact ((assemble_rule _).2.2 _ _ hx hy _).mpr (fun a ha ha1 ha2 =>
      ((assemble_rule s).keeps ha.1 _ _).mpr ⟨ha1,ha2⟩)
  · exact ((assemble_rule s).2.2 _ _ hx hy _).mpr (fun a ha ha1 ha2 =>
      ((assemble_rule (s ∩ visible18 f)).keeps ⟨ha,x,hn,ha1⟩ _ _).mpr ⟨ha1,ha2⟩)

theorem reflected18 (e : InsertOrder f v) (ht : Size2 P)
    (hr : Pullback f (assemble s) R) (hs : Pullback f (assemble t) S) :
    R ≤ S ↔ s ∩ visible18 f ⊆ t ∩ visible18 f := by
  constructor
  · intro h a ha
    refine ⟨?_,ha.2⟩
    rcases e.exhaustive a.val with ⟨x,hx⟩|⟨p,hp⟩
    · have hh := (e.old_le _ _).mpr (h x x)
      rw [← hr,← hs,hx,rule_diag (assemble_rule s) (e.size ht),
        rule_diag (assemble_rule t) (e.size ht),ite_eq_left ha.1] at hh
      by_contra hn
      rw [ite_eq_right hn] at hh
      exact a.property.ne_bot (bot_unique hh)
    · obtain ⟨x,hx,hax⟩ := ha.2
      have hne : p.val ≠ ⊤ := fun he =>
        hx (top_unique (he.ge.trans ((e.small_le _ _).mp (hp.le.trans hax))))
      have he : (⟨v p,e.new_atom p⟩ : Atoms X) = a := Subtype.ext hp
      have hl : v p ≤ assemble s (f p.val) (f p.val) := (extra_test18 e p hne s).mpr
        (by rw [he];exact ha.1)
      have hh := (e.old_le _ _).mpr (h p.val p.val)
      rw [← hr,← hs] at hh
      rw [← he]
      exact (extra_test18 e p hne t).mp (hl.trans hh)
  · intro h x y
    have a := (rule_order (assemble_rule _) (assemble_rule _) (e.size ht)).mpr h (f x) (f y)
    rw [trim18 e,trim18 e,hr,hs] at a
    exact (e.old_le _ _).mp a

theorem canonical_exists18 (e : InsertOrder f v) (ht : Size2 P)
    (hr : R ∈ Restricted f v) :
    ∃! a : Set (Atoms X), a ⊆ visible18 f ∧ Pullback f (assemble a) R := by
  obtain ⟨s,U,hu,hp⟩ := (restricted_iff e ht).mp hr
  have hsu := (assemble_rule s).unique hu (e.size ht)
  subst U
  refine ⟨s ∩ visible18 f,⟨inter_subset_right,fun x y => (trim18 e s x y).trans (hp x y)⟩,?_⟩
  rintro a ⟨ha,hA⟩
  have hle := (reflected18 e ht hA hp).mp le_rfl
  have hge := (reflected18 e ht hp hA).mp le_rfl
  rw [inter_eq_self_of_subset_left ha] at hle hge
  exact le_antisymm hle hge

noncomputable def representative18 (e : InsertOrder f v) (ht : Size2 P)
    (r : ↥(Restricted f v)) : Set (Atoms X) :=
  (canonical_exists18 e ht r.property).exists.choose

theorem rep_spec18 (e : InsertOrder f v) (ht : Size2 P) (r : ↥(Restricted f v)) :
    representative18 e ht r ⊆ visible18 f ∧
      Pullback f (assemble (representative18 e ht r)) r.val :=
  (canonical_exists18 e ht r.property).exists.choose_spec

noncomputable def supported18 (e : InsertOrder f v) (ht : Size2 P) :
    Set (Atoms X) ≃o Family X := by
  let _ := e.atomistic
  let u : Set (Atoms X) → Family X := fun a =>
    ⟨assemble a,(generated_rule (e.size ht)).mpr ⟨a,assemble_rule a⟩⟩
  refine OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff u (fun a b =>
    rule_order (assemble_rule a) (assemble_rule b) (e.size ht))) ?_
  rintro ⟨U,hU⟩
  obtain ⟨a,ha⟩ := (generated_rule (e.size ht)).mp hU
  exact ⟨a,Subtype.ext ((assemble_rule a).unique ha (e.size ht))⟩

theorem supported_val18 (e : InsertOrder f v) (ht : Size2 P) (a : Set (Atoms X)) :
    (supported18 e ht a).val = assemble a := rfl

noncomputable def lift18 (e : InsertOrder f v) (ht : Size2 P) :
    ↥(Restricted f v) ↪o Family X :=
  OrderEmbedding.ofMapLEIff (fun r => supported18 e ht (representative18 e ht r)) (by
    intro r t
    rw [OrderIso.le_iff_le]
    obtain ⟨hr,pr⟩ := rep_spec18 e ht r
    obtain ⟨hs,ps⟩ := rep_spec18 e ht t
    have hh := reflected18 e ht pr ps
    rw [inter_eq_self_of_subset_left hr,inter_eq_self_of_subset_left hs] at hh
    exact hh.symm)

theorem lift_spec18 (e : InsertOrder f v) (ht : Size2 P) (r : ↥(Restricted f v)) :
    Pullback f (lift18 e ht r).val r.val :=
  (rep_spec18 e ht r).2

theorem lift_image18 (e : InsertOrder f v) (ht : Size2 P) (a : Set (Atoms X)) :
    supported18 e ht a ∈ range (lift18 e ht) ↔ a ⊆ visible18 f ∧ Clean f v a := by
  constructor
  · rintro ⟨r,hr⟩
    have he := (supported18 e ht).injective (show
        supported18 e ht (representative18 e ht r) = supported18 e ht a from hr)
    rw [← he]
    exact ⟨(rep_spec18 e ht r).1,pull_closed (rep_spec18 e ht r).2⟩
  · rintro ⟨ha,hc⟩
    obtain ⟨R,hR⟩ := closed_pull hc
    let r : ↥(Restricted f v) := ⟨R,(restricted_iff e ht).mpr ⟨a,_,assemble_rule a,hR⟩⟩
    have he : representative18 e ht r = a :=
      (canonical_exists18 e ht r.property).unique (rep_spec18 e ht r) ⟨ha,hR⟩
    exact ⟨r,congrArg (supported18 e ht) he⟩

theorem family_join18 (e : InsertOrder f v) (ht : Size2 P) (s t : Set (Atoms X)) :
    IsLUB {supported18 e ht s,supported18 e ht t} (supported18 e ht (s ∪ t)) := by
  rw [← image_pair,(supported18 e ht).isLUB_image,OrderIso.symm_apply_apply]
  exact isLUB_pair

theorem family_meet18 (e : InsertOrder f v) (ht : Size2 P) (s t : Set (Atoms X)) :
    IsGLB {supported18 e ht s,supported18 e ht t} (supported18 e ht (s ∩ t)) := by
  rw [← image_pair,(supported18 e ht).isGLB_image,OrderIso.symm_apply_apply]
  exact isGLB_pair

theorem lifted_join18 (e : InsertOrder f v) (ht : Size2 P) (r t : ↥(Restricted f v)) :
    ∃ u : ↥(Restricted f v), IsLUB {r,t} u ∧
    IsLUB {lift18 e ht r,lift18 e ht t} (lift18 e ht u) := by
  obtain ⟨hr,pr⟩ := rep_spec18 e ht r
  obtain ⟨hs,ps⟩ := rep_spec18 e ht t
  obtain ⟨u,hu⟩ := (lift_image18 e ht _).mpr
    ⟨union_subset hr hs,clean_union e ht (pull_closed pr) (pull_closed ps)⟩
  have hj : IsLUB {lift18 e ht r,lift18 e ht t} (lift18 e ht u) := by
    rw [hu]
    exact family_join18 e ht _ _
  refine ⟨u,?_,hj⟩
  apply IsLUB.of_image (f := lift18 e ht) (fun {_ _} => (lift18 e ht).le_iff_le)
  rw [image_pair]
  exact hj

theorem lifted_lattice18 (e : InsertOrder f v) (ht : Size2 P) :
    HasLatticeOrder (range (lift18 e ht)) := by
  have h : HasLatticeOrder (Restricted f v) :=
    finite_join_lattice (restricted_bottom e ht) (restricted_sup e ht)
  let F := OrderEmbedding.orderIso (f := lift18 e ht)
  intro x y
  obtain ⟨⟨z,hz⟩,⟨w,hw⟩⟩ := h (F.symm x) (F.symm y)
  refine ⟨⟨F z,?_⟩,⟨F w,?_⟩⟩
  · have hi := (F.isLUB_image (s := {F.symm x,F.symm y}) (x := F z)).mpr
      (by rw [OrderIso.symm_apply_apply]; exact hz)
    rwa [image_pair,OrderIso.apply_symm_apply,OrderIso.apply_symm_apply] at hi
  · have hi := (F.isGLB_image (s := {F.symm x,F.symm y}) (x := F w)).mpr
      (by rw [OrderIso.symm_apply_apply]; exact hw)
    rwa [image_pair,OrderIso.apply_symm_apply,OrderIso.apply_symm_apply] at hi

omit [Finite P] in
theorem clean_trim18 (e : InsertOrder f v) (s : Set (Atoms X)) :
    Clean f v (s ∩ visible18 f) ↔ Clean f v s := by
  constructor
  · rintro hc _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [← trim18 e]
    exact hc _ (mem_range_self x) _ (mem_range_self y)
  · rintro hc _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [trim18 e]
    exact hc _ (mem_range_self x) _ (mem_range_self y)

theorem lifted_counter18 {g : Fork → X} {u : Extra Fork → X} (e : InsertOrder g u) :
    ∃ r t : ↥(Restricted g u), ∃ W : Family X,
      IsGLB {lift18 e fork_nontrivial r,lift18 e fork_nontrivial t} W ∧
      W ∉ range (lift18 e fork_nontrivial) ∧ ¬ClosedOn (range g) W.val ∧
      ∃ s t' : Set (Atoms X),
        (lift18 e fork_nontrivial r).val = assemble s ∧
        (lift18 e fork_nontrivial t).val = assemble t' ∧
        W.val = assemble (s ∩ t') := by
  obtain ⟨a,b,ha,hb,hn⟩ := not_clean_intersection e
  have vis (s : Set (Atoms X)) (h : Clean g u s) :
      supported18 e fork_nontrivial (s ∩ visible18 g) ∈ range (lift18 e fork_nontrivial) :=
    (lift_image18 e fork_nontrivial _).mpr ⟨inter_subset_right,(clean_trim18 e s).mpr h⟩
  obtain ⟨r,hr⟩ := vis a ha
  obtain ⟨t,ht⟩ := vis b hb
  have hn' : ¬Clean g u ((a ∩ visible18 g) ∩ (b ∩ visible18 g)) := by
    rw [← inter_inter_distrib_right,clean_trim18 e]
    exact hn
  refine ⟨r,t,supported18 e fork_nontrivial ((a ∩ visible18 g) ∩ (b ∩ visible18 g)),?_,?_,?_⟩
  · rw [hr,ht]
    exact family_meet18 e fork_nontrivial _ _
  · exact fun h => hn' ((lift_image18 e fork_nontrivial _).mp h).2
  · refine ⟨hn',a ∩ visible18 g,b ∩ visible18 g,?_,?_,rfl⟩
    · rw [hr]; rfl
    · rw [ht]; rfl

-- [REPAIR] SAFE_GENERALIZATION: the restrictions in L648 act on P
-- and the generated operations in L699 act on X. Identify the former
-- with their canonical representatives by an order embedding. It is a
-- right inverse to restriction, preserving binary joins. L609-620 explains
-- why representatives can differ by an atom invisible below the top.
-- In the finite example the ambient meet has intersection support and
-- does not even take old values into the old lattice.
def claim_1 : Prop :=
  (∀ (P X : Type) [CompleteLattice P] [Finite P] [CompleteLattice X],
    Size2 P → ∀ (f : P → X) (v : Extra P → X), InsertOrder f v →
    ∃ i : ↥(Restricted f v) ↪o Family X,
      (∀ r, Pullback f (i r).val r.val) ∧ HasLatticeOrder (range i) ∧
      ∀ r t, ∃ w, IsLUB {r,t} w ∧ IsLUB {i r,i t} (i w)) ∧
  ∃ (P X : Type) (_ : CompleteLattice P) (_ : Finite P) (_ : CompleteLattice X)
    (f : P → X) (v : Extra P → X) (_ : Size2 P) (_ : InsertOrder f v)
    (i : ↥(Restricted f v) ↪o Family X),
    (∀ r, Pullback f (i r).val r.val) ∧ HasLatticeOrder (range i) ∧
    (∀ r t, ∃ w, IsLUB {r,t} w ∧ IsLUB {i r,i t} (i w)) ∧
    ∃ r t, ∃ W : Family X, IsGLB {i r,i t} W ∧ W ∉ range i ∧ ¬ClosedOn (range f) W.val ∧
      ∃ s u : Set (Atoms X), (i r).val = assemble s ∧
        (i t).val = assemble u ∧ W.val = assemble (s ∩ u)

theorem prove_claim_1 : claim_1 := by
  constructor
  · intro P X _ _ _ ht f v e
    exact ⟨lift18 e ht,lift_spec18 e ht,lifted_lattice18 e ht,lifted_join18 e ht⟩
  · let _ := piecesLattice Fork
    have e : InsertOrder (oldPoint (X := Fork)) freshPoint := pieces_order
    exact ⟨Fork,Pieces Fork,inferInstance,inferInstance,inferInstance,oldPoint,freshPoint,
      fork_nontrivial,e,lift18 e fork_nontrivial,lift_spec18 e fork_nontrivial,
      lifted_lattice18 e fork_nontrivial,lifted_join18 e fork_nontrivial,lifted_counter18 e⟩

end Audit.A9811
