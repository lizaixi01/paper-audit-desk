import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9804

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

theorem inf_rule [IsAtomistic L] : AtomicRule (univ : Set (Atoms L)) (· ⊓ ·) := by
  refine ⟨inf_top_eq,top_inf_eq,?_⟩
  intro x y _ _ z
  exact ⟨fun e _ _ p q => (le_inf p q).trans e,fun h => atom_test fun a ha =>
    h a trivial (le_inf_iff.mp ha).1 (le_inf_iff.mp ha).2⟩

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

theorem iso_from_maps {P Q : Type} [PartialOrder P] [PartialOrder Q] (f : P → Q)
    (e : ∀ x y, f x ≤ f y ↔ x ≤ y) (s : Function.Surjective f) :
    Nonempty (P ≃o Q) := by
  have i : Function.Injective f := by
    intro x y h
    exact le_antisymm ((e x y).mp h.le) ((e y x).mp h.ge)
  exact ⟨OrderIso.ofSurjective (⟨⟨f,i⟩,fun {x y} => e x y⟩ : P ↪o Q) s⟩

theorem power_representation {X : Type} [CompleteLattice X] [IsAtomistic X]
    (ht : Size2 X) : Nonempty (Family X ≃o Set (Atoms X)) := by
  let f : Set (Atoms X) → Family X := fun s => ⟨assemble s,
    (generated_rule ht).mpr ⟨s,assemble_rule s⟩⟩
  have e (x y) : f x ≤ f y ↔ x ≤ y := rule_order (assemble_rule x) (assemble_rule y) ht
  have sur : Function.Surjective f := by
    rintro ⟨U,h⟩
    obtain ⟨s,t⟩ := (generated_rule ht).mp h
    exact ⟨s,Subtype.ext ((assemble_rule s).unique t ht)⟩
  exact (iso_from_maps f e sur).map (fun i => i.symm)

variable {B : Type} [BooleanAlgebra B]

variable {X : Type} [CompleteLattice X]
variable {F : Op X}
def CoreBounds (A B : Op L) :=
  NormOn (core L) A ∧ NormOn (core L) B ∧
  (∀ x ∈ core L, ∀ y ∈ core L, A x y ⊔ B x y = x ⊓ y ∧ A x y ⊓ B x y = drastic x y)

def FamilyBounds (A B : Op L) :=
  Generated A ∧ Generated B ∧
  Generated (fun x y : L => x ⊓ y) ∧ Generated (@drastic L _ _) ∧
  A ≤ (· ⊓ ·) ∧ B ≤ (· ⊓ ·) ∧ drastic ≤ A ∧ drastic ≤ B ∧
  (∀ R, Generated R → A ≤ R → B ≤ R → R = (· ⊓ ·)) ∧
  (∀ R, Generated R → R ≤ A → R ≤ B → R = drastic)

def ComplementaryExtensions (s t : Set (Atoms L)) :=
  CoreBounds (basic s) (basic t) ∧ ∃ A B J M : Op L,
    ExtendsBy (basic s) A ∧ ExtendsBy (basic t) B ∧
    ExtendsBy (basic (s ∪ t)) J ∧ ExtendsBy (basic (s ∩ t)) M ∧
    FamilyBounds A B ∧ J = (· ⊓ ·) ∧ M = drastic

theorem core_complements (ht : Size2 L) (d : α ∩ β = ∅) (u : α ∪ β = univ) :
    CoreBounds (basic α) (basic β) := by
  refine ⟨core_basic _,core_basic _,?_⟩
  intro x hx y hy
  by_cases k : x = ⊤ ∨ y = ⊤
  · simp only [basic,drastic,k,ite_true,sup_idem,inf_idem,and_self]
  have a := not_or.mp k
  have de : drastic x y = ⊥ := by simp [drastic,k]
  rw [de]
  rcases hx with rfl | ht' | ax
  · simp only [basic_bot,bot_inf_eq,sup_idem,inf_idem,and_self]
  · exact (a.1 ht').elim
  rcases hy with rfl | ht' | ay
  · simp only [basic_comm _ x ⊥,basic_bot,inf_bot_eq,sup_idem,inf_idem,and_self]
  · exact (a.2 ht').elim
  by_cases eq : x = y
  · subst y
    let p : Atoms L := ⟨x,ax⟩
    have m : p ∈ α ∪ β := u.symm ▸ mem_univ p
    have n : p ∉ α ∩ β := by rw [d];simp
    change basic α p.val p.val ⊔ basic β p.val p.val = p.val ⊓ p.val ∧
      basic α p.val p.val ⊓ basic β p.val p.val = ⊥
    rw [basic_diag ht,basic_diag ht]
    rcases m with h | h
    · simp [h,show p ∉ β from fun g => n ⟨h,g⟩]
    · simp [h,show p ∉ α from fun g => n ⟨g,h⟩]
  simp [basic_eq a.1 a.2,eq,(ax.disjoint_of_ne ay eq).eq_bot]

theorem complements_complete [IsAtomistic X] (h : Size2 X) {s t : Set (Atoms X)}
    (d : s ∩ t = ∅) (u : s ∪ t = univ) : ComplementaryExtensions s t := by
  have ex : ∀ (m : Set (Atoms X)) (W : Op X), AtomicRule m W → ExtendsBy (basic m) W := by
    intro m W r
    rwa [generated_iff_rule h (core_basic _),active_basic h]
  have a := assemble_rule s
  have b := assemble_rule t
  refine ⟨core_complements h d u,_,_,(· ⊓ ·),drastic,ex _ _ a,ex _ _ b,?_,?_,
    ⟨(generated_rule h).mpr ⟨_,a⟩,(generated_rule h).mpr ⟨_,b⟩,
    (generated_rule h).mpr ⟨_,inf_rule⟩,(generated_rule h).mpr ⟨_,drastic_rule⟩,
    (rule_order a inf_rule h).mpr (subset_univ _),
    (rule_order b inf_rule h).mpr (subset_univ _),
    (rule_order drastic_rule a h).mpr (empty_subset _),
    (rule_order drastic_rule b h).mpr (empty_subset _),?_,?_⟩,rfl,rfl⟩
  · rw [u]
    exact ex _ _ inf_rule
  · rw [d]
    exact ex _ _ drastic_rule
  · intro R g l r
    obtain ⟨z,k⟩ := (generated_rule h).mp g
    have m := union_subset ((rule_order a k h).mp l) ((rule_order b k h).mp r)
    rw [u,univ_subset_iff] at m
    subst z
    exact k.unique inf_rule h
  · intro R g l r
    obtain ⟨z,k⟩ := (generated_rule h).mp g
    have m := subset_inter ((rule_order k a h).mp l) ((rule_order k b h).mp r)
    rw [d,subset_empty_iff] at m
    subst z
    exact k.unique drastic_rule h

variable {D : Type} [CompleteLattice D] [IsAtomistic D]

theorem genuine (h : Size2 D) (U : Op D) (g : Generated U) : TriNorm U := by
  obtain ⟨s,hs⟩ := (generated_rule h).mp g
  exact hs.norm

abbrev GeneratedNorms (D : Type) [CompleteLattice D] :=
  {U : Op D // Generated U ∧ TriNorm U}

noncomputable def asNorm (h : Size2 D) : Family D ≃o GeneratedNorms D where
  toFun U := ⟨U.val,U.property,genuine h U.val U.property⟩
  invFun U := ⟨U.val,U.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

-- [REPAIR] IMPLICIT_GUARD: take the completeness asserted at L109 as an
-- explicit premise for the arbitrary joins at L210. It is not deduced
-- from Definition 2.1 alone. The length convention at L158 remains in force.
def claim_1 : Prop :=
  ∀ (D : Type) [CompleteLattice D] [IsAtomistic D],
    Size2 D → Nonempty (GeneratedNorms D ≃o Set (Atoms D))

theorem prove_claim_1 : claim_1 := by
  intro D _ _ h
  obtain ⟨e⟩ := power_representation h
  exact ⟨(asNorm h).symm.trans e⟩

-- [REPAIR] IMPLICIT_GUARD: take the completeness asserted at L109 as an
-- explicit premise for the arbitrary joins at L210. It is not deduced
-- from Definition 2.1 alone. The length convention at L158 remains in force.
def claim_2 : Prop :=
  ∀ (D : Type) [CompleteLattice D] [IsAtomistic D], Size2 D →
    ∀ s t : Set (Atoms D), s ∩ t = ∅ → s ∪ t = univ → ComplementaryExtensions s t

theorem prove_claim_2 : claim_2 :=
  fun _ _ _ h _ _ hd hu => complements_complete h hd hu

-- [REPAIR] IMPLICIT_GUARD: take the completeness asserted at L109 as an
-- explicit premise for the arbitrary joins at L210. It is not deduced
-- from Definition 2.1 alone. The length convention at L158 remains in force.
def claim_3 : Prop :=
  ∀ (D : Type) [CompleteLattice D] [IsAtomistic D],
    Size2 D → Nonempty (Set (Atoms D) ≃ GeneratedNorms D)

theorem supportIso (h : Size2 D) : Nonempty (Set (Atoms D) ≃o GeneratedNorms D) := by
  obtain ⟨e⟩ := power_representation h
  exact ⟨e.symm.trans (asNorm h)⟩

theorem prove_claim_3 : claim_3 := by
  intro D _ _ h
  obtain ⟨e⟩ := supportIso h
  exact ⟨e.toEquiv⟩

theorem actual_norms (h : Size2 D) : Nonempty (Set (Atoms D) ↪ {U : Op D // TriNorm U}) := by
  obtain ⟨e⟩ := supportIso h
  refine ⟨⟨fun s => ⟨(e s).val,(e s).property.2⟩,?_⟩⟩
  intro s t he
  exact e.injective (Subtype.ext (congrArg (fun R : {U : Op D // TriNorm U} => R.val) he))

theorem recover_support (h : Size2 D) (s : Set (Atoms D)) :
    Generated (assemble s) ∧ TriNorm (assemble s) ∧ active (assemble s) = s := by
  refine ⟨(generated_rule h).mpr ⟨s,assemble_rule s⟩,(assemble_rule s).norm,?_⟩
  ext a
  change assemble s a.val a.val = a.val ↔ a ∈ s
  rw [rule_diag (assemble_rule s) h]
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false a.property.ne_bot.symm (by assumption)

theorem sharp_support (h : Size2 D) {s t : Set (Atoms D)} :
    assemble s = assemble t ↔ s = t :=
  ⟨fun e => (recover_support h s).2.2.symm.trans
    ((congrArg active e).trans (recover_support h t).2.2),fun e => congrArg _ e⟩

end Audit.A9804
