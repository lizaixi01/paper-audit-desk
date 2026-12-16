import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4369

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

def claim_3 : Prop := ∀ (P : Type) [PartialOrder P] [BoundedOrder P], ∀ K : Set P,
    ⊤ ∈ K → (∃ b ∈ K, ∀ x ∈ K, b ≤ x) →
    ∀ T : Op P, TriNorm T → (NormOn K T ↔ ClosedOn K T)

theorem norm_restrict {P : Type} [PartialOrder P] [OrderTop P] {T : Op P}
    (t : TriNorm T) (K : Set P) (h : ClosedOn K T) : NormOn K T :=
  ⟨h,fun x _ => t.1 x,fun x _ y _ => t.2.1 x y,
    fun x _ y _ z _ => t.2.2.1 x y z,fun x _ y _ z _ => t.2.2.2 x y z⟩

theorem prove_claim_3 : claim_3 := fun _ _ _ K _ _ _ h =>
  ⟨And.left,norm_restrict h K⟩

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

theorem same_norm {K : Set L} {U T : Op L} (h : NormOn K U)
    (e : Same K T U) (ht : ⊤ ∈ K) : NormOn K T := by
  refine ⟨fun x hx y hy => (e x hx y hy).symm ▸ h.1 x hx y hy,?_,?_,?_,?_⟩
  · intro x hx
    rw [e x hx _ ht,h.2.1 x hx]
  · intro x hx y hy
    rw [e x hx y hy,e y hy x hx,h.2.2.1 x hx y hy]
  · intro x hx y hy z hz t
    rw [e x hx y hy,e x hx z hz]
    exact h.2.2.2.1 x hx y hy z hz t
  · intro x hx y hy z hz
    rw [e x hx y hy,e y hy z hz,e _ (h.1 x hx y hy) z hz,e x hx _ (h.1 y hy z hz)]
    exact h.2.2.2.2 x hx y hy z hz

def claim_1 : Prop := ∀ (L : Type) [Lattice L] [BoundedOrder L] [IsAtomistic L],
    Size2 L → ∀ T : Op L, NormOn (core L) T ↔ ∃ α : Set (Atoms L), Same (core L) T (basic α)

theorem prove_claim_1 : claim_1 := by
  intro L _ _ _ _ T
  exact ⟨fun h => ⟨_,core_classify h⟩,fun ⟨α,e⟩ =>
    same_norm (core_basic α) e (Or.inr (Or.inl rfl))⟩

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

theorem extends_core {T : Op L} (h : NormOn (core L) T) (e : ExtendsBy T U) :
    Same (core L) U T := by
  intro x hx y hy
  have ht : (⊤ : L) ∈ core L := Or.inr (Or.inl rfl)
  apply le_antisymm
  · apply (e x y _).mpr
    intro u hu v hv
    calc
      _ ≤ T u y := h.2.2.2.1 u hu.1 v hv.1 y hy hv.2.2
      _ = T y u := h.2.2.1 u hu.1 y hy
      _ ≤ T y x := h.2.2.2.1 y hy u hu.1 x hx hu.2.2
      _ = _ := h.2.2.1 y hy x hx
  · by_cases a : x = ⊥
    · exact (on_le h ht hx hy).trans (inf_le_left.trans (a.le.trans bot_le))
    by_cases b : y = ⊥
    · exact (on_le h ht hx hy).trans (inf_le_right.trans (b.le.trans bot_le))
    exact (e x y _).mp le_rfl x ⟨hx,a,le_rfl⟩ y ⟨hy,b,le_rfl⟩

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

def claim_2 : Prop := ∀ (L : Type) [Lattice L] [BoundedOrder L] [IsAtomistic L],
    Size2 L → ∀ T : Op L, NormOn (core L) T → ∃ U, ExtendsBy T U ∧ TriNorm U

def claim_4 : Prop := ∀ (L : Type) [Lattice L] [BoundedOrder L] [IsAtomistic L],
    Size2 L → ∀ T U : Op L, NormOn (core L) T → ExtendsBy T U →
    (U = (· ⊓ ·) ↔ ∀ a : Atoms L, T a.val a.val = a.val) ∧
    (U = drastic ↔ ∀ a : Atoms L, T a.val a.val = ⊥)

theorem prove_claim_4 : claim_4 := by
  intro L _ _ _ ht T U h e
  have p := (generated_iff_rule ht h).mp e
  have hc (a : Atoms L) : T a.val a.val = U a.val a.val :=
    (extends_core h e _ (Or.inr (Or.inr a.property)) _ (Or.inr (Or.inr a.property))).symm
  constructor
  · constructor
    · intro t a
      rw [hc,t]
      exact inf_idem _
    intro t
    have w : active T = univ := eq_univ_of_forall t
    rw [w] at p
    exact p.unique inf_rule ht
  constructor
  · intro t a
    rw [hc,t]
    simp [drastic,atom_proper ht a.property]
  intro t
  have w : active T = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact a.property.ne_bot ((show T a.val a.val = a.val from ha).symm.trans (t a))
  rw [w] at p
  exact p.unique drastic_rule ht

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

theorem extension_complete {X : Type} [CompleteLattice X] [IsAtomistic X]
    (ht : Size2 X) (T : Op X) (h : NormOn (core X) T) :
    ExtendsBy T (assemble (active T)) ∧ TriNorm (assemble (active T)) :=
  ⟨(generated_iff_rule ht h).mpr (assemble_rule _),(assemble_rule _).norm⟩

abbrev Family (X : Type) [Lattice X] [BoundedOrder X] := {U : Op X // Generated U}

def belowAtoms (x : L) : Set (Atoms L) := {a | a.val ≤ x}

theorem below_le [IsAtomistic L] (x y : L) : belowAtoms x ⊆ belowAtoms y ↔ x ≤ y :=
  ⟨fun h => atom_test fun _ e => h e,fun e _ t => le_trans t e⟩

noncomputable def mask (b x y : L) : L :=
  if x = ⊤ then y else if y = ⊤ then x else x ⊓ y ⊓ b

theorem mask_rule [IsAtomistic L] (b : L) : AtomicRule (belowAtoms b) (mask b) := by
  refine ⟨fun x => by by_cases hx : x = ⊤ <;> simp [mask,hx],
    fun x => by simp [mask],?_⟩
  intro x y hx hy z
  simp only [mask,ite_eq_right hx,ite_eq_right hy]
  refine ⟨fun e _ hb p q => (le_inf (le_inf p q) hb).trans e,?_⟩
  intro h
  apply atom_test
  intro a ha
  obtain ⟨p,b'⟩ := le_inf_iff.mp ha
  exact h a b' (le_inf_iff.mp p).1 (le_inf_iff.mp p).2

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

theorem atom_choose (a : Atoms B) (b : B) : a.val ≤ b ∨ a.val ≤ bᶜ := by
  rcases a.property.le_iff.mp (show a.val ⊓ b ≤ a.val from inf_le_left) with e|e
  · exact Or.inr (le_compl_iff_disjoint_right.mpr (disjoint_iff_inf_le.mpr e.le))
  · exact Or.inl (e.ge.trans inf_le_right)

theorem rule_realized (ht : Size2 B) {s : Set (Atoms B)} {T : Op B}
    (h : AtomicRule s T) : ∃ b : B, belowAtoms b = s := by
  obtain ⟨p,hp,hp'⟩ := ht
  have pc : pᶜ ≠ ⊤ := fun e => hp.ne' (compl_eq_top.mp e)
  refine ⟨T p p ⊔ T pᶜ pᶜ,?_⟩
  ext a
  constructor
  · intro e
    by_contra ha
    have t (x : B) (hx : x ≠ ⊤) : T x x ≤ a.valᶜ := by
      apply (h.2.2 x x hx hx _).mpr
      intro c hc _ _
      exact (c.property.disjoint_of_ne a.property
        (fun u => ha ((Subtype.ext u : c = a) ▸ hc))).le_compl_right
    have q : a.val ≤ a.valᶜ := le_trans e (sup_le (t p hp'.ne) (t _ pc))
    have eq := disjoint_iff_inf_le.mp (le_compl_iff_disjoint_right.mp q)
    exact a.property.ne_bot (bot_unique (by simpa using eq))
  intro e
  rcases atom_choose a p with r|r
  · exact ((h.keeps e p p).mpr ⟨r,r⟩).trans le_sup_left
  · exact ((h.keeps e _ _).mpr ⟨r,r⟩).trans le_sup_right

def claim_10 : Prop := ∀ (B : Type) [BooleanAlgebra B] [IsAtomistic B],
    Size2 B → Nonempty (Family B ≃o B)

theorem prove_claim_10 : claim_10 := by
  intro B _ _ ht
  let f : B → Family B := fun x => ⟨mask x,(generated_rule ht).mpr ⟨_,mask_rule x⟩⟩
  have e (x y) : f x ≤ f y ↔ x ≤ y :=
    (rule_order (mask_rule x) (mask_rule y) ht).trans (below_le x y)
  have sur : Function.Surjective f := by
    rintro ⟨U,h⟩
    obtain ⟨s,t⟩ := (generated_rule ht).mp h
    obtain ⟨b,rfl⟩ := rule_realized ht t
    exact ⟨b,Subtype.ext ((mask_rule b).unique t ht)⟩
  exact (iso_from_maps f e sur).map (fun i => i.symm)

abbrev IndexPair := Bool × ℕ

def fcAlgebra : BooleanSubalgebra (Set IndexPair) where
  carrier := {s | s.Finite ∨ sᶜ.Finite}
  supClosed' := by
    intro s hs t ht
    change (s ∪ t).Finite ∨ (s ∪ t)ᶜ.Finite
    rw [compl_union]
    rcases hs with a|a
    · rcases ht with b|b
      · exact Or.inl (a.union b)
      · exact Or.inr (b.inter_of_right _)
    · exact Or.inr (a.inter_of_left _)
  infClosed' := by
    intro s hs t ht
    change (s ∩ t).Finite ∨ (s ∩ t)ᶜ.Finite
    rw [compl_inter]
    rcases hs with a|a
    · exact Or.inl (a.inter_of_left _)
    rcases ht with b|b
    · exact Or.inl (b.inter_of_right _)
    · exact Or.inr (a.union b)
  compl_mem' := by
    intro s hs
    change sᶜ.Finite ∨ sᶜᶜ.Finite
    rw [compl_compl]
    exact Or.symm hs
  bot_mem' := Or.inl finite_empty

abbrev FC := ↥fcAlgebra

def pointFC (i : IndexPair) : FC := ⟨{i},Or.inl (finite_singleton _)⟩

theorem point_le (i : IndexPair) (s : FC) : pointFC i ≤ s ↔ i ∈ s.val :=
  singleton_subset_iff

theorem point_atom (i : IndexPair) : IsAtom (pointFC i) := by
  constructor
  · intro h
    have t := (point_le i ⊥).mp h.le
    exact t
  intro x hx
  apply bot_unique
  intro y hy
  obtain rfl : y = i := hx.le hy
  exact (hx.not_ge ((point_le y x).mpr hy)).elim

theorem fc_size : Size2 FC := by
  refine ⟨_,(point_atom (false,0)).bot_lt,lt_top_iff_ne_top.mpr ?_⟩
  intro h
  have t : pointFC (true,0) ≤ pointFC (false,0) := h.ge.trans' le_top
  exact Bool.noConfusion (congrArg Prod.fst ((point_le _ _).mp t : (true,0) = (false,0)))

theorem fc_atoms : IsAtomistic FC := by
  constructor
  intro x
  refine ⟨pointFC '' x.val,⟨?_,?_⟩,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact (point_le _ _).mpr hi
  · intro s hs i hi
    exact (point_le i s).mp (hs (mem_image_of_mem pointFC hi))
  · rintro _ ⟨i,_,rfl⟩
    exact point_atom i

def evenAtoms : Set (Atoms FC) := Set.range fun i : ℕ =>
  (⟨pointFC (false,i),point_atom _⟩ : Atoms FC)

theorem no_rep : ¬∃ b : FC, belowAtoms b = evenAtoms := by
  rintro ⟨b,h⟩
  have t (i : ℕ) : (false,i) ∈ b.val := by
    apply (point_le _ _).mp
    change (⟨pointFC (false,i),point_atom _⟩ : Atoms FC) ∈ belowAtoms b
    rw [h]
    exact ⟨i,rfl⟩
  have u (i : ℕ) : (true,i) ∈ b.valᶜ := by
    intro he
    have e : (⟨pointFC (true,i),point_atom _⟩ : Atoms FC) ∈ belowAtoms b :=
      (point_le _ _).mpr he
    rw [h] at e
    obtain ⟨j,hj⟩ := e
    have hq : pointFC (false,j) ≤ pointFC (true,i) := (congrArg Subtype.val hj).le
    exact Bool.noConfusion (congrArg Prod.fst ((point_le _ _).mp hq : (false,j) = (true,i)))
  have big (a : Bool) : (Set.range fun i : ℕ => (a,i)).Infinite :=
    infinite_range_of_injective (fun _ _ e => congrArg Prod.snd e)
  rcases b.property with hb|hb
  · exact big false (hb.subset (Set.range_subset_iff.mpr t))
  · exact big true (hb.subset (Set.range_subset_iff.mpr u))

def HasJoins (P : Type) [PartialOrder P] := ∀ s : Set P, ∃ b, IsLUB s b

theorem complete_joins (X : Type) [CompleteLattice X] : HasJoins X :=
  fun s => ⟨sSup s,isLUB_sSup s⟩

theorem iso_joins {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (i : P ≃o Q) (h : HasJoins Q) : HasJoins P := by
  intro s
  obtain ⟨q,hq⟩ := h (i '' s)
  exact ⟨i.symm q,i.isLUB_image.mp hq⟩

theorem below_isLUB {s : Set (Atoms B)} {b : B} (h : IsLUB (Subtype.val '' s) b) :
    belowAtoms b = s := by
  ext a
  refine ⟨?_,fun ha => h.1 (mem_image_of_mem _ ha)⟩
  intro e
  by_contra t
  have p : b ≤ a.valᶜ := by
    apply h.2
    rintro _ ⟨c,hc,rfl⟩
    exact (c.property.disjoint_of_ne a.property
      (fun u => t ((Subtype.ext u : c = a) ▸ hc))).le_compl_right
  have d : a.val ≤ a.valᶜ := le_trans e p
  have q := disjoint_iff_inf_le.mp (le_compl_iff_disjoint_right.mp d)
  exact a.property.ne_bot (bot_unique (by simpa using q))

theorem fc_missing : ¬ HasJoins FC := by
  intro h
  obtain ⟨b,e⟩ := h (Subtype.val '' evenAtoms)
  exact no_rep ⟨b,below_isLUB e⟩

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  have : IsAtomistic FC := fc_atoms
  obtain ⟨U,e,_⟩ := h FC fc_size _ (core_basic evenAtoms)
  have a := (generated_iff_rule fc_size (core_basic evenAtoms)).mp e
  rw [active_basic fc_size] at a
  exact no_rep (rule_realized fc_size a)

def claim_9 : Prop := ∀ (L : Type) [Lattice L] [BoundedOrder L] [IsAtomistic L],
    Size2 L → Nonempty (Family L ≃o Set (Atoms L))

theorem refute_claim_9 : ¬claim_9 := by
  intro h
  have : IsAtomistic FC := fc_atoms
  obtain ⟨i⟩ := h FC fc_size
  obtain ⟨j⟩ := prove_claim_10 FC fc_size
  exact fc_missing (iso_joins (j.symm.trans i) (complete_joins _))

def claim_17 : Prop := ∀ (L : Type) [Lattice L] [BoundedOrder L] [IsAtomistic L],
    HasJoins L

theorem refute_claim_17 : ¬claim_17 := by
  intro h
  have : IsAtomistic FC := fc_atoms
  exact fc_missing (h FC)

variable {X : Type} [CompleteLattice X]

def PrintedIndependent (S : Set X) := ∀ a : X, a ⊓ sSup (S \ {a}) = ⊥

def MaxAtoms (x : X) (S : Set X) :=
  S ⊆ {a | IsAtom a ∧ a ≤ x} ∧ PrintedIndependent S ∧
  ∀ R : Set X, S ⊆ R → R ⊆ {a | IsAtom a ∧ a ≤ x} → PrintedIndependent R → R ⊆ S

theorem empty_max (ht : Size2 X) (x : X) : MaxAtoms x ∅ := by
  refine ⟨empty_subset _,fun a => by simp,?_⟩
  intro R _ h g a ha
  obtain ⟨u,_⟩ := h ha
  have p := g ⊤
  rw [top_inf_eq] at p
  have t : a ∈ R \ {(⊤ : X)} := ⟨ha,atom_proper ht u⟩
  exact (u.ne_bot (bot_unique ((le_sSup t).trans_eq p))).elim

def claim_5 : Prop := ∀ (X : Type) [CompleteLattice X] [IsAtomistic X],
    Size2 X → ∀ T U : Op X, NormOn (core X) T → ExtendsBy T U →
      ∀ x : X, (U x x = x ∧ x ≠ ⊥ ∧ x ≠ ⊤) ↔
        ∃ S : Set X, MaxAtoms x S ∧ ∀ a ∈ S, T a a = a

theorem bool_size : Size2 (Set Bool) :=
  ⟨{false},Set.empty_ssubset.mpr (singleton_nonempty _),
    Set.ssubset_univ_iff.mpr fun e => by
      have : true ∈ ({false} : Set Bool) := by rw [e]; trivial
      simp at this⟩

theorem refute_claim_5 : ¬ claim_5 := by
  intro h
  obtain ⟨x,hx,hy⟩ := bool_size
  have b : ExtendsBy (basic ∅) (drastic : Op (Set Bool)) := by
    rw [generated_iff_rule bool_size (core_basic _),active_basic bool_size]
    exact drastic_rule
  have e := ((h _ bool_size _ _ (core_basic _) b x).mpr
    ⟨∅,empty_max bool_size x,fun _ ht => ht.elim⟩).1
  rw [drastic,ite_eq_right (by exact fun z => hy.ne (z.elim id id))] at e
  exact hx.ne e

def LeftJoin (T : Op X) := ∀ (a : X) (S : Set X), T a (sSup S) = sSup (T a '' S)

def LeftSemi (T : Op X) := ∀ (a : X) (S : Set X), sSup S ≠ ⊤ →
    T a (sSup S) = sSup (T a '' S)

def Vanishes (T : Op X) := ∀ (S : Set X), sSup S ≠ ⊤ → ∀ a : Atoms X,
    a.val ≤ sSup S → (∀ x ∈ S, ¬a.val ≤ x) → T a.val a.val = ⊥

theorem norm_bottom (h : TriNorm U) (x) : U x ⊥ = ⊥ :=
  bot_unique ((norm_le h _ _).trans inf_le_right)

theorem norm_core (h : TriNorm U) : NormOn (core L) U := by
  apply norm_restrict h
  intro x hx y hy
  by_cases ht : x = ⊤
  · rw [ht,h.2.1,h.1]; exact hy
  rcases hx with rfl|rfl|a
  · rw [h.2.1,norm_bottom h]
    exact Or.inl rfl
  · exact (ht rfl).elim
  rcases a.le_iff.mp ((norm_le h x y).trans inf_le_left) with e|e
  · exact Or.inl e
  · exact Or.inr (Or.inr (e.symm ▸ a))

theorem miss_zero (h : TriNorm U) (a : Atoms L) {x} (e : ¬ a.val ≤ x) :
    U a.val x = ⊥ := by
  have p := norm_le h a.val x
  exact (a.property.le_iff.mp (p.trans inf_le_left)).resolve_right
    (fun eq => e (eq.ge.trans (p.trans inf_le_right)))

variable {F : Op X}

theorem semi_vanish (h : TriNorm F) (c : LeftSemi F) : Vanishes F := by
  intro S ht a ha hn
  apply bot_unique
  apply (h.2.2.1 _ _ _ ha).trans
  rw [c _ S ht]
  apply sSup_le
  rintro _ ⟨x,hx,rfl⟩
  exact (miss_zero h a (hn x hx)).le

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

theorem rule_semi {T : Op X} (r : AtomicRule (active T) F)
    (v : Vanishes T) : LeftSemi F := by
  intro x S hs
  apply le_antisymm
  · by_cases hx : x = ⊤
    · subst x
      rw [r.2.1]
      apply sSup_le
      intro y hy
      exact (r.2.1 y).ge.trans (le_sSup (mem_image_of_mem _ hy))
    apply (r.2.2 x _ hx hs _).mpr
    intro a ha p q
    have h : ∃ y ∈ S, a.val ≤ y := by
      by_contra! g
      exact a.property.ne_bot ((show T a.val a.val = a.val from ha).symm.trans (v S hs a q g))
    obtain ⟨y,hy,l⟩ := h
    exact ((r.keeps ha _ _).mpr ⟨p,l⟩).trans (le_sSup (mem_image_of_mem _ hy))
  · apply sSup_le
    rintro _ ⟨y,hy,rfl⟩
    exact r.norm.2.2.1 _ _ _ (le_sSup hy)

def claim_6 : Prop := ∀ (X : Type) [CompleteLattice X] [IsAtomistic X],
    Size2 X → ∀ F : Op X, TriNorm F ∧ LeftSemi F ↔
      ∃ T, NormOn (core X) T ∧ ExtendsBy T F ∧ Vanishes T

theorem prove_claim_6 : claim_6 := by
  intro X _ _ ht F
  constructor
  · rintro ⟨h,c⟩
    exact ⟨F,norm_core h,(generated_iff_rule ht (norm_core h)).mpr (semi_rule h c),semi_vanish h c⟩
  rintro ⟨T,t,e,v⟩
  have r := (generated_iff_rule ht t).mp e
  exact ⟨r.norm,rule_semi r v⟩

def claim_7 : Prop := ∀ (X : Type) [CompleteBooleanAlgebra X] [IsAtomistic X],
    Size2 X → ∀ F : Op X, TriNorm F → (LeftSemi F ↔ Generated F)

theorem prove_claim_7 : claim_7 := by
  intro X _ _ ht F h
  constructor
  · intro c
    exact (generated_rule ht).mpr ⟨_,semi_rule h c⟩
  rintro ⟨T,t,e⟩
  apply rule_semi ((generated_iff_rule ht t).mp e)
  intro S _ a ha g
  have p : sSup S ≤ a.valᶜ := by
    apply sSup_le
    intro x hx
    have b := (atom_choose a x).resolve_left (g x hx)
    exact (le_compl_iff_disjoint_right.mp b).le_compl_left
  have q := disjoint_iff_inf_le.mp (le_compl_iff_disjoint_right.mp (ha.trans p))
  exact (a.property.ne_bot (bot_unique (by simpa using q))).elim

theorem preserves_forces_inf [IsAtomistic X] (ht : Size2 X)
    (h : TriNorm F) (c : LeftJoin F) : F = (· ⊓ ·) := by
  have r := semi_rule h (fun x s _ => c x s)
  have all : active F = univ := by
    apply eq_univ_of_forall
    intro a
    change F a.val a.val = a.val
    have t := c a.val {x | IsAtom x}
    rw [sSup_atoms_eq_top,h.1] at t
    apply le_antisymm ((norm_le h _ _).trans inf_le_left)
    exact t.le.trans (sSup_le (by
      rintro _ ⟨x,hx,rfl⟩
      by_cases hx' : a.val ≤ x
      · rw [(show IsAtom x from hx).le_iff_eq a.property.ne_bot |>.mp hx']
      · rw [miss_zero h a hx']; exact bot_le))
  rw [all] at r
  exact r.unique inf_rule ht

theorem inf_to_power [IsAtomistic X] (c : LeftJoin (fun x y : X => x ⊓ y)) :
    Nonempty (X ≃o Set (Atoms X)) := by
  apply iso_from_maps belowAtoms below_le
  intro s
  refine ⟨sSup (Subtype.val '' s),?_⟩
  ext a
  refine ⟨?_,fun h => le_sSup (mem_image_of_mem _ h)⟩
  intro ha
  by_contra he
  have e := c a.val (Subtype.val '' s)
  change a.val ⊓ sSup _ = _ at e
  rw [inf_eq_left.mpr ha] at e
  apply a.property.ne_bot
  rw [e]
  apply bot_unique
  apply sSup_le
  rintro _ ⟨x,⟨b,hb,rfl⟩,rfl⟩
  exact (a.property.inf_eq_bot_of_ne b.property (fun q => he (by
    rw [show a = b from Subtype.ext q]; exact hb))).le

theorem power_to_inf (i : X ≃o Set (Atoms X)) :
    LeftJoin (fun x y : X => x ⊓ y) := by
  intro x S
  apply i.injective
  change i (x ⊓ sSup S) = _
  rw [i.map_inf,i.map_sSup,i.map_sSup,← sSup_image,← sSup_image,
    Set.sSup_eq_sUnion,Set.sSup_eq_sUnion]
  ext a
  simp only [Set.mem_inter_iff,Set.mem_sUnion,Set.mem_image]
  constructor
  · rintro ⟨hx,_,⟨y,hy,rfl⟩,ha⟩
    refine ⟨_,⟨_,⟨y,hy,rfl⟩,rfl⟩,?_⟩
    simpa only [i.map_inf,Set.mem_inter_iff] using And.intro hx ha
  · rintro ⟨_,⟨_,⟨y,hy,rfl⟩,rfl⟩,ha⟩
    rw [i.map_inf] at ha
    exact ⟨ha.1,_,⟨y,hy,rfl⟩,ha.2⟩

def claim_8 : Prop := ∀ (X : Type) [CompleteLattice X] [IsAtomistic X],
    Size2 X → ∀ F : Op X, TriNorm F →
      (LeftJoin F ↔ Nonempty (X ≃o Set (Atoms X)) ∧ F = (· ⊓ ·))

theorem prove_claim_8 : claim_8 := by
  intro X _ _ ht F h
  constructor
  · intro c
    have e := preserves_forces_inf ht h c
    exact ⟨inf_to_power (e ▸ c),e⟩
  rintro ⟨⟨i⟩,rfl⟩
  exact power_to_inf i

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

theorem InsertOrder.finite [Finite L] (e : InsertOrder i w) : Finite X := by
  apply Finite.of_surjective (Sum.elim i w)
  intro y
  rcases e.exhaustive y with ⟨x,rfl⟩ | ⟨q,rfl⟩
  · exact ⟨.inl x,rfl⟩
  · exact ⟨.inr q,rfl⟩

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

def claim_11 : Prop := ∀ (P : Type) [CompleteLattice P] [Finite P],
    (∃ (Y : Type) (_ : CompleteLattice Y) (f : P → Y) (v : Extra P → Y), InsertOrder f v) ∧
    ∀ (Y : Type) [CompleteLattice Y] (f : P → Y) (v : Extra P → Y), InsertOrder f v →
    Finite Y ∧ IsAtomistic Y ∧ f ⊥ = ⊥ ∧ f ⊤ = ⊤ ∧
    (∀ x y, f (x ⊓ y) = f x ⊓ f y) ∧ (∀ x y, f (x ⊔ y) = f x ⊔ f y) ∧
    (∀ x y, x ⋖ y → f x ⋖ f y) ∧ (∀ p, ⊥ ⋖ v p ∧ v p ⋖ f p.val) ∧
    ∀ y, IsAtom y ↔ (∃ x, IsAtom x ∧ f x = y) ∨ ∃ p, v p = y

theorem prove_claim_11 : claim_11 := by
  intro P _ _
  constructor
  · exact ⟨Pieces P,piecesLattice P,oldPoint,freshPoint,pieces_order⟩
  intro Y _ f v e
  refine ⟨e.finite,e.atomistic,e.bot_eq,e.top_eq,e.inf_eq,e.sup_eq,fun _ _ => e.cover,
    fun p => ⟨(e.new_atom p).bot_covBy,e.new_cover p⟩,?_⟩
  intro y
  constructor
  · intro hy
    rcases e.exhaustive y with ⟨x,rfl⟩ | h
    · exact .inl ⟨x,(e.old_atom x).mp hy,rfl⟩
    exact .inr h
  · rintro (⟨x,hx,rfl⟩ | ⟨p,rfl⟩)
    · exact (e.old_atom x).mpr hx
    · exact e.new_atom p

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

def claim_12 : Prop := ∀ (L X : Type) [CompleteLattice L] [Finite L] [CompleteLattice X],
    Size2 L → ∀ (i : L → X) (w : Extra L → X), InsertOrder i w →
    ∀ T F : Op X, NormOn (core X) T → ExtendsBy T F →
      (NormOn (range i) F ↔ ConditionC i w T)

theorem prove_claim_12 : claim_12 := by
  intro L X _ _ _ ht i w e T F t h
  let _ := e.atomistic
  have r := (generated_iff_rule (e.size ht) t).mp h
  exact Iff.trans ⟨And.left,norm_restrict r.norm _⟩ (restrict_condition e t r)

def claim_13 : Prop := ∀ (L X : Type) [CompleteLattice L] [Finite L] [CompleteLattice X],
    Size2 L → ∀ (i : L → X) (w : Extra L → X) (e : InsertOrder i w),
    ∀ p : Extra L, p.val = ⊤ → ∀ α β : Set (Atoms X), α ⊆ β →
    β \ α = {⟨w p,e.new_atom p⟩} → ConditionC i w (basic α) →
    ∀ F G : Op X, ExtendsBy (basic α) F → ExtendsBy (basic β) G →
    Same (range i) F G ∧ NormOn (range i) F ∧ NormOn (range i) G

theorem prove_claim_13 : claim_13 := by
  intro L X _ _ _ ht i w e p hp α β sub hd c F G hf hg
  let _ := e.atomistic
  have h := e.size ht
  have r := (generated_iff_rule h (core_basic α)).mp hf
  have t := (generated_iff_rule h (core_basic β)).mp hg
  rw [active_basic h] at r t
  have no : NormOn (range i) F :=
    (prove_claim_12 L X ht i w e _ _ (core_basic α) hf).mpr c
  have eq : Same (range i) F G := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    by_cases hx : i x = ⊤
    · rw [hx,r.2.1,t.2.1]
    by_cases hy : i y = ⊤
    · rw [hy,r.1,t.1]
    refine le_antisymm (((rule_order r t h).mpr sub) _ _)
      ((t.2.2 _ _ hx hy _).mpr ?_)
    intro a ha ax ay
    by_cases aα : a ∈ α
    · exact (r.keeps aα _ _).mpr ⟨ax,ay⟩
    have mem : a ∈ β \ α := ⟨ha,aα⟩
    rw [hd,mem_singleton_iff] at mem
    rw [mem] at ax
    have ex := (e.small_le p x).mp ax
    rw [hp] at ex
    exact (hx ((congrArg i (eq_top_iff.mpr ex)).trans e.top_eq)).elim
  refine ⟨eq,no,norm_restrict t.norm _ ?_⟩
  intro x hx y hy
  rw [← eq x hx y hy]
  exact no.1 x hx y hy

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

def claim_14 : Prop := ∀ (P X : Type) [CompleteLattice P] [Finite P] [CompleteLattice X],
    ∀ (f : P → X) (v : Extra P → X), InsertOrder f v →
    ∀ (F : Op X) (R : Op P), TriNorm F → LeftSemi F → Pullback f F R → TriNorm R → LeftSemi R

theorem prove_claim_14 : claim_14 := fun _ _ _ _ _ _ _ e _ _ _ c h _ => e.semi_pull c h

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

def claim_15 : Prop := ∀ (P X : Type) [CompleteLattice P] [Finite P] [CompleteLattice X],
    ∀ (f : P → X) (v : Extra P → X), InsertOrder f v → SupIrred (⊤ : P) →
    ∀ (F : Op X) (R : Op P), TriNorm F → LeftSemi F → Pullback f F R → TriNorm R → LeftJoin R

theorem prove_claim_15 : claim_15 := fun _ _ _ _ _ _ _ e j _ _ _ c h t =>
  semi_continuous j t (e.semi_pull c h)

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

def claim_16 : Prop := ∀ (P X : Type) [CompleteLattice P] [Finite P] [CompleteLattice X],
    Size2 P → ∀ (f : P → X) (v : Extra P → X), InsertOrder f v →
    HasLatticeOrder (Restricted f v) ∧ (∀ R ∈ Restricted f v, TriNorm R) ∧
    ∀ R ∈ Restricted f v, ∀ S ∈ Restricted f v, R ⊔ S ∈ Restricted f v

theorem prove_claim_16 : claim_16 := by
  intro P X _ _ _ ht f v e
  exact ⟨finite_join_lattice (restricted_bottom e ht) (restricted_sup e ht),
      fun _ => restricted_norm e ht, fun _ h _ g => restricted_sup e ht h g⟩

abbrev CPt := CofiniteTopology ℕ
abbrev ClosedN := TopologicalSpace.Closeds CPt

def oneClosed (a : CPt) : ClosedN := ⟨{a},isClosed_singleton⟩

theorem oneClosed_le (a : CPt) (s : ClosedN) : oneClosed a ≤ s ↔ a ∈ s :=
  singleton_subset_iff

theorem oneClosed_atom (a : CPt) : IsAtom (oneClosed a) := by
  constructor
  · intro h
    have m := (oneClosed_le _ _).mp h.le
    exact (show a ∉ (∅ : Set CPt) from notMem_empty _) m
  · intro y h
    apply le_bot_iff.mp
    intro b hb
    have eq : b = a := h.le hb
    subst b
    exact (h.not_ge ((oneClosed_le _ _).mpr hb)).elim

theorem closedN_atoms : IsAtomistic ClosedN := by
  constructor
  intro y
  refine ⟨oneClosed '' (y : Set CPt),⟨?_,?_⟩,?_⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact (oneClosed_le _ _).mpr ha
  · intro b hb a ha
    exact (oneClosed_le a b).mp (hb (mem_image_of_mem oneClosed ha))
  · rintro _ ⟨a,_,rfl⟩
    exact oneClosed_atom a

theorem closedN_not_compact (a : CPt) : ¬ IsCompactElement (oneClosed a) := by
  let D := {s : ClosedN | a ∉ s}
  have ne : D.Nonempty := ⟨⊥,notMem_empty _⟩
  have dir : DirectedOn (· ≤ ·) D := by
    intro x hx y hy
    exact ⟨x ⊔ y,fun h => Or.elim h hx hy,le_sup_left,le_sup_right⟩
  have htop : IsLUB D ⊤ := by
    refine ⟨fun _ _ => le_top,?_⟩
    intro y hy
    rcases CofiniteTopology.isClosed_iff.mp y.isClosed with e | e
    · exact (TopologicalSpace.Closeds.ext
        (e.trans TopologicalSpace.Closeds.coe_top.symm)).ge
    apply ((finite_singleton a).infinite_compl.mono (t := (y : Set CPt)) ?_ e).elim
    intro b hb
    exact (oneClosed_le b y).mp (hy (show oneClosed b ∈ D from
      fun h => hb (show b = a from Eq.symm (mem_singleton_iff.mp h))))
  intro h
  obtain ⟨s,hs,le⟩ := h D ⊤ ne dir htop le_top
  exact hs ((oneClosed_le _ _).mp le)

def claim_18 : Prop := ∀ (X : Type) [CompleteLattice X] [IsAtomistic X],
    ∀ a : X, IsAtom a → IsCompactElement a

theorem refute_claim_18 : ¬claim_18 := by
  intro h
  let _ := closedN_atoms
  exact closedN_not_compact (CofiniteTopology.of 0) (h ClosedN _ (oneClosed_atom _))

def claim_19 : Prop := ∀ (X : Type) [CompleteLattice X] [IsAtomistic X],
    IsCompactlyGenerated X

theorem refute_claim_19 : ¬claim_19 := by
  intro h
  apply refute_claim_18
  intro X _ _ a ha
  let _ := h X
  exact ha.isCompactElement

def Singly (x : X) := ∀ a : X, x ≠ a → x = ⊥ ∨ a = ⊥

theorem printed_iff (S : Set X) : PrintedIndependent S ↔ ∀ x ∈ S, Singly x := by
  constructor
  · intro h x hx a ha
    by_cases b : x = ⊥
    · exact .inl b
    have top : x = ⊤ := by
      by_contra g
      have le : x ≤ sSup (S \ {⊤}) := le_sSup ⟨hx,g⟩
      have e := h ⊤
      rw [top_inf_eq] at e
      exact b (le_bot_iff.mp (le.trans_eq e))
    have le : x ≤ sSup (S \ {a}) := le_sSup ⟨hx,ha⟩
    rw [top,top_le_iff] at le
    have e := h a
    rw [le,inf_top_eq] at e
    exact .inr e
  · intro h a
    by_cases b : a = ⊥
    · simp [b]
    have q : sSup (S \ {a}) ≤ ⊥ := by
      apply sSup_le
      intro x hx
      exact ((h x hx.1 a hx.2).resolve_right b).le
    rw [le_bot_iff.mp q,inf_bot_eq]

def claim_20 : Prop := ∀ (X : Type) [CompleteLattice X] [IsCompactlyGenerated X],
    ∀ S : Set X, PrintedIndependent S ↔
      ∀ R : Set X, R ⊆ S → R.Finite → PrintedIndependent R

theorem prove_claim_20 : claim_20 := by
  intro X _ _ S
  constructor
  · intro h R r _
    exact (printed_iff _).mpr fun x hx => (printed_iff _).mp h x (r hx)
  · intro h
    apply (printed_iff _).mpr
    intro x hx
    exact (printed_iff _).mp (h _ (singleton_subset_iff.mpr hx)
      (finite_singleton _)) x (mem_singleton _)

def claim_21 : Prop := ∀ (X : Type) [CompleteLattice X] [IsCompactlyGenerated X],
    ∀ A B : Set X, B ⊆ A → PrintedIndependent B →
      ∃ M, B ⊆ M ∧ M ⊆ A ∧ PrintedIndependent M ∧
        ∀ R, M ⊆ R → R ⊆ A → PrintedIndependent R → R ⊆ M

theorem prove_claim_21 : claim_21 := by
  intro X _ _ A B sub h
  refine ⟨{x ∈ A | Singly x},fun x hx => ⟨sub hx,(printed_iff _).mp h x hx⟩,
    fun _ hx => hx.1,(printed_iff _).mpr fun _ hx => hx.2,?_⟩
  exact fun _ _ g a x hx => ⟨g hx,(printed_iff _).mp a x hx⟩

def claim_22 : Prop := ∀ (X : Type) [CompleteLattice X] [IsAtomistic X],
    ∀ (x : X) (S : Set X), MaxAtoms x S → sSup S = x

theorem refute_claim_22 : ¬claim_22 := by
  intro h
  obtain ⟨x,hx,_⟩ := bool_size
  exact hx.ne (sSup_empty.symm.trans (h _ _ _ (empty_max bool_size x)))

theorem drastic_semi : LeftSemi (drastic : Op X) := by
  intro a s hs
  by_cases b : a = ⊤
  · subst a
    have h : drastic (⊤ : X) = id := funext drastic_rule.2.1
    rw [h,image_id]; rfl
  have h : ∀ x ∈ s, x ≠ ⊤ := fun _ hx e => hs (top_le_iff.mp (e.ge.trans (le_sSup hx)))
  simp only [drastic,b,false_or,hs,ite_false]
  symm
  apply le_bot_iff.mp
  apply sSup_le
  rintro _ ⟨x,hx,rfl⟩
  simp [drastic,b,h _ hx]

def claim_23 : Prop := ∀ (L : Type) [Lattice L] [BoundedOrder L],
    TriNorm (drastic : Op L) ∧ TriNorm ((· ⊓ ·) : Op L) ∧
    ∀ T : Op L, TriNorm T → drastic ≤ T ∧ T ≤ (· ⊓ ·)

theorem prove_claim_23 : claim_23 := by
  intro L _ _
  refine ⟨drastic_rule.norm,⟨inf_top_eq,inf_comm,fun _ _ _ => inf_le_inf_left _,
    inf_assoc⟩,?_⟩
  intro T t
  refine ⟨?_,norm_le t⟩
  intro x y
  unfold drastic
  split
  next h =>
    rcases h with rfl | rfl
    · rw [top_inf_eq,t.2.1,t.1]
    · rw [inf_top_eq,t.1]
  exact bot_le

def claim_24 : Prop := ∀ (L : Type) [Lattice L] [BoundedOrder L] [IsAtomistic L],
    Size2 L → ∀ T U : Op L, NormOn (core L) T → ExtendsBy T U → Same (core L) U T

theorem prove_claim_24 : claim_24 := fun _ _ _ _ _ _ _ => extends_core

def claim_25 : Prop := ∀ (L : Type) [Lattice L] [BoundedOrder L] [IsAtomistic L],
    Size2 L → Generated (drastic : Op L) ∧ Generated ((· ⊓ ·) : Op L) ∧
      ∀ T : Op L, Generated T → drastic ≤ T ∧ T ≤ (· ⊓ ·)

theorem prove_claim_25 : claim_25 := by
  intro L _ _ _ ht
  refine ⟨(generated_rule ht).mpr ⟨_,drastic_rule⟩,(generated_rule ht).mpr ⟨_,inf_rule⟩,?_⟩
  intro T g
  obtain ⟨_,r⟩ := (generated_rule ht).mp g
  exact (prove_claim_23 L).2.2 T r.norm

def BooleanLaws (Y : Type) [Lattice Y] [BoundedOrder Y] :=
  (∀ a b c : Y, a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c) ∧ ∀ x : Y, ∃ y, IsCompl x y

def claim_26 : Prop := ∀ (X : Type) [CompleteLattice X] [IsAtomistic X],
    Size2 X → ¬BooleanLaws X → ¬∃ T : Op X, TriNorm T ∧ LeftJoin T

theorem prove_claim_26 : claim_26 := by
  rintro X _ _ ht nb ⟨T,t,c⟩
  obtain ⟨⟨g⟩,_⟩ := (prove_claim_8 X ht T t).mp c
  apply nb
  constructor
  · intro x y z
    apply g.injective
    simp only [g.map_inf,g.map_sup,inf_sup_left]
  · intro x
    exact ⟨g.symm (g x)ᶜ,g.isCompl_iff.mpr (by rw [g.apply_symm_apply];exact isCompl_compl)⟩

def CoreBounds (A B : Op L) :=
  NormOn (core L) A ∧ NormOn (core L) B ∧
  (∀ x ∈ core L, ∀ y ∈ core L, A x y ⊔ B x y = x ⊓ y ∧ A x y ⊓ B x y = drastic x y)

def FamilyBounds (A B : Op L) :=
  Generated A ∧ Generated B ∧
  (∀ R, Generated R → A ≤ R → B ≤ R → R = (· ⊓ ·)) ∧
  (∀ R, Generated R → R ≤ A → R ≤ B → R = drastic)

def ComplementaryExtensions (s t : Set (Atoms L)) :=
  CoreBounds (basic s) (basic t) ∧ ∃ A B J M : Op L,
    ExtendsBy (basic s) A ∧ ExtendsBy (basic t) B ∧
    ExtendsBy (basic (s ∪ t)) J ∧ ExtendsBy (basic (s ∩ t)) M ∧
    FamilyBounds A B ∧ J = (· ⊓ ·) ∧ M = drastic

def claim_27 : Prop := ∀ (L : Type) [Lattice L] [BoundedOrder L] [IsAtomistic L],
    Size2 L → ∀ s t : Set (Atoms L), s ∩ t = ∅ → s ∪ t = univ → ComplementaryExtensions s t

theorem refute_claim_27 : ¬claim_27 := by
  intro h
  let _ := fc_atoms
  obtain ⟨_,A,_,_,_,hx,_,_,_,_,_,_⟩ :=
    h FC fc_size evenAtoms evenAtomsᶜ (inter_compl_self _) (union_compl_self _)
  have r := (generated_iff_rule fc_size (core_basic evenAtoms)).mp hx
  rw [active_basic fc_size] at r
  exact no_rep (rule_realized fc_size r)

def claim_28 : Prop := ∀ (P X : Type) [CompleteLattice P] [Finite P] [CompleteLattice X],
    Size2 P → ∀ (f : P → X) (v : Extra P → X), InsertOrder f v →
    ∃ T, NormOn (core X) T ∧ ConditionC f v T

theorem prove_claim_28 : claim_28 := by
  intro P X _ _ _ ht f v e
  obtain ⟨T,_,t,_,hc,_⟩ := (restricted_bottom e ht).1
  exact ⟨T,t,hc⟩

def claim_29 : Prop := ∀ (P : Type) [CompleteLattice P] [Finite P],
    SupIrred (⊤ : P) → TriNorm (drastic : Op P) ∧ LeftJoin (drastic : Op P)

theorem prove_claim_29 : claim_29 :=
  fun _ _ _ j => ⟨drastic_rule.norm,semi_continuous j drastic_rule.norm drastic_semi⟩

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
    ⟨(generated_rule h).mpr ⟨_,a⟩,(generated_rule h).mpr ⟨_,b⟩,?_,?_⟩,rfl,rfl⟩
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

def claim_30 : Prop :=
    (∀ (P X : Type) [CompleteLattice P] [Finite P] [CompleteLattice X],
      Size2 P → ∀ (f : P → X) (v : Extra P → X), InsertOrder f v →
      ∀ s t : Set (Atoms X), Clean f v s → Clean f v t → Clean f v (s ∪ t)) ∧
    ∃ (P X : Type) (_ : CompleteLattice P) (_ : Finite P) (_ : CompleteLattice X)
      (f : P → X) (v : Extra P → X), Size2 P ∧ InsertOrder f v ∧
      ∃ s t : Set (Atoms X), Clean f v s ∧ Clean f v t ∧ ¬Clean f v (s ∩ t)

theorem prove_claim_30 : claim_30 := by
  refine ⟨fun _ _ _ _ _ ht _ _ e _ _ => clean_union e ht,?_⟩
  obtain ⟨X,hX,g,u,e⟩ := (prove_claim_11 Fork).1
  exact ⟨Fork,X,inferInstance,inferInstance,hX,g,u,fork_nontrivial,e,not_clean_intersection e⟩

theorem fc_countable : Countable FC := by
  have h := countable_range (fun s : Finset IndexPair => (s : Set IndexPair))
  have k := countable_range (fun s : Finset IndexPair => (s : Set IndexPair)ᶜ)
  apply countable_coe_iff.mpr
  apply (h.union k).mono
  intro s hs
  rcases hs with hs | hs
  · exact Or.inl ⟨hs.toFinset,hs.coe_toFinset⟩
  · exact Or.inr ⟨hs.toFinset,by simp only [hs.coe_toFinset,compl_compl]⟩

def pointEmbedding : ℕ ↪ Atoms FC where
  toFun n := ⟨pointFC (false,n),point_atom _⟩
  inj' := by
    intro n m h
    have eq : ({(false,n)} : Set IndexPair) = {(false,m)} :=
      congrArg (fun x : Atoms FC => x.val.val) h
    simpa using eq

def claim_31 : Prop := ∀ (L : Type) [Lattice L] [BoundedOrder L] [IsAtomistic L],
    Size2 L → Nonempty (Set (Atoms L) ↪ Family L)

theorem refute_claim_31 : ¬claim_31 := by
  intro h
  let _ := fc_atoms
  let _ := fc_countable
  obtain ⟨j⟩ := h FC fc_size
  obtain ⟨k⟩ := prove_claim_10 FC fc_size
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat FC
  exact Function.cantor_injective _
    (hf.comp (k.injective.comp (j.injective.comp pointEmbedding.image.injective)))

def claim_32 : Prop := ∀ (X : Type) [CompleteBooleanAlgebra X] [IsAtomistic X],
    Size2 X → Nonempty ({T : Op X // TriNorm T ∧ LeftSemi T} ≃ Set (Atoms X))

theorem prove_claim_32 : claim_32 := by
  intro X _ _ ht
  have h : ∀ T : Op X, (TriNorm T ∧ LeftSemi T) ↔ Generated T := by
    intro T
    constructor
    · exact fun ⟨t,c⟩ => (prove_claim_7 X ht _ t).mp c
    intro g
    obtain ⟨_,r⟩ := (generated_rule ht).mp g
    exact ⟨r.norm,(prove_claim_7 X ht _ r.norm).mpr g⟩
  obtain ⟨e⟩ := power_representation ht
  exact ⟨(Equiv.subtypeEquivRight h).trans e.toEquiv⟩

abbrev Row7 := Fin 7
abbrev Row5 := Fin 5

def figLE (x y : Row7) : Bool :=
  x == 0 || x == y || y == 6 || ((x == 1 || x == 2) && y == 4) ||
    ((x == 1 || x == 3) && y == 5)

def figCore (x : Row7) : Bool := x != 4 && x != 5

def figOld (x : Row7) : Bool := x != 2 && x != 3

def coreIndex : Row5 → Row7 := ![0,1,2,3,6]

def oldIndex : Row5 → Row7 := ![0,1,4,5,6]

def tableOne : Row5 → Row5 → Row5 :=
  ![![0,0,0,0,0],![0,1,0,0,1],![0,0,2,0,2],![0,0,0,0,3],![0,1,2,3,4]]

def tableTwo : Row7 → Row7 → Row7 :=
  ![![0,0,0,0,0,0,0],![0,1,0,0,1,1,1],![0,0,2,0,2,0,2],![0,0,0,0,0,0,3],
    ![0,1,2,0,4,1,4],![0,1,0,0,1,1,5],![0,1,2,3,4,5,6]]

def tableThree : Row5 → Row5 → Row5 :=
  ![![0,0,0,0,0],![0,1,1,1,1],![0,1,2,1,2],![0,1,1,1,3],![0,1,2,3,4]]

def tableLaws (k : Row7 → Bool) :=
  (∀ x y : Row7, k x → k y → k (tableTwo x y) ∧ tableTwo x y = tableTwo y x) ∧
  (∀ x, k x → tableTwo x 6 = x) ∧
  ∀ x y z, k x → k y → k z →
    (figLE y z → figLE (tableTwo x y) (tableTwo x z)) ∧
    tableTwo (tableTwo x y) z = tableTwo x (tableTwo y z)

def tableGeneration := ∀ x y z : Row7,
    figLE (tableTwo x y) z ↔ ∀ a b : Row5,
    a ≠ 0 → b ≠ 0 → figLE (coreIndex a) x → figLE (coreIndex b) y →
    figLE (coreIndex (tableOne a b)) z

def tableCondition := ∀ (p : Row7),
    p = 4 ∨ p = 5 → let v : Row7 := if p = 4 then 2 else 3
    tableTwo v v ≠ 0 → ∃ a : Row7, (a = 1 ∨ a = 2 ∨ a = 3) ∧
      figLE a p ∧ a ≠ v ∧ tableTwo a a ≠ 0

def claim_33 : Prop :=
    tableLaws figCore ∧ tableLaws (fun _ => true) ∧ tableLaws figOld ∧
    (∀ a b : Row5, tableTwo (coreIndex a) (coreIndex b) = coreIndex (tableOne a b)) ∧
    (∀ a b : Row5, tableTwo (oldIndex a) (oldIndex b) = oldIndex (tableThree a b)) ∧
    tableCondition ∧ tableGeneration

theorem prove_claim_33 : claim_33 := by
  unfold claim_33 tableLaws tableCondition tableGeneration
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide

def claim_34 : Prop := ∀ (L : Type) [Lattice L] [BoundedOrder L],
    ⊥ ≠ (⊤ : L) → ¬Size2 L → TriNorm (drastic : Op L) ∧
    ∀ T : Op L, TriNorm T → T = drastic ∧ T = (· ⊓ ·)

theorem prove_claim_34 : claim_34 := by
  intro L _ _ _ h
  have eq : (drastic : Op L) = (· ⊓ ·) := by
    funext x y
    unfold drastic
    split
    · rfl
    next a =>
      have b : x = ⊥ := by
        by_contra g
        exact h ⟨x,bot_lt_iff_ne_bot.mpr g,lt_top_iff_ne_top.mpr (not_or.mp a).1⟩
      rw [b,bot_inf_eq]
  refine ⟨drastic_rule.norm,?_⟩
  intro T t
  obtain ⟨a,b⟩ := (prove_claim_23 L).2.2 _ t
  have e := le_antisymm b (eq ▸ a)
  exact ⟨e.trans eq.symm,e⟩

def AtomInside (S : Set L) (a : L) :=
  a ∈ S ∧ a ≠ ⊥ ∧ ∀ b ∈ S, b < a → b = ⊥

def AtomicInside (S : Set L) :=
  ∀ x ∈ S, ∃ A : Set L, (∀ a ∈ A, AtomInside S a ∧ a ≤ x) ∧
    ∀ y ∈ S, (∀ a ∈ A, a ≤ y) → x ≤ y

def claim_35 : Prop := ∀ (L : Type) [Lattice L] [BoundedOrder L],
    Size2 L → AtomicInside (core L)

theorem refute_claim_35 : ¬claim_35 := by
  intro h
  have sz : Size2 (Fin 3) := ⟨1,by decide,by decide⟩
  have a : IsAtom (1 : Fin 3) := by unfold IsAtom;decide
  have b : (1 : Fin 3) ∈ core (Fin 3) := .inr (.inr a)
  obtain ⟨A,z,m⟩ := h _ sz ⊤ (Or.inr (.inl rfl))
  apply (by decide : ¬ (⊤ : Fin 3) ≤ 1)
  refine m _ b ?_
  intro x hx
  by_contra e
  have top : x = ⊤ := (by decide : ∀ y : Fin 3, ¬y ≤ 1 → y = ⊤) x e
  have lt : (1 : Fin 3) < x := top.symm ▸ (by decide : (1 : Fin 3) < ⊤)
  exact a.ne_bot ((z x hx).1.2.2 _ b lt)

def claim_36 : Prop := ∀ (L : Type) [Lattice L] [BoundedOrder L] [IsAtomistic L],
    Size2 L → (∃ a : L, IsAtom a ∧ ⊥ < a ∧ a < ⊤) ∧ ¬IsAtom (⊤ : L) ∧
    (∀ u ∈ core L, ∀ v ∈ core L, ¬(⊥ < u ∧ u < v ∧ v < ⊤)) ∧
    ∀ x : L, ((∀ u, Kappa x u ↔ IsAtom u ∧ u ≤ x) ↔ x ≠ ⊤)

theorem prove_claim_36 : claim_36 := by
  intro L _ _ _ ht
  have n : ¬IsAtom (⊤ : L) := fun a => atom_proper ht a rfl
  refine ⟨?_,n,?_,?_⟩
  · by_contra! h
    have ht' := ht
    obtain ⟨x,l,_⟩ := ht'
    apply l.not_ge
    apply atom_test
    intro a _
    exact (h _ a.property a.property.bot_lt (lt_top_iff_ne_top.mpr (atom_proper ht a.property))).elim
  · rintro u _ v hv ⟨a,b,c⟩
    have av := (hv.resolve_left (a.trans b).ne').resolve_left c.ne
    exact a.ne' (av.lt_iff.mp b)
  · intro x
    constructor
    · rintro h rfl
      exact n ((h ⊤).mp (top_k ht)).1
    intro g u
    exact ⟨fun h => ⟨k_atom h g,h.2.2⟩,fun ⟨a,l⟩ => atom_k a l⟩

def claim_37 : Prop := ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (x y : L),
    x ∈ core L ∧ y ∈ core L ∧ x ⊔ y ∉ core L

theorem prove_claim_37 : claim_37 := by
  refine ⟨Set (Fin 3),inferInstance,inferInstance,{0},{1},.inr (.inr (isAtom_singleton _)),
    .inr (.inr (isAtom_singleton _)),?_⟩
  rintro (e | e | a)
  · have h : 0 ∈ (⊥ : Set (Fin 3)) := e ▸ (show 0 ∈ ({0} ⊔ {1} : Set (Fin 3)) from .inl rfl)
    exact h
  · have h : 2 ∈ ({0} ⊔ {1} : Set (Fin 3)) := e.symm ▸ mem_univ _
    simp at h
  have h : ({0} : Set (Fin 3)) < {0} ⊔ {1} := by
    apply lt_of_le_not_ge le_sup_left
    intro l
    have g : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := l (.inr rfl)
    simp at g
  exact (isAtom_singleton _).ne_bot (a.lt_iff.mp h)

abbrev CoreOps (Y : Type) [Lattice Y] [BoundedOrder Y] :=
  {g : ↥(core Y) → ↥(core Y) → Y // ∃ T : Op Y, NormOn (core Y) T ∧
    ∀ x y, g x y = T x.val y.val}

noncomputable def coreIndexing (s : Set (Atoms L)) : CoreOps L :=
  ⟨fun x y => basic s x.val y.val,_,core_basic s,fun _ _ => rfl⟩

theorem core_power (ht : Size2 L) : Nonempty (CoreOps L ≃o Set (Atoms L)) := by
  have m : ∀ s t : Set (Atoms L), coreIndexing s ≤ coreIndexing t ↔ s ≤ t := by
    intro s t
    constructor
    · intro h a ha
      let x : ↥(core L) := ⟨a.val,.inr (.inr a.property)⟩
      have l : basic s a.val a.val ≤ basic t a.val a.val := h x x
      simp only [basic_diag ht,ha,ite_true] at l
      by_contra n
      simp only [n,ite_false] at l
      exact a.property.ne_bot (le_bot_iff.mp l)
    · intro h x y
      change basic s x.val y.val ≤ basic t x.val y.val
      unfold basic
      split
      · exact le_rfl
      split
      next a =>
        obtain ⟨k,z,b⟩ := a
        have ht' : x.val = y.val ∧ Supports t x.val := ⟨k,z,h b⟩
        split
        · exact le_rfl
        · contradiction
      exact bot_le
  have sur : Function.Surjective (coreIndexing (L := L)) := by
    rintro ⟨g,T,t,eq⟩
    refine ⟨active T,Subtype.ext ?_⟩
    funext x y
    exact (core_classify t _ x.property _ y.property).symm.trans (eq x y).symm
  exact (iso_from_maps _ m sur).map (fun j => j.symm)

def claim_38 : Prop := ∀ (L : Type) [Lattice L] [BoundedOrder L] [IsAtomistic L],
    Size2 L → Nonempty (Family L ≃o CoreOps L)

theorem refute_claim_38 : ¬claim_38 := by
  intro h
  apply refute_claim_9
  intro L _ _ _ ht
  obtain ⟨i⟩ := h L ht
  obtain ⟨j⟩ := core_power ht
  exact ⟨i.trans j⟩

def claim_39 : Prop := ∀ (L : Type) [Lattice L] [BoundedOrder L] [IsAtomistic L],
    Size2 L → Nonempty (CoreOps L ≃o Set (Atoms L))

theorem prove_claim_39 : claim_39 := fun _ _ _ _ => core_power

def claim_40 : Prop := ∀ (X : Type) [CompleteBooleanAlgebra X] [IsAtomistic X],
    Size2 X → TriNorm ((· ⊓ ·) : Op X) ∧ LeftJoin ((· ⊓ ·) : Op X) ∧
    ∀ F : Op X, TriNorm F → LeftJoin F → F = (· ⊓ ·)

theorem prove_claim_40 : claim_40 := by
  intro X _ _ ht
  obtain ⟨i⟩ := prove_claim_10 X ht
  obtain ⟨j⟩ := power_representation ht
  have t := (prove_claim_23 X).2.1
  exact ⟨t,(prove_claim_8 X ht _ t).mpr ⟨⟨i.symm.trans j⟩,rfl⟩,
    fun _ h c => ((prove_claim_8 X ht _ h).mp c).2⟩

def claim_41 : Prop := ∀ (X : Type) [CompleteLattice X],
    (∀ T : Op X, TriNorm T → LeftJoin T → LeftSemi T) ∧
    (TriNorm (drastic : Op X) ∧ LeftSemi (drastic : Op X))

theorem prove_claim_41 : claim_41 :=
  fun _ _ => ⟨fun _ _ c a s _ => c a s,drastic_rule.norm,drastic_semi⟩

def claim_42 : Prop := ∀ (L : Type) [Lattice L] [BoundedOrder L],
    (∀ x : L, IsAtom x → SupIrred x) ∧ (IsAtomistic L → ∀ x : L, IsLUB {a | IsAtom a ∧ a ≤ x} x)

theorem prove_claim_42 : claim_42 :=
  fun _ _ _ => ⟨fun _ a => j_atom a,fun _ x => isLUB_atoms_le x⟩

end Audit.A4369
