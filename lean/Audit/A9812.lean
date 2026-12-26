import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9812

open Set
open scoped Classical

def Size2 (L : Type) [PartialOrder L] [BoundedOrder L] :=
  ∃ x : L, ⊥ < x ∧ x < ⊤

variable {L : Type} [Lattice L] [BoundedOrder L]

def core (L : Type) [PartialOrder L] [BoundedOrder L] : Set L :=
  {x | x = ⊥ ∨ x = ⊤ ∨ IsAtom x}

def HasLatticeOrder {A : Type} [PartialOrder A] (S : Set A) :=
  ∀ x y : S, (∃ z : S, IsLUB {x,y} z) ∧ ∃ z : S, IsGLB {x,y} z

def AtomInside (S : Set L) (a : L) :=
  a ∈ S ∧ a ≠ ⊥ ∧ ∀ b ∈ S, b < a → b = ⊥

def AtomicInside (S : Set L) :=
  ∀ x ∈ S, ∃ A : Set L, (∀ a ∈ A, AtomInside S a ∧ a ≤ x) ∧
    ∀ y ∈ S, (∀ a ∈ A, a ≤ y) → x ≤ y

/-- The two statements in §2 need only a least element. -/

theorem atom_irred {U : Type*} [Lattice U] [OrderBot U] {x : U} (hx : IsAtom x) :
    SupIrred x := by
  refine ⟨fun h => hx.ne_bot (isMin_iff_eq_bot.mp h), ?_⟩
  intro b c e
  rcases hx.le_iff.mp (le_sup_left.trans_eq e) with hb|hb
  · right
    simpa [hb] using e
  exact .inl hb

variable {D : Type} [Lattice D] [BoundedOrder D]

theorem core_mid {a : D} (ha : a ∈ core D) (hb : a ≠ ⊥) (ht : a ≠ ⊤) :
    IsAtom a := (ha.resolve_left hb).resolve_left ht

theorem height {x y z : D} (hy : y ∈ core D) (hxy : x < y) (hyz : y < z) :
    IsAtom y ∧ x = ⊥ := by
  have hat := core_mid hy (ne_bot_of_gt hxy) (ne_top_of_lt hyz)
  exact ⟨hat, hat.lt_iff.mp hxy⟩

theorem heightMax : ¬ ∃ a b c d : core D, a < b ∧ b < c ∧ c < d := by
  rintro ⟨a,b,c,d,e,f,g⟩
  have hb : b.val = ⊥ := (height c.property (show b.val < c.val from f) (show c.val < d.val from g)).2
  exact (ne_bot_of_gt (show a.val < b.val from e)) hb

theorem heightTwo : (∃ a b c : core D, a < b ∧ b < c) ↔ ∃ b : D, IsAtom b ∧ b ≠ ⊤ := by
  constructor
  · rintro ⟨a,b,c,e,f⟩
    exact ⟨b,(height b.property (show a.val < b.val from e) (show b.val < c.val from f)).1,
      ne_top_of_lt (show b.val < c.val from f)⟩
  · rintro ⟨b,hb,ht⟩
    exact ⟨⟨⊥,Or.inl rfl⟩,⟨b,.inr (.inr hb)⟩,⟨⊤,.inr (.inl rfl)⟩,hb.bot_lt,lt_top_iff_ne_top.mpr ht⟩

theorem heightOne : (∃ a b : core D, a < b) ↔ (⊥ : D) ≠ ⊤ := by
  constructor
  · rintro ⟨a,b,e⟩
    exact (lt_of_le_of_lt bot_le (lt_of_lt_of_le (show a.val < b.val from e) le_top)).ne
  · intro h
    exact ⟨⟨⊥,.inl rfl⟩,⟨⊤,.inr (.inl rfl)⟩,show (⊥ : D) < ⊤ from lt_of_le_of_ne bot_le h⟩

theorem core_lattice (D : Type) [Lattice D] [BoundedOrder D] : HasLatticeOrder (core D) := by
  intro a b
  have cmp : ∀ x y : core D, x ≤ y →
      (∃ z : core D, IsLUB {x,y} z) ∧ ∃ z : core D, IsGLB {x,y} z := by
    intro x y he
    refine ⟨⟨y,isLUB_iff_le_iff.mpr ?_⟩,⟨x,isGLB_iff_le_iff.mpr ?_⟩⟩
    · intro z
      simp only [upperBounds,mem_ofPred_eq,forall_mem_insert,forall_mem_singleton]
      exact ⟨fun h => ⟨he.trans h,h⟩, And.right⟩
    · intro z
      simp only [lowerBounds,mem_ofPred_eq,forall_mem_insert,forall_mem_singleton]
      exact ⟨fun h => ⟨h,h.trans he⟩, And.left⟩
  by_cases h : a ≤ b
  · exact cmp a b h
  by_cases e : b ≤ a
  · rw [show ({a,b} : Set (core D)) = {b,a} by exact Set.pair_comm _ _]
    exact cmp b a e
  have ha : a.val ≠ ⊥ := fun eq => h (show a.val ≤ b.val by rw [eq];exact bot_le)
  have hb : b.val ≠ ⊥ := fun eq => e (show b.val ≤ a.val by rw [eq];exact bot_le)
  have ht : a.val ≠ ⊤ := fun eq => e (show b.val ≤ a.val by rw [eq];exact le_top)
  have hat := core_mid a.property ha ht
  refine ⟨⟨⟨⊤,.inr (.inl rfl)⟩,isLUB_iff_le_iff.mpr ?_⟩,⟨⟨⊥,.inl rfl⟩,isGLB_iff_le_iff.mpr ?_⟩⟩
  · intro z
    simp only [upperBounds,mem_ofPred_eq,forall_mem_insert,forall_mem_singleton]
    refine ⟨fun hz => ⟨le_trans (show a.val ≤ ⊤ from le_top) hz,le_trans (show b.val ≤ ⊤ from le_top) hz⟩,?_⟩
    rintro ⟨ha',hb'⟩
    change (⊤ : D) ≤ z.val
    by_contra hn
    have hz := core_mid z.property (fun eq => ha (bot_unique ((show a.val ≤ z.val from ha').trans_eq eq)))
      (fun eq => hn eq.ge)
    have ez := (hz.le_iff_eq ha).mp ha'
    exact e (show b.val ≤ a.val from (show b.val ≤ z.val from hb').trans_eq ez.symm)
  · intro z
    simp only [lowerBounds,mem_ofPred_eq,forall_mem_insert,forall_mem_singleton]
    refine ⟨fun hz => ⟨le_trans hz (show (⊥ : D) ≤ a.val from bot_le),
      le_trans hz (show (⊥ : D) ≤ b.val from bot_le)⟩,?_⟩
    rintro ⟨ha',hb'⟩
    change z.val ≤ (⊥ : D)
    rcases hat.le_iff.mp (show z.val ≤ a.val from ha') with hz|hz
    · exact hz.le
    exact (h (show a.val ≤ b.val from hz.ge.trans hb')).elim

theorem singleton_lub {a : D} (ha : AtomInside (core D) a) :
    ∃ A : Set D, (∀ b ∈ A, AtomInside (core D) b ∧ b ≤ a) ∧
      ∀ y ∈ core D, (∀ b ∈ A, b ≤ y) → a ≤ y := by
  refine ⟨{a},?_,fun y _ hy => hy a (mem_singleton a)⟩
  rintro b (hb : b = a)
  exact hb.symm ▸ (show AtomInside (core D) a ∧ a ≤ a from ⟨ha,le_rfl⟩)

theorem internal_atom {a : D} (ha : IsAtom a) : AtomInside (core D) a :=
  ⟨.inr (.inr ha), ha.ne_bot,fun _ _ h => ha.lt_iff.mp h⟩

theorem core_criterion : AtomicInside (core D) ↔
    ∀ a : D, IsAtom a → a ≠ ⊤ → ∃ b : D, IsAtom b ∧ b ≠ ⊤ ∧ b ≠ a := by
  constructor
  · intro h a ha hat
    obtain ⟨s,hs,hm⟩ := h ⊤ (.inr (.inl rfl))
    have ht : ¬∀ b ∈ s, b ≤ a := fun hu => hat (top_unique (hm a (.inr (.inr ha)) hu))
    push Not at ht
    obtain ⟨b,hb,hba⟩ := ht
    have ht' : b ≠ ⊤ := by
      intro e
      have hlt : a < b := e.symm ▸ (lt_top_iff_ne_top.mpr hat)
      exact ha.ne_bot ((hs b hb).1.2.2 _ (.inr (.inr ha)) hlt)
    exact ⟨b,core_mid (hs b hb).1.1 (hs b hb).1.2.1 ht',ht',fun e => hba e.le⟩
  · intro h x hx
    by_cases hb : x = ⊥
    · subst x
      exact ⟨∅,by simp,fun _ _ _ => bot_le⟩
    by_cases ht : x = ⊤
    · subst x
      by_cases he : ∃ a : D, IsAtom a ∧ a ≠ ⊤
      · obtain ⟨a,ha,hat⟩ := he
        obtain ⟨b,hb',_,hba⟩ := h a ha hat
        refine ⟨{a,b},?_,?_⟩
        · intro c hc
          rcases mem_insert_iff.mp hc with rfl|hc
          · exact ⟨internal_atom ha,le_top⟩
          rw [mem_singleton_iff.mp hc]
          exact ⟨internal_atom hb',le_top⟩
        · intro y hy hup
          have hay := hup a (by simp)
          have hby := hup b (by simp)
          by_contra hn
          have ya := core_mid hy (fun e => ha.ne_bot (bot_unique (hay.trans_eq e)))
            (fun e => hn e.ge)
          exact hba (((ya.le_iff_eq hb'.ne_bot).mp hby).trans ((ya.le_iff_eq ha.ne_bot).mp hay).symm)
      · refine singleton_lub ⟨.inr (.inl rfl),hb,?_⟩
        intro y hy hlt
        by_contra e
        exact he ⟨y,core_mid hy e hlt.ne,hlt.ne⟩
    exact singleton_lub (internal_atom (core_mid hx hb ht))

theorem chain_nonatomic : ¬AtomicInside (core (Fin 3)) := by
  intro h
  have a : IsAtom (1 : Fin 3) := by unfold IsAtom;decide
  obtain ⟨b,hb,_,e⟩ := core_criterion.mp h 1 a (by decide)
  exact e ((by unfold IsAtom;decide : ∀ x : Fin 3, IsAtom x → x = 1) b hb)

theorem conditional_core (h : Size2 D) :
    HasLatticeOrder (core D) ∧ (∃ a b : core D, a < b) ∧
    (¬ ∃ a b c d : core D, a < b ∧ b < c ∧ c < d) ∧
    ((∃ a b c : core D, a < b ∧ b < c) ↔ ∃ x : D, IsAtom x) ∧
    (AtomicInside (core D) ↔ ¬∃! x : D, IsAtom x) := by
  obtain ⟨x,hx,hy⟩ := h
  have hn {a : D} (ha : IsAtom a) : a ≠ ⊤ := fun e => hx.ne'
    (ha.lt_iff.mp (show x < a from e.symm ▸ hy))
  refine ⟨core_lattice D, heightOne.mpr (hx.trans hy).ne,heightMax,?_,?_⟩
  · rw [heightTwo]
    exact ⟨fun ⟨a,ha,_⟩ => ⟨a,ha⟩,fun ⟨a,ha⟩ => ⟨a,ha,hn ha⟩⟩
  · rw [core_criterion]
    constructor
    · rintro h ⟨a,ha,hu⟩
      obtain ⟨b,hb,_,hne⟩ := h a ha (hn ha)
      exact hne (hu b hb)
    · intro h a ha _
      by_contra! h'
      exact h ⟨a,ha,fun b hb => h' b hb (hn hb)⟩

-- The three-element chain respects the standing length convention of
-- L158. All its core order and height assertions are true, but its only
-- atom cannot generate the top. This uses the quantifier For any
-- bounded lattice at L160, not the atomistic restriction at L163.
theorem threeLength : Size2 (Fin 3) := ⟨1,by decide,by decide⟩

def claim_1 : Prop :=
  ∀ (D : Type) [Lattice D] [BoundedOrder D],
    (∀ x y : core D, x ≤ y ↔ x.val ≤ y.val) ∧
    HasLatticeOrder (core D) ∧ AtomicInside (core D) ∧
    (∃ a b : core D, a < b) ∧ (¬ ∃ a b c d : core D, a < b ∧ b < c ∧ c < d) ∧
    ((∃ a b c : core D, a < b ∧ b < c) → ∃ x : D, IsAtom x)

theorem refute_claim_1 : ¬claim_1 := fun h => chain_nonatomic (h (Fin 3)).2.2.1

-- [REPAIR] SAFE_GENERALIZATION: alongside the inclusion at L95 we
-- explicitly prove the second part of the same label at L110-111,
-- the least-upper-bound identity for atomistic lattices. Both use a
-- bottom element to define atoms. No completeness is assumed.
-- A top element is unnecessary.
def claim_2 : Prop :=
  ∀ (U : Type*) [Lattice U] [OrderBot U],
    (∀ x : U, IsAtom x → SupIrred x) ∧
    (IsAtomistic U → ∀ x : U, IsLUB {a | IsAtom a ∧ a ≤ x} x)

theorem prove_claim_2 : claim_2 :=
  fun _ _ _ => ⟨fun _ a => atom_irred a,fun _ x => isLUB_atoms_le x⟩

end Audit.A9812
