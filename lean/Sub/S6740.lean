import Audit.A4369
import Audit.A4369s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6740

open scoped Classical

private lemma mem_core_iff_coreSet {L : Type} [CompleteLattice L] (x : L) :
    x ∈ Audit.A4369.core L ↔ x ∈ Audit.A4369s1.coreSet L := by
  simp only [Audit.A4369.core, Audit.A4369s1.coreSet, Set.mem_setOf_eq]
  tauto

private lemma not_size2_bot_or_top {L : Type} [CompleteLattice L]
    (h : ¬ Audit.A4369.Size2 L) (x : L) : x = ⊥ ∨ x = ⊤ := by
  by_contra hne
  push_neg at hne
  exact h ⟨x, bot_lt_iff_ne_bot.mpr hne.1, lt_top_iff_ne_top.mpr hne.2⟩

private lemma TAlpha_eq_empty_of_bot_or_top {L : Type} [CompleteLattice L]
    (hbt : ∀ x : L, x = ⊥ ∨ x = ⊤) {α : Set L} (hα : ∀ a ∈ α, IsAtom a) :
    Audit.A4369s1.TAlpha α = Audit.A4369s1.TAlpha (∅ : Set L) := by
  funext x y
  unfold Audit.A4369s1.TAlpha
  by_cases hx : x.1 = ⊤
  · simp [hx]
  · by_cases hy : y.1 = ⊤
    · simp [hx, hy]
    · have hxb : x.1 = ⊥ := (hbt x.1).resolve_right hx
      have hnot : x.1 ∉ α := fun hm => (hα x.1 hm).1 hxb
      simp [hx, hy, hnot]

private lemma isCoreTNorm_iff_TAlpha_empty_of_bot_or_top {L : Type} [CompleteLattice L]
    (hbt : ∀ x : L, x = ⊥ ∨ x = ⊤)
    (T : Audit.A4369s1.coreSet L → Audit.A4369s1.coreSet L → Audit.A4369s1.coreSet L) :
    Audit.A4369s1.IsCoreTNorm T ↔ T = Audit.A4369s1.TAlpha (∅ : Set L) := by
  constructor
  · rintro ⟨hmono, hcomm, _, htop⟩
    funext x y
    unfold Audit.A4369s1.TAlpha
    by_cases hx : x.1 = ⊤
    · have hxe : x = ⟨⊤, Or.inr (Or.inr rfl)⟩ := Subtype.ext hx
      rw [if_pos hx, hxe, hcomm, htop]
    · rw [if_neg hx]
      by_cases hy : y.1 = ⊤
      · have hye : y = ⟨⊤, Or.inr (Or.inr rfl)⟩ := Subtype.ext hy
        rw [if_pos hy, hye, htop]
      · rw [if_neg hy, if_neg (by simp)]
        have hxb : x.1 = ⊥ := (hbt x.1).resolve_right hx
        have hle : (T x y).1 ≤ (T x ⟨⊤, Or.inr (Or.inr rfl)⟩).1 :=
          hmono x x y ⟨⊤, Or.inr (Or.inr rfl)⟩ le_rfl le_top
        rw [htop, hxb] at hle
        exact Subtype.ext (le_bot_iff.mp hle)
  · rintro rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x₁ x₂ y₁ y₂ hx hy
      unfold Audit.A4369s1.TAlpha
      rcases hbt x₁.1 with h1 | h1 <;> rcases hbt y₁.1 with h2 | h2
      · by_cases h1' : x₁.1 = ⊤
        · have h2' : x₂.1 = ⊤ := top_unique (h1' ▸ hx)
          simp only [h1', ↓reduceIte, h2', hy]
        · by_cases h2' : y₁.1 = ⊤
          · have h3' : y₂.1 = ⊤ := top_unique (h2' ▸ hy)
            by_cases h4' : x₂.1 = ⊤
            · simp only [h1', ↓reduceIte, h2', h4', h3', le_top]
            · simp only [h1', ↓reduceIte, h2', h4', h3', hx]
          · simp only [h1', ↓reduceIte, h2', Set.mem_empty_iff_false, and_false, bot_le]
      · have hy2 : y₂.1 = ⊤ := top_unique (h2 ▸ hy)
        by_cases h1' : x₁.1 = ⊤
        · have hx2 : x₂.1 = ⊤ := top_unique (h1' ▸ hx)
          simp only [h1', ↓reduceIte, hx2, hy]
        · by_cases hx2 : x₂.1 = ⊤
          · simp only [h1', ↓reduceIte, h2, hx2, hy2, le_top]
          · simp only [h1', ↓reduceIte, h2, hx2, hy2, hx]
      · have hx2 : x₂.1 = ⊤ := top_unique (h1 ▸ hx)
        simp only [h1, ↓reduceIte, hx2, hy]
      · have hx2 : x₂.1 = ⊤ := top_unique (h1 ▸ hx)
        simp only [h1, ↓reduceIte, hx2, hy]
    · intro x y
      unfold Audit.A4369s1.TAlpha
      by_cases hx : x.1 = ⊤ <;> by_cases hy : y.1 = ⊤
      · exact Subtype.ext (by simp [hx, hy])
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
    · intro x y z
      unfold Audit.A4369s1.TAlpha
      rcases hbt x.1 with h1 | h1 <;> rcases hbt y.1 with h2 | h2 <;> rcases hbt z.1 with h3 | h3
      · by_cases ht : (⊥ : L) = ⊤
        · exact Subtype.ext (by simp [h1, h2, h3, ht])
        · simp [h1, h2, h3, ht]
      · by_cases ht : (⊥ : L) = ⊤
        · exact Subtype.ext (by simp [h1, h2, h3, ht])
        · exact Subtype.ext (by simp [h1, h2, h3, ht])
      · by_cases ht : (⊥ : L) = ⊤
        · exact Subtype.ext (by simp [h1, h2, h3, ht])
        · exact Subtype.ext (by simp [h1, h2, h3, ht])
      · by_cases ht : (⊥ : L) = ⊤
        · exact Subtype.ext (by simp [h1, h2, h3, ht])
        · exact Subtype.ext (by simp [h1, h2, h3, ht])
      · by_cases ht : (⊥ : L) = ⊤
        · exact Subtype.ext (by simp [h1, h2, h3, ht])
        · exact Subtype.ext (by simp [h1, h2, h3, ht])
      · by_cases ht : (⊥ : L) = ⊤
        · exact Subtype.ext (by simp [h1, h2, h3, ht])
        · exact Subtype.ext (by simp [h1, h2, h3, ht])
      · by_cases ht : (⊥ : L) = ⊤
        · exact Subtype.ext (by simp [h1, h2, h3, ht])
        · exact Subtype.ext (by simp [h1, h2, h3, ht])
      · exact Subtype.ext (by simp [h1, h2, h3])
    · intro x
      unfold Audit.A4369s1.TAlpha
      by_cases hx : x.1 = ⊤
      · exact Subtype.ext (by simp [hx])
      · simp [hx]

private lemma bot_ne_top_of_size2 {L : Type} [PartialOrder L] [BoundedOrder L]
    (h2 : Audit.A4369.Size2 L) : (⊥ : L) ≠ ⊤ := by
  obtain ⟨m, hm0, hm1⟩ := h2
  exact (hm0.trans hm1).ne

private lemma atom_ne_top_of_size2 {L : Type} [PartialOrder L] [BoundedOrder L]
    (h2 : Audit.A4369.Size2 L) {a : L} (ha : IsAtom a) : a ≠ ⊤ := by
  obtain ⟨m, hm0, hm1⟩ := h2
  rintro rfl
  exact hm0.ne' (ha.2 m hm1)

private lemma exists_two_atoms_of_size2 {L : Type} [Lattice L] [BoundedOrder L] [IsAtomistic L]
    (h2 : Audit.A4369.Size2 L) : ∃ a₁ a₂ : Audit.A4369.Atoms L, a₁ ≠ a₂ := by
  obtain ⟨m, hm0, hm1⟩ := h2
  obtain ⟨S, hSLUB, hSAt⟩ := IsAtomistic.isLUB_atoms m
  have hSne : S.Nonempty := by
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty] at hE
    rw [hE] at hSLUB
    have hle : m ≤ ⊥ := hSLUB.2 (by simp)
    exact hm0.ne' (le_bot_iff.mp hle)
  obtain ⟨a₁, ha₁S⟩ := hSne
  have ha₁At : IsAtom a₁ := hSAt a₁ ha₁S
  have ha₁le : a₁ ≤ m := hSLUB.1 ha₁S
  obtain ⟨S', hS'LUB, hS'At⟩ := IsAtomistic.isLUB_atoms (⊤ : L)
  have hExists : ∃ a₂ ∈ S', ¬ a₂ ≤ m := by
    by_contra hall
    push_neg at hall
    have hle : (⊤ : L) ≤ m := hS'LUB.2 hall
    exact hm1.not_ge hle
  obtain ⟨a₂, ha₂S', ha₂nle⟩ := hExists
  have ha₂At : IsAtom a₂ := hS'At a₂ ha₂S'
  refine ⟨⟨a₁, ha₁At⟩, ⟨a₂, ha₂At⟩, ?_⟩
  intro heq
  apply ha₂nle
  have : a₁ = a₂ := congrArg Subtype.val heq
  exact this ▸ ha₁le

private lemma singleton_ne_univ_of_size2 {L : Type} [Lattice L] [BoundedOrder L] [IsAtomistic L]
    (h2 : Audit.A4369.Size2 L) (a : Audit.A4369.Atoms L) :
    ({a} : Set (Audit.A4369.Atoms L)) ≠ ⊤ := by
  obtain ⟨a₁, a₂, hne⟩ := exists_two_atoms_of_size2 h2
  intro heq
  have h1 : a₁ ∈ ({a} : Set (Audit.A4369.Atoms L)) := by rw [heq]; trivial
  have h2' : a₂ ∈ ({a} : Set (Audit.A4369.Atoms L)) := by rw [heq]; trivial
  rw [Set.mem_singleton_iff] at h1 h2'
  exact hne (h1.trans h2'.symm)

private lemma isAtomistic_set (α : Type) : IsAtomistic (Set α) := by
  refine ⟨fun s => ⟨Set.singleton '' s, ?_, ?_⟩⟩
  · refine ⟨?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact ha
    · intro t ht x hx
      exact ht ⟨x, hx, rfl⟩ rfl
  · rintro _ ⟨a, _, rfl⟩
    exact Set.isAtom_singleton a

private lemma basic_closedOn_core {L : Type} [Lattice L] [BoundedOrder L]
    (α : Set (Audit.A4369.Atoms L)) :
    Audit.A4369.ClosedOn (Audit.A4369.core L) (Audit.A4369.basic α) := by
  intro x hx y hy
  unfold Audit.A4369.basic
  by_cases h1 : x = ⊤
  · simp [h1, hy]
  · by_cases h2 : y = ⊤
    · simp [h2, hx]
    · simp only [h1, h2, or_self, ↓reduceIte]
      split_ifs
      · exact hx
      · exact Or.inl rfl

private lemma claim1_to_s1 (h : Audit.A4369.claim_1) : Audit.A4369s1.claim_1 := by
  intro L _ hA T
  haveI := hA
  by_cases h2 : Audit.A4369.Size2 L
  · let T' : Audit.A4369.Op L := fun x y =>
      if hx : x ∈ Audit.A4369s1.coreSet L then
        if hy : y ∈ Audit.A4369s1.coreSet L then
          (T ⟨x, hx⟩ ⟨y, hy⟩).1
        else ⊥
      else ⊥
    have hT'_eq : ∀ (x y : Audit.A4369s1.coreSet L), T' x.1 y.1 = (T x y).1 := fun x y => by
      simp only [T', x.2, y.2, ↓reduceDIte]
    have hT'_closed : Audit.A4369.ClosedOn (Audit.A4369.core L) T' := by
      intro x hx y hy
      have hx' := (mem_core_iff_coreSet x).mp hx
      have hy' := (mem_core_iff_coreSet y).mp hy
      have heq : T' x y = (T ⟨x, hx'⟩ ⟨y, hy'⟩).1 := hT'_eq ⟨x, hx'⟩ ⟨y, hy'⟩
      rw [heq]
      exact (mem_core_iff_coreSet _).mpr (T ⟨x, hx'⟩ ⟨y, hy'⟩).2
    have hNorm : Audit.A4369s1.IsCoreTNorm T ↔ Audit.A4369.NormOn (Audit.A4369.core L) T' := by
      constructor
      · rintro ⟨hmono, hcomm, hassoc, htop⟩
        refine ⟨hT'_closed, ?_, ?_, ?_, ?_⟩
        · intro x hx
          have hx' := (mem_core_iff_coreSet x).mp hx
          have h1 := hT'_eq ⟨x, hx'⟩ ⟨⊤, Or.inr (Or.inr rfl)⟩
          rw [h1, htop]
        · intro x hx y hy
          have hx' := (mem_core_iff_coreSet x).mp hx
          have hy' := (mem_core_iff_coreSet y).mp hy
          rw [hT'_eq ⟨x, hx'⟩ ⟨y, hy'⟩, hT'_eq ⟨y, hy'⟩ ⟨x, hx'⟩, hcomm]
        · intro x hx y hy z hz hyz
          have hx' := (mem_core_iff_coreSet x).mp hx
          have hy' := (mem_core_iff_coreSet y).mp hy
          have hz' := (mem_core_iff_coreSet z).mp hz
          rw [hT'_eq ⟨x, hx'⟩ ⟨y, hy'⟩, hT'_eq ⟨x, hx'⟩ ⟨z, hz'⟩]
          exact hmono ⟨x, hx'⟩ ⟨x, hx'⟩ ⟨y, hy'⟩ ⟨z, hz'⟩ le_rfl hyz
        · intro x hx y hy z hz
          have hx' := (mem_core_iff_coreSet x).mp hx
          have hy' := (mem_core_iff_coreSet y).mp hy
          have hz' := (mem_core_iff_coreSet z).mp hz
          have hxy : T' x y = (T ⟨x, hx'⟩ ⟨y, hy'⟩).1 := hT'_eq ⟨x, hx'⟩ ⟨y, hy'⟩
          have hyz : T' y z = (T ⟨y, hy'⟩ ⟨z, hz'⟩).1 := hT'_eq ⟨y, hy'⟩ ⟨z, hz'⟩
          rw [hxy, hyz, hT'_eq (T ⟨x, hx'⟩ ⟨y, hy'⟩) ⟨z, hz'⟩, hT'_eq ⟨x, hx'⟩ (T ⟨y, hy'⟩ ⟨z, hz'⟩),
            hassoc]
      · rintro ⟨_, htop, hcomm, hmono, hassoc⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x₁ x₂ y₁ y₂ hx hy
          have hx₁ := (mem_core_iff_coreSet x₁.1).mpr x₁.2
          have hx₂ := (mem_core_iff_coreSet x₂.1).mpr x₂.2
          have hy₁ := (mem_core_iff_coreSet y₁.1).mpr y₁.2
          have hy₂ := (mem_core_iff_coreSet y₂.1).mpr y₂.2
          rw [← hT'_eq x₁ y₁, ← hT'_eq x₂ y₂]
          calc
            T' x₁.1 y₁.1 ≤ T' x₁.1 y₂.1 := hmono x₁.1 hx₁ y₁.1 hy₁ y₂.1 hy₂ hy
            _ = T' y₂.1 x₁.1 := hcomm x₁.1 hx₁ y₂.1 hy₂
            _ ≤ T' y₂.1 x₂.1 := hmono y₂.1 hy₂ x₁.1 hx₁ x₂.1 hx₂ hx
            _ = T' x₂.1 y₂.1 := hcomm y₂.1 hy₂ x₂.1 hx₂
        · intro x y
          apply Subtype.ext
          rw [← hT'_eq x y, ← hT'_eq y x]
          exact hcomm x.1 ((mem_core_iff_coreSet _).mpr x.2) y.1 ((mem_core_iff_coreSet _).mpr y.2)
        · intro x y z
          apply Subtype.ext
          rw [← hT'_eq (T x y) z, ← hT'_eq x (T y z), ← hT'_eq x y, ← hT'_eq y z]
          exact hassoc x.1 ((mem_core_iff_coreSet _).mpr x.2) y.1 ((mem_core_iff_coreSet _).mpr y.2)
            z.1 ((mem_core_iff_coreSet _).mpr z.2)
        · intro x
          apply Subtype.ext
          rw [← hT'_eq x ⟨⊤, Or.inr (Or.inr rfl)⟩]
          exact htop x.1 ((mem_core_iff_coreSet _).mpr x.2)
    rw [hNorm, h L h2 T']
    constructor
    · rintro ⟨α, hSame⟩
      refine ⟨Subtype.val '' α, ?_, ?_⟩
      · rintro a ⟨⟨a', ha'⟩, _, rfl⟩
        exact ha'
      · funext x y
        apply Subtype.ext
        rw [← hT'_eq x y,
          hSame x.1 ((mem_core_iff_coreSet _).mpr x.2) y.1 ((mem_core_iff_coreSet _).mpr y.2)]
        unfold Audit.A4369.basic Audit.A4369s1.TAlpha
        by_cases hx : x.1 = ⊤
        · simp [hx]
        · by_cases hy : y.1 = ⊤
          · simp [hx, hy]
          · simp only [hx, hy, or_self, ↓reduceIte]
            have hsup : (x.1 = y.1 ∧ Audit.A4369.Supports α x.1) ↔
                (x = y ∧ x.1 ∈ Subtype.val '' α) := by
              constructor
              · rintro ⟨heq, ha, hmem⟩
                exact ⟨Subtype.ext heq, ⟨⟨x.1, ha⟩, hmem, rfl⟩⟩
              · rintro ⟨heq, ⟨⟨a', ha'⟩, hmem, hval⟩⟩
                refine ⟨congrArg Subtype.val heq, hval ▸ ha', ?_⟩
                convert hmem using 1
                exact Subtype.ext hval.symm
            by_cases hc : x.1 = y.1 ∧ Audit.A4369.Supports α x.1
            · rw [if_pos hc, if_pos (hsup.mp hc)]
            · rw [if_neg hc, if_neg (mt hsup.mpr hc)]
    · rintro ⟨α, hα, rfl⟩
      refine ⟨{ a : Audit.A4369.Atoms L | a.1 ∈ α }, ?_⟩
      intro x hx y hy
      have hx' := (mem_core_iff_coreSet x).mp hx
      have hy' := (mem_core_iff_coreSet y).mp hy
      rw [hT'_eq ⟨x, hx'⟩ ⟨y, hy'⟩]
      unfold Audit.A4369.basic Audit.A4369s1.TAlpha
      by_cases hxt : x = ⊤
      · simp [hxt]
      · by_cases hyt : y = ⊤
        · simp [hxt, hyt]
        · simp only [hxt, hyt, or_self, ↓reduceIte]
          have hsup : ((⟨x, hx'⟩ : Audit.A4369s1.coreSet L) = ⟨y, hy'⟩ ∧ x ∈ α) ↔
              (x = y ∧ Audit.A4369.Supports { a : Audit.A4369.Atoms L | a.1 ∈ α } x) := by
            constructor
            · rintro ⟨heq, hmem⟩
              exact ⟨congrArg Subtype.val heq, hα x hmem, hmem⟩
            · rintro ⟨heq, _, hmem⟩
              exact ⟨Subtype.ext heq, hmem⟩
          by_cases hc : (⟨x, hx'⟩ : Audit.A4369s1.coreSet L) = ⟨y, hy'⟩ ∧ x ∈ α
          · rw [if_pos hc, if_pos (hsup.mp hc)]
          · rw [if_neg hc, if_neg (mt hsup.mpr hc)]
  · have hbt := not_size2_bot_or_top h2
    rw [isCoreTNorm_iff_TAlpha_empty_of_bot_or_top hbt T]
    constructor
    · rintro rfl
      exact ⟨∅, by simp, rfl⟩
    · rintro ⟨α, hα, rfl⟩
      exact TAlpha_eq_empty_of_bot_or_top hbt hα

private noncomputable def atomOfSingleton {α : Type} (s : Set α) (hs : IsAtom s) : α :=
  Classical.choose (Set.isAtom_iff.mp hs)

private lemma atomOfSingleton_singleton {α : Type} (a : α) :
    atomOfSingleton ({a} : Set α) (Set.isAtom_singleton a) = a :=
  (Set.singleton_injective (Classical.choose_spec (Set.isAtom_iff.mp (Set.isAtom_singleton a)))).symm

private lemma s1_to_claim1 (h : Audit.A4369s1.claim_1) : Audit.A4369.claim_1 := by
  intro L _ _ hA h2 T
  haveI := hA
  by_cases hC : Audit.A4369.ClosedOn (Audit.A4369.core L) T
  · let P := Set (Audit.A4369.Atoms L)
    have hbtL : (⊥ : L) ≠ ⊤ := bot_ne_top_of_size2 h2
    have hAtomL : ∀ a : L, IsAtom a → a ≠ ⊥ ∧ a ≠ ⊤ := fun a ha =>
      ⟨ha.1, atom_ne_top_of_size2 h2 ha⟩
    have hSingNeUniv : ∀ a : Audit.A4369.Atoms L, ({a} : P) ≠ ⊤ :=
      singleton_ne_univ_of_size2 h2
    have hEmptyNeUniv : (⊥ : P) ≠ ⊤ := by
      obtain ⟨a₁, _, _⟩ := exists_two_atoms_of_size2 h2
      intro heq
      have : a₁ ∈ (⊥ : P) := by rw [heq]; trivial
      exact this
    let φ : { x : L // x ∈ Audit.A4369.core L } → Audit.A4369s1.coreSet P := fun x =>
      if hxb : x.1 = ⊥ then ⟨⊥, Or.inr (Or.inl rfl)⟩
      else if hxt : x.1 = ⊤ then ⟨⊤, Or.inr (Or.inr rfl)⟩
      else
        have hxa : IsAtom x.1 := (x.2.resolve_left hxb).resolve_left hxt
        ⟨{⟨x.1, hxa⟩}, Or.inl (Set.isAtom_singleton _)⟩
    let ψ : Audit.A4369s1.coreSet P → { x : L // x ∈ Audit.A4369.core L } := fun s =>
      if hsb : s.1 = ⊥ then ⟨⊥, Or.inl rfl⟩
      else if hst : s.1 = ⊤ then ⟨⊤, Or.inr (Or.inl rfl)⟩
      else
        have hsa : IsAtom s.1 := s.2.resolve_right (by push_neg; exact ⟨hsb, hst⟩)
        ⟨(atomOfSingleton s.1 hsa).1, Or.inr (Or.inr (atomOfSingleton s.1 hsa).2)⟩
    have hφ_bot : φ ⟨⊥, Or.inl rfl⟩ = ⟨⊥, Or.inr (Or.inl rfl)⟩ := by
      simp [φ]
    have hφ_top : φ ⟨⊤, Or.inr (Or.inl rfl)⟩ = ⟨⊤, Or.inr (Or.inr rfl)⟩ := by
      simp [φ, hbtL.symm]
    have hφ_atom : ∀ a : Audit.A4369.Atoms L,
        φ ⟨a.1, Or.inr (Or.inr a.2)⟩ = ⟨{a}, Or.inl (Set.isAtom_singleton a)⟩ := by
      intro a
      have ⟨hb, ht⟩ := hAtomL a.1 a.2
      simp [φ, hb, ht]
    have hψ_bot : ψ ⟨⊥, Or.inr (Or.inl rfl)⟩ = ⟨⊥, Or.inl rfl⟩ := by
      simp [ψ]
    have hψ_top : ψ ⟨⊤, Or.inr (Or.inr rfl)⟩ = ⟨⊤, Or.inr (Or.inl rfl)⟩ := by
      simp [ψ, hEmptyNeUniv.symm]
    have hψ_atom : ∀ a : Audit.A4369.Atoms L,
        ψ ⟨{a}, Or.inl (Set.isAtom_singleton a)⟩ = ⟨a.1, Or.inr (Or.inr a.2)⟩ := by
      intro a
      have hne0 : ({a} : P) ≠ ⊥ := Set.singleton_ne_empty a
      have hne1 : ({a} : P) ≠ ⊤ := hSingNeUniv a
      simp only [ψ, hne0, hne1, ↓reduceDIte]
      apply Subtype.ext
      change (atomOfSingleton ({a} : P) (Set.isAtom_singleton a)).1 = a.1
      rw [atomOfSingleton_singleton]
    have hψφ : ∀ x, ψ (φ x) = x := by
      rintro ⟨x, hx⟩
      rcases hx with rfl | rfl | ha
      · rw [hφ_bot, hψ_bot]
      · rw [hφ_top, hψ_top]
      · rw [hφ_atom ⟨x, ha⟩, hψ_atom ⟨x, ha⟩]
    have hφψ : ∀ s, φ (ψ s) = s := by
      rintro ⟨s, hs⟩
      rcases hs with ha | rfl | rfl
      · obtain ⟨a, rfl⟩ := Set.isAtom_iff.mp ha
        rw [hψ_atom a, hφ_atom a]
      · rw [hψ_bot, hφ_bot]
      · rw [hψ_top, hφ_top]
    have hφ_le : ∀ x y, (φ x).1 ≤ (φ y).1 ↔ x.1 ≤ y.1 := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      rcases hx with rfl | rfl | hxa <;> rcases hy with rfl | rfl | hya
      · simp [hφ_bot]
      · simp [hφ_bot, hφ_top]
      · simp [hφ_bot, hφ_atom ⟨y, hya⟩]
      · rw [hφ_top, hφ_bot]
        simp [top_le_iff, hbtL.symm, hEmptyNeUniv.symm]
      · simp [hφ_top]
      · rw [hφ_top, hφ_atom ⟨y, hya⟩]
        constructor
        · intro hle
          exact absurd (top_unique hle) (hSingNeUniv ⟨y, hya⟩)
        · intro hle
          exact absurd (top_unique hle) (atom_ne_top_of_size2 h2 hya)
      · rw [hφ_atom ⟨x, hxa⟩, hφ_bot]
        constructor
        · intro hle
          exact absurd (le_bot_iff.mp hle) (Set.singleton_ne_empty (⟨x, hxa⟩ : Audit.A4369.Atoms L))
        · intro hle
          exact absurd (le_bot_iff.mp hle) hxa.1
      · simp [hφ_atom ⟨x, hxa⟩, hφ_top]
      · rw [hφ_atom ⟨x, hxa⟩, hφ_atom ⟨y, hya⟩]
        change ({⟨x, hxa⟩} : P) ⊆ {⟨y, hya⟩} ↔ x ≤ y
        rw [Set.singleton_subset_singleton]
        constructor
        · intro heq
          exact (congrArg Subtype.val heq).le
        · intro hle
          rcases lt_or_eq_of_le hle with hlt | rfl
          · exact absurd (hya.2 x hlt) hxa.1
          · rfl
    let TP : Audit.A4369s1.coreSet P → Audit.A4369s1.coreSet P → Audit.A4369s1.coreSet P :=
      fun u v => φ ⟨T (ψ u).1 (ψ v).1, hC _ (ψ u).2 _ (ψ v).2⟩
    have hNorm : Audit.A4369.NormOn (Audit.A4369.core L) T ↔ Audit.A4369s1.IsCoreTNorm TP := by
      constructor
      · rintro ⟨_, htop, hcomm, hmono, hassoc⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro u₁ u₂ v₁ v₂ hu hv
          have hu' : (ψ u₁).1 ≤ (ψ u₂).1 := (hφ_le (ψ u₁) (ψ u₂)).mp (by rwa [hφψ, hφψ])
          have hv' : (ψ v₁).1 ≤ (ψ v₂).1 := (hφ_le (ψ v₁) (ψ v₂)).mp (by rwa [hφψ, hφψ])
          rw [hφ_le]
          calc
            T (ψ u₁).1 (ψ v₁).1 ≤ T (ψ u₁).1 (ψ v₂).1 := hmono _ (ψ u₁).2 _ (ψ v₁).2 _ (ψ v₂).2 hv'
            _ = T (ψ v₂).1 (ψ u₁).1 := hcomm _ (ψ u₁).2 _ (ψ v₂).2
            _ ≤ T (ψ v₂).1 (ψ u₂).1 := hmono _ (ψ v₂).2 _ (ψ u₁).2 _ (ψ u₂).2 hu'
            _ = T (ψ u₂).1 (ψ v₂).1 := hcomm _ (ψ v₂).2 _ (ψ u₂).2
        · intro u v
          exact congrArg φ (Subtype.ext (hcomm _ (ψ u).2 _ (ψ v).2))
        · intro u v w
          have h1 : ψ (TP u v) = ⟨T (ψ u).1 (ψ v).1, hC _ (ψ u).2 _ (ψ v).2⟩ := hψφ _
          have h2' : ψ (TP v w) = ⟨T (ψ v).1 (ψ w).1, hC _ (ψ v).2 _ (ψ w).2⟩ := hψφ _
          exact congrArg φ (Subtype.ext (by
            change T (ψ (TP u v)).1 (ψ w).1 = T (ψ u).1 (ψ (TP v w)).1
            rw [h1, h2']
            exact hassoc _ (ψ u).2 _ (ψ v).2 _ (ψ w).2))
        · intro u
          have ht : ψ ⟨⊤, Or.inr (Or.inr rfl)⟩ = ⟨⊤, Or.inr (Or.inl rfl)⟩ := hψ_top
          change φ ⟨T (ψ u).1 (ψ ⟨⊤, Or.inr (Or.inr rfl)⟩).1, _⟩ = u
          have heq : (⟨T (ψ u).1 (ψ ⟨⊤, Or.inr (Or.inr rfl)⟩).1,
              hC _ (ψ u).2 _ (ψ ⟨⊤, Or.inr (Or.inr rfl)⟩).2⟩ : {x : L // x ∈ Audit.A4369.core L}) =
              ψ u := by
            apply Subtype.ext
            rw [ht]
            exact htop _ (ψ u).2
          rw [heq, hφψ]
      · rintro ⟨hmono, hcomm, hassoc, htop⟩
        refine ⟨hC, ?_, ?_, ?_, ?_⟩
        · intro x hx
          have h1 := htop (φ ⟨x, hx⟩)
          have h2' := congrArg (fun s => (ψ s).1) h1
          simp only [TP, hψφ, hψ_top] at h2'
          exact h2'
        · intro x hx y hy
          have h1 := hcomm (φ ⟨x, hx⟩) (φ ⟨y, hy⟩)
          have h2' := congrArg (fun s => (ψ s).1) h1
          simp only [TP, hψφ] at h2'
          exact h2'
        · intro x hx y hy z hz hyz
          have h1 := hmono (φ ⟨x, hx⟩) (φ ⟨x, hx⟩) (φ ⟨y, hy⟩) (φ ⟨z, hz⟩) le_rfl
            ((hφ_le ⟨y, hy⟩ ⟨z, hz⟩).mpr hyz)
          simp only [TP, hψφ] at h1
          exact (hφ_le _ _).mp h1
        · intro x hx y hy z hz
          have h1 := hassoc (φ ⟨x, hx⟩) (φ ⟨y, hy⟩) (φ ⟨z, hz⟩)
          have h2' := congrArg (fun s => (ψ s).1) h1
          simp only [TP, hψφ] at h2'
          exact h2'
    rw [hNorm, h P (isAtomistic_set _) TP]
    constructor
    · rintro ⟨β, hβ, hTP⟩
      refine ⟨{ a : Audit.A4369.Atoms L | ({a} : P) ∈ β }, ?_⟩
      intro x hx y hy
      have heq := congrArg (fun s => (ψ s).1) (congrFun (congrFun hTP (φ ⟨x, hx⟩)) (φ ⟨y, hy⟩))
      simp only [TP, hψφ] at heq
      rw [heq]
      unfold Audit.A4369s1.TAlpha Audit.A4369.basic
      have hBotNotβ : (⊥ : P) ∉ β := fun hm => (hβ ⊥ hm).1 rfl
      have hBotNotSup : ¬ Audit.A4369.Supports { a : Audit.A4369.Atoms L | ({a} : P) ∈ β } (⊥ : L) :=
        fun ⟨hbot, _⟩ => hbot.1 rfl
      rcases hx with rfl | rfl | hxa <;> rcases hy with rfl | rfl | hya
      · simp [hφ_bot, hψ_bot, hEmptyNeUniv, hbtL, hBotNotβ, hBotNotSup]
      · simp [hφ_bot, hφ_top, hψ_bot, hEmptyNeUniv]
      · simp [hφ_bot, hφ_atom ⟨y, hya⟩, hψ_bot, hEmptyNeUniv, hSingNeUniv,
          (hAtomL y hya).2, hbtL, (hAtomL y hya).1.symm, hBotNotβ, hBotNotSup]
      · simp [hφ_top, hφ_bot, hψ_bot]
      · simp [hφ_top, hψ_top]
      · simp [hφ_top, hφ_atom ⟨y, hya⟩, hψ_atom ⟨y, hya⟩]
      · have hne0 : (⟨{⟨x, hxa⟩}, Or.inl (Set.isAtom_singleton _)⟩ : Audit.A4369s1.coreSet P) ≠
            ⟨⊥, Or.inr (Or.inl rfl)⟩ := fun heq' =>
          Set.singleton_ne_empty (⟨x, hxa⟩ : Audit.A4369.Atoms L) (congrArg Subtype.val heq')
        simp [hφ_atom ⟨x, hxa⟩, hφ_bot, hψ_bot, hSingNeUniv, hEmptyNeUniv,
          (hAtomL x hxa).2, hbtL, (hAtomL x hxa).1, hne0]
      · simp [hφ_atom ⟨x, hxa⟩, hφ_top, hψ_atom ⟨x, hxa⟩, hSingNeUniv]
      · rw [hφ_atom ⟨x, hxa⟩, hφ_atom ⟨y, hya⟩]
        simp only [hSingNeUniv, (hAtomL x hxa).2, (hAtomL y hya).2, or_self, ↓reduceIte]
        have hcond : ((⟨{⟨x, hxa⟩}, Or.inl (Set.isAtom_singleton _)⟩ : Audit.A4369s1.coreSet P) =
              ⟨{⟨y, hya⟩}, Or.inl (Set.isAtom_singleton _)⟩ ∧ ({⟨x, hxa⟩} : P) ∈ β) ↔
            (x = y ∧ Audit.A4369.Supports { a : Audit.A4369.Atoms L | ({a} : P) ∈ β } x) := by
          constructor
          · rintro ⟨heq', hmem⟩
            have hxy : x = y := by
              have h1 := Set.singleton_injective (congrArg Subtype.val heq')
              exact congrArg Subtype.val h1
            exact ⟨hxy, hxa, hmem⟩
          · rintro ⟨rfl, _, hmem⟩
            exact ⟨rfl, hmem⟩
        by_cases hc : (⟨{⟨x, hxa⟩}, Or.inl (Set.isAtom_singleton _)⟩ : Audit.A4369s1.coreSet P) =
            ⟨{⟨y, hya⟩}, Or.inl (Set.isAtom_singleton _)⟩ ∧ ({⟨x, hxa⟩} : P) ∈ β
        · rw [if_pos hc, if_pos (hcond.mp hc), hψ_atom ⟨x, hxa⟩]
        · rw [if_neg hc, if_neg (mt hcond.mpr hc), hψ_bot]
    · rintro ⟨α, hSame⟩
      refine ⟨{ s : P | ∃ a ∈ α, s = {a} }, ?_, ?_⟩
      · rintro s ⟨a, _, rfl⟩
        exact Set.isAtom_singleton a
      · funext u v
        have hEq : TP u v = φ ⟨Audit.A4369.basic α (ψ u).1 (ψ v).1,
            basic_closedOn_core α _ (ψ u).2 _ (ψ v).2⟩ :=
          congrArg φ (Subtype.ext (hSame _ (ψ u).2 _ (ψ v).2))
        rw [hEq]
        unfold Audit.A4369.basic Audit.A4369s1.TAlpha
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        rcases hu with hua | rfl | rfl <;> rcases hv with hva | rfl | rfl
        · obtain ⟨a, rfl⟩ := Set.isAtom_iff.mp hua
          obtain ⟨b, rfl⟩ := Set.isAtom_iff.mp hva
          rw [hψ_atom a, hψ_atom b]
          simp only [(hAtomL a.1 a.2).2, (hAtomL b.1 b.2).2, or_self, ↓reduceIte, hSingNeUniv]
          have hcond : (a.1 = b.1 ∧ Audit.A4369.Supports α a.1) ↔
              ((⟨{a}, Or.inl (Set.isAtom_singleton a)⟩ : Audit.A4369s1.coreSet P) =
                ⟨{b}, Or.inl (Set.isAtom_singleton b)⟩ ∧
                ({a} : P) ∈ { s : P | ∃ c ∈ α, s = {c} }) := by
            constructor
            · rintro ⟨heq', _, hmem⟩
              have hab : a = b := Subtype.ext heq'
              subst hab
              exact ⟨rfl, ⟨a, hmem, rfl⟩⟩
            · rintro ⟨heq', ⟨c, hc, hsc⟩⟩
              have hab : a = b := Set.singleton_injective (congrArg Subtype.val heq')
              have hac : a = c := Set.singleton_injective hsc
              subst hac
              exact ⟨congrArg Subtype.val hab, a.2, hc⟩
          by_cases hc : a.1 = b.1 ∧ Audit.A4369.Supports α a.1
          · rw [if_pos (hcond.mp hc), ← hφ_atom a]
            exact congrArg φ (Subtype.ext (if_pos hc))
          · rw [if_neg (mt hcond.mpr hc), ← hφ_bot]
            exact congrArg φ (Subtype.ext (if_neg hc))
        · obtain ⟨a, rfl⟩ := Set.isAtom_iff.mp hua
          rw [hψ_atom a, hψ_bot]
          simp only [(hAtomL a.1 a.2).2, hbtL, or_self, ↓reduceIte, hSingNeUniv, hEmptyNeUniv,
            (hAtomL a.1 a.2).1, false_and]
          have hne : (⟨{a}, Or.inl (Set.isAtom_singleton a)⟩ : Audit.A4369s1.coreSet P) ≠
              ⟨⊥, Or.inr (Or.inl rfl)⟩ := fun heq =>
            Set.singleton_ne_empty a (congrArg Subtype.val heq)
          simp [hne, hφ_bot]
        · obtain ⟨a, rfl⟩ := Set.isAtom_iff.mp hua
          rw [hψ_atom a, hψ_top]
          simp only [or_true, ↓reduceIte, inf_top_eq, hSingNeUniv]
          exact hφ_atom a
        · obtain ⟨b, rfl⟩ := Set.isAtom_iff.mp hva
          rw [hψ_bot, hψ_atom b]
          simp only [hbtL, (hAtomL b.1 b.2).2, or_self, ↓reduceIte, hEmptyNeUniv, hSingNeUniv,
            (hAtomL b.1 b.2).1.symm, false_and]
          have hne : (⟨⊥, Or.inr (Or.inl rfl)⟩ : Audit.A4369s1.coreSet P) ≠
              ⟨{b}, Or.inl (Set.isAtom_singleton b)⟩ := fun heq =>
            Set.singleton_ne_empty b (congrArg Subtype.val heq).symm
          simp [hne, hφ_bot]
        · rw [hψ_bot]
          have hnot : ¬ Audit.A4369.Supports α (⊥ : L) := fun ⟨hbot, _⟩ => hbot.1 rfl
          have hnot' : (⊥ : P) ∉ { s : P | ∃ c ∈ α, s = {c} } := by
            rintro ⟨c, _, heq⟩
            exact Set.singleton_ne_empty c heq.symm
          simp only [hbtL, or_self, ↓reduceIte, hnot, and_false, hEmptyNeUniv, hnot']
          exact hφ_bot
        · rw [hψ_bot, hψ_top]
          simp only [or_true, ↓reduceIte, inf_top_eq, hEmptyNeUniv]
          exact hφ_bot
        · obtain ⟨b, rfl⟩ := Set.isAtom_iff.mp hva
          rw [hψ_top, hψ_atom b]
          simp only [true_or, ↓reduceIte, top_inf_eq]
          exact hφ_atom b
        · rw [hψ_top, hψ_bot]
          simp only [true_or, ↓reduceIte, top_inf_eq]
          exact hφ_bot
        · rw [hψ_top]
          simp only [true_or, ↓reduceIte, inf_top_eq]
          exact hφ_top
  · constructor
    · intro hN
      exact absurd hN.1 hC
    · rintro ⟨α, hSame⟩
      exfalso
      apply hC
      intro x hx y hy
      rw [hSame x hx y hy]
      exact basic_closedOn_core α x hx y hy

theorem solution : Audit.A4369.claim_1 ↔ Audit.A4369s1.claim_1 :=
  ⟨claim1_to_s1, s1_to_claim1⟩

end Sub.S6740
