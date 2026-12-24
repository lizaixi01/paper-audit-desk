import Mathlib
import Audit.A7415

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9671

lemma aux637_mk_comm {V : Type*} (a b : V) :
    Sym2.mk a b = Sym2.mk b a :=
  Sym2.eq_swap

lemma aux637_mk_inj {V : Type*} {a b c d : V}
    (h : Sym2.mk a b = Sym2.mk c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a = c ∨ a = d := by
    have hmem : a ∈ Sym2.mk c d := h ▸ by simp [Sym2.mem_iff]
    rwa [Sym2.mem_iff] at hmem
  have hb : b = c ∨ b = d := by
    have hmem : b ∈ Sym2.mk c d := h ▸ by simp [Sym2.mem_iff]
    rwa [Sym2.mem_iff] at hmem
  rcases ha with rfl | rfl
  · rcases hb with hb | hb
    · right
      have hd : d = a := by
        have hmem : d ∈ Sym2.mk a b := h.symm ▸ by simp [Sym2.mem_iff]
        rw [Sym2.mem_iff] at hmem
        rcases hmem with h1 | h1
        · exact h1
        · rw [hb] at h1
          exact h1
      exact ⟨hd.symm, hb⟩
    · exact Or.inl ⟨rfl, hb⟩
  · rcases hb with hb | hb
    · exact Or.inr ⟨rfl, hb⟩
    · left
      have hc : c = a := by
        have hmem : c ∈ Sym2.mk a b := h.symm ▸ by simp [Sym2.mem_iff]
        rw [Sym2.mem_iff] at hmem
        rcases hmem with h1 | h1
        · exact h1
        · rw [hb] at h1
          exact h1
      exact ⟨hc.symm, hb⟩

lemma aux637_mem_ends {V : Type*} [DecidableEq V] {M : Finset (Sym2 V)}
    {x : V} : x ∈ Audit.A7415.edgeEnds M ↔ ∃ e ∈ M, x ∈ e := by
  unfold Audit.A7415.edgeEnds
  simp [Finset.mem_biUnion]

lemma aux637_partner {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)}
    (hM : Audit.A7415.IsInducedMatching G M) {x : V}
    (hx : x ∈ Audit.A7415.edgeEnds M) :
    ∃ w, Sym2.mk x w ∈ M ∧ G.Adj x w ∧
      ∀ e ∈ M, x ∈ e → e = Sym2.mk x w := by
  obtain ⟨e, heM, hxe⟩ := aux637_mem_ends.mp hx
  obtain ⟨a, b, rfl⟩ := (Sym2.exists (f := fun z => z = e)).mp ⟨e, rfl⟩
  rw [Sym2.mem_iff] at hxe
  have hadj : G.Adj a b :=
    SimpleGraph.mem_edgeFinset.mp (hM.1 _ heM)
  rcases hxe with rfl | rfl
  · exact ⟨b, heM, hadj, fun e' he' hx' =>
      (hM.2.1 x hx).unique ⟨he', hx'⟩ ⟨heM, by simp [Sym2.mem_iff]⟩⟩
  · refine ⟨a, ?_, hadj.symm, fun e' he' hx' => ?_⟩
    · rwa [aux637_mk_comm]
    · have h := (hM.2.1 x hx).unique ⟨he', hx'⟩
        ⟨heM, by simp [Sym2.mem_iff]⟩
      rw [h, aux637_mk_comm]

lemma aux637_replace {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)}
    (hM : Audit.A7415.IsInducedMatching G M) {a w b : V}
    (haw : Sym2.mk a w ∈ M) (hab : G.Adj a b)
    (hb : b ∉ Audit.A7415.edgeEnds M)
    (hbna : ∀ y ∈ Audit.A7415.edgeEnds M, y ≠ a → y ≠ w → ¬ G.Adj b y) :
    Audit.A7415.IsInducedMatching G
        (insert (Sym2.mk a b) (M.erase (Sym2.mk a w))) ∧
      (insert (Sym2.mk a b) (M.erase (Sym2.mk a w))).card = M.card ∧
      a ∈ Audit.A7415.edgeEnds
        (insert (Sym2.mk a b) (M.erase (Sym2.mk a w))) ∧
      b ∈ Audit.A7415.edgeEnds
        (insert (Sym2.mk a b) (M.erase (Sym2.mk a w))) ∧
      Sym2.mk a b ∈ insert (Sym2.mk a b) (M.erase (Sym2.mk a w)) := by
  have haends : a ∈ Audit.A7415.edgeEnds M :=
    aux637_mem_ends.mpr ⟨Sym2.mk a w, haw, by simp [Sym2.mem_iff]⟩
  have hwends : w ∈ Audit.A7415.edgeEnds M :=
    aux637_mem_ends.mpr ⟨Sym2.mk a w, haw, by simp [Sym2.mem_iff]⟩
  have hawadj : G.Adj a w :=
    SimpleGraph.mem_edgeFinset.mp (hM.1 _ haw)
  have hane : a ≠ w := hawadj.ne
  have habne : a ≠ b := hab.ne
  have hbw : b ≠ w := fun h => hb (h ▸ hwends)
  have hnew_notin : Sym2.mk a b ∉ M := fun h =>
    hb (aux637_mem_ends.mpr ⟨Sym2.mk a b, h, by simp [Sym2.mem_iff]⟩)
  have hnew_ne : Sym2.mk a b ≠ Sym2.mk a w := by
    intro h
    have h := aux637_mk_inj h
    rcases h with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact hbw h2
    · exact hane h1
  set M' := insert (Sym2.mk a b) (M.erase (Sym2.mk a w)) with hM'
  have hends' : ∀ x : V, x ∈ Audit.A7415.edgeEnds M' ↔
      x = a ∨ x = b ∨ (x ∈ Audit.A7415.edgeEnds M ∧ x ≠ w) := by
    intro x
    constructor
    · intro hx
      obtain ⟨e, heM', hxe⟩ := aux637_mem_ends.mp hx
      rw [hM', Finset.mem_insert] at heM'
      rcases heM' with rfl | he
      · rw [Sym2.mem_iff] at hxe
        rcases hxe with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · have heM : e ∈ M := Finset.mem_of_mem_erase he
        have hene : e ≠ Sym2.mk a w := (Finset.mem_erase.mp he).1
        refine Or.inr (Or.inr ⟨aux637_mem_ends.mpr ⟨e, heM, hxe⟩, ?_⟩)
        intro hxw
        rw [hxw] at hxe
        obtain ⟨w', -, -, huniq⟩ := aux637_partner hM hwends
        have h1 := huniq e heM hxe
        have h2 : Sym2.mk w w' = Sym2.mk a w :=
          (huniq (Sym2.mk a w) haw (by simp [Sym2.mem_iff])).symm
        exact hene (h1.trans h2)
    · rintro (rfl | rfl | ⟨hx, hxw⟩)
      · exact aux637_mem_ends.mpr
          ⟨Sym2.mk x b, Finset.mem_insert_self _ _, by simp [Sym2.mem_iff]⟩
      · exact aux637_mem_ends.mpr
          ⟨Sym2.mk a x, Finset.mem_insert_self _ _, by simp [Sym2.mem_iff]⟩
      · by_cases hxa : x = a
        · rw [hxa]
          exact aux637_mem_ends.mpr
            ⟨Sym2.mk a b, Finset.mem_insert_self _ _, by simp [Sym2.mem_iff]⟩
        · obtain ⟨w', hw'M, -, -⟩ := aux637_partner hM hx
          refine aux637_mem_ends.mpr ⟨Sym2.mk x w', ?_, by simp [Sym2.mem_iff]⟩
          rw [hM', Finset.mem_insert]
          refine Or.inr (Finset.mem_erase.mpr ⟨?_, hw'M⟩)
          intro h
          have h := aux637_mk_inj h
          rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact hxa h1
          · exact hxw h1
  have hcard : M'.card = M.card := by
    rw [hM', Finset.card_insert_of_notMem]
    · rw [Finset.card_erase_of_mem haw]
      have hpos : 0 < M.card := Finset.card_pos.mpr ⟨Sym2.mk a w, haw⟩
      omega
    · simp [Finset.mem_erase, hnew_notin]
  refine ⟨⟨?_, ?_, ?_⟩, hcard, ?_, ?_, Finset.mem_insert_self _ _⟩
  · intro e he
    rw [hM', Finset.mem_insert] at he
    rcases he with rfl | he
    · rw [SimpleGraph.mem_edgeFinset]
      exact hab
    · exact hM.1 e (Finset.mem_of_mem_erase he)
  · intro x hx
    rw [hends'] at hx
    rcases hx with rfl | rfl | ⟨hxM, hxw⟩
    · refine ⟨Sym2.mk x b, ⟨Finset.mem_insert_self _ _, by simp [Sym2.mem_iff]⟩,
        ?_⟩
      rintro e ⟨heM', hxe⟩
      rw [hM', Finset.mem_insert] at heM'
      rcases heM' with rfl | he
      · rfl
      · have heM : e ∈ M := Finset.mem_of_mem_erase he
        obtain ⟨w', -, -, huniq⟩ := aux637_partner hM haends
        have h1 := huniq e heM hxe
        have h2 : Sym2.mk x w = Sym2.mk x w' :=
          huniq (Sym2.mk x w) haw (by simp [Sym2.mem_iff])
        exact absurd (h1.trans h2.symm) (Finset.mem_erase.mp he).1
    · refine ⟨Sym2.mk a x, ⟨Finset.mem_insert_self _ _, by simp [Sym2.mem_iff]⟩,
        ?_⟩
      rintro e ⟨heM', hxe⟩
      rw [hM', Finset.mem_insert] at heM'
      rcases heM' with rfl | he
      · rfl
      · exact absurd (aux637_mem_ends.mpr
          ⟨e, Finset.mem_of_mem_erase he, hxe⟩) hb
    · by_cases hxa : x = a
      · rw [hxa] at hxM ⊢
        refine ⟨Sym2.mk a b,
          ⟨Finset.mem_insert_self _ _, by simp [Sym2.mem_iff]⟩, ?_⟩
        rintro e ⟨heM', hxe⟩
        rw [hM', Finset.mem_insert] at heM'
        rcases heM' with rfl | he
        · rfl
        · have heM : e ∈ M := Finset.mem_of_mem_erase he
          obtain ⟨w', -, -, huniq⟩ := aux637_partner hM haends
          have h1 := huniq e heM hxe
          have h2 : Sym2.mk a w = Sym2.mk a w' :=
            huniq (Sym2.mk a w) haw (by simp [Sym2.mem_iff])
          exact absurd (h1.trans h2.symm) (Finset.mem_erase.mp he).1
      · obtain ⟨w', hw'M, -, huniq⟩ := aux637_partner hM hxM
        have hene : Sym2.mk x w' ≠ Sym2.mk a w := by
          intro h
          have h := aux637_mk_inj h
          rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact hxa h1
          · exact hxw h1
        refine ⟨Sym2.mk x w', ⟨?_, by simp [Sym2.mem_iff]⟩, ?_⟩
        · rw [hM', Finset.mem_insert]
          exact Or.inr (Finset.mem_erase.mpr ⟨hene, hw'M⟩)
        · rintro e ⟨heM', hxe⟩
          rw [hM', Finset.mem_insert] at heM'
          rcases heM' with rfl | he
          · rw [Sym2.mem_iff] at hxe
            rcases hxe with h1 | h1
            · exact absurd h1 hxa
            · exact absurd (h1 ▸ hxM) hb
          · exact huniq e (Finset.mem_of_mem_erase he) hxe
  · intro x hx y hy hadjxy
    rw [hends'] at hx hy
    have hxM : x = b ∨ x ∈ Audit.A7415.edgeEnds M := by
      rcases hx with rfl | rfl | ⟨h, -⟩
      · exact Or.inr haends
      · exact Or.inl rfl
      · exact Or.inr h
    have hyM : y = b ∨ y ∈ Audit.A7415.edgeEnds M := by
      rcases hy with rfl | rfl | ⟨h, -⟩
      · exact Or.inr haends
      · exact Or.inl rfl
      · exact Or.inr h
    have hxw : x ≠ w := by
      rcases hx with rfl | rfl | ⟨-, h⟩
      · exact hane
      · exact hbw
      · exact h
    have hyw : y ≠ w := by
      rcases hy with rfl | rfl | ⟨-, h⟩
      · exact hane
      · exact hbw
      · exact h
    rcases hxM with rfl | hxM
    · rcases hyM with rfl | hyM
      · exact absurd hadjxy G.irrefl
      · by_cases hya : y = a
        · subst hya
          rw [aux637_mk_comm]
          exact Finset.mem_insert_self _ _
        · exact absurd hadjxy (hbna y hyM hya hyw)
    · rcases hyM with rfl | hyM
      · by_cases hxa : x = a
        · subst hxa
          exact Finset.mem_insert_self _ _
        · exact absurd hadjxy.symm (hbna x hxM hxa hxw)
      · have hmem : Sym2.mk x y ∈ M := hM.2.2 x hxM y hyM hadjxy
        rw [hM', Finset.mem_insert]
        refine Or.inr (Finset.mem_erase.mpr ⟨?_, hmem⟩)
        intro h
        have h := aux637_mk_inj h
        rcases h with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact hyw h2
        · exact hxw h1
  · exact (hends' a).mpr (Or.inl rfl)
  · exact (hends' b).mpr (Or.inr (Or.inl rfl))

lemma aux637_add {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)}
    (hM : Audit.A7415.IsInducedMatching G M) {a b : V}
    (hab : G.Adj a b) (ha : a ∉ Audit.A7415.edgeEnds M)
    (hb : b ∉ Audit.A7415.edgeEnds M)
    (hna : ∀ y ∈ Audit.A7415.edgeEnds M, ¬ G.Adj a y ∧ ¬ G.Adj b y) :
    Audit.A7415.IsInducedMatching G (insert (Sym2.mk a b) M) ∧
      (insert (Sym2.mk a b) M).card = M.card + 1 ∧
      Sym2.mk a b ∈ insert (Sym2.mk a b) M := by
  have hnew_notin : Sym2.mk a b ∉ M := fun h =>
    ha (aux637_mem_ends.mpr ⟨Sym2.mk a b, h, by simp [Sym2.mem_iff]⟩)
  set M' := insert (Sym2.mk a b) M with hM'
  have hends' : ∀ x : V, x ∈ Audit.A7415.edgeEnds M' ↔
      x = a ∨ x = b ∨ x ∈ Audit.A7415.edgeEnds M := by
    intro x
    constructor
    · intro hx
      obtain ⟨e, heM', hxe⟩ := aux637_mem_ends.mp hx
      rw [hM', Finset.mem_insert] at heM'
      rcases heM' with rfl | he
      · rw [Sym2.mem_iff] at hxe
        rcases hxe with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (aux637_mem_ends.mpr ⟨e, he, hxe⟩))
    · rintro (rfl | rfl | hx)
      · exact aux637_mem_ends.mpr
          ⟨Sym2.mk x b, Finset.mem_insert_self _ _, by simp [Sym2.mem_iff]⟩
      · exact aux637_mem_ends.mpr
          ⟨Sym2.mk a x, Finset.mem_insert_self _ _, by simp [Sym2.mem_iff]⟩
      · obtain ⟨e, heM, hxe⟩ := aux637_mem_ends.mp hx
        exact aux637_mem_ends.mpr ⟨e, Finset.mem_insert_of_mem heM, hxe⟩
  refine ⟨⟨?_, ?_, ?_⟩, Finset.card_insert_of_notMem hnew_notin,
    Finset.mem_insert_self _ _⟩
  · intro e he
    rw [hM', Finset.mem_insert] at he
    rcases he with rfl | he
    · rw [SimpleGraph.mem_edgeFinset]
      exact hab
    · exact hM.1 e he
  · intro x hx
    rw [hends'] at hx
    rcases hx with rfl | rfl | hxM
    · refine ⟨Sym2.mk x b, ⟨Finset.mem_insert_self _ _, by simp [Sym2.mem_iff]⟩,
        ?_⟩
      rintro e ⟨heM', hxe⟩
      rw [hM', Finset.mem_insert] at heM'
      rcases heM' with rfl | he
      · rfl
      · exact absurd (aux637_mem_ends.mpr ⟨e, he, hxe⟩) ha
    · refine ⟨Sym2.mk a x, ⟨Finset.mem_insert_self _ _, by simp [Sym2.mem_iff]⟩,
        ?_⟩
      rintro e ⟨heM', hxe⟩
      rw [hM', Finset.mem_insert] at heM'
      rcases heM' with rfl | he
      · rfl
      · exact absurd (aux637_mem_ends.mpr ⟨e, he, hxe⟩) hb
    · obtain ⟨w, hwM, -, huniq⟩ := aux637_partner hM hxM
      refine ⟨Sym2.mk x w, ⟨Finset.mem_insert_of_mem hwM, by simp [Sym2.mem_iff]⟩,
        ?_⟩
      rintro e ⟨heM', hxe⟩
      rw [hM', Finset.mem_insert] at heM'
      rcases heM' with rfl | he
      · rw [Sym2.mem_iff] at hxe
        rcases hxe with rfl | rfl
        · exact absurd hxM ha
        · exact absurd hxM hb
      · exact huniq e he hxe
  · intro x hx y hy hadjxy
    rw [hends'] at hx hy
    rcases hx with rfl | rfl | hxM
    · rcases hy with rfl | rfl | hyM
      · exact absurd hadjxy G.irrefl
      · exact Finset.mem_insert_self _ _
      · exact absurd hadjxy (hna y hyM).1
    · rcases hy with rfl | rfl | hyM
      · rw [aux637_mk_comm]
        exact Finset.mem_insert_self _ _
      · exact absurd hadjxy G.irrefl
      · exact absurd hadjxy (hna y hyM).2
    · rcases hy with rfl | rfl | hyM
      · exact absurd hadjxy.symm (hna x hxM).1
      · exact absurd hadjxy.symm (hna x hxM).2
      · exact Finset.mem_insert_of_mem (hM.2.2 x hxM y hyM hadjxy)

lemma aux637_exists_max {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ M : Finset (Sym2 V), Audit.A7415.IsMaximumInducedMatching G M := by
  classical
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun M : Finset (Sym2 V) =>
      Audit.A7415.IsInducedMatching G M) Finset.card
    ⟨∅, by simp [Audit.A7415.IsInducedMatching, Audit.A7415.edgeEnds]⟩
  rw [Finset.mem_filter] at hM
  exact ⟨M, hM.2, fun M' hM' => hmax M'
    (Finset.mem_filter.mpr ⟨Finset.mem_univ M', hM'⟩)⟩

lemma aux637_replace_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)}
    (hM : Audit.A7415.IsInducedMatching G M) {a d b c : V}
    (had : Sym2.mk a d ∈ M) (hbc : G.Adj b c)
    (hb : b ∉ Audit.A7415.edgeEnds M) (hc : c ∉ Audit.A7415.edgeEnds M)
    (hbna : ∀ y ∈ Audit.A7415.edgeEnds M, y ≠ a → y ≠ d →
      ¬ G.Adj b y ∧ ¬ G.Adj c y) :
    Audit.A7415.IsInducedMatching G
        (insert (Sym2.mk b c) (M.erase (Sym2.mk a d))) ∧
      (insert (Sym2.mk b c) (M.erase (Sym2.mk a d))).card = M.card ∧
      Sym2.mk b c ∈ insert (Sym2.mk b c) (M.erase (Sym2.mk a d)) := by
  have haends : a ∈ Audit.A7415.edgeEnds M :=
    aux637_mem_ends.mpr ⟨Sym2.mk a d, had, by simp [Sym2.mem_iff]⟩
  have hdends : d ∈ Audit.A7415.edgeEnds M :=
    aux637_mem_ends.mpr ⟨Sym2.mk a d, had, by simp [Sym2.mem_iff]⟩
  have hnew_notin : Sym2.mk b c ∉ M := fun h =>
    hb (aux637_mem_ends.mpr ⟨Sym2.mk b c, h, by simp [Sym2.mem_iff]⟩)
  set M' := insert (Sym2.mk b c) (M.erase (Sym2.mk a d)) with hM'
  have hends' : ∀ x : V, x ∈ Audit.A7415.edgeEnds M' ↔
      x = b ∨ x = c ∨
        (x ∈ Audit.A7415.edgeEnds M ∧ x ≠ a ∧ x ≠ d) := by
    intro x
    constructor
    · intro hx
      obtain ⟨e, heM', hxe⟩ := aux637_mem_ends.mp hx
      rw [hM', Finset.mem_insert] at heM'
      rcases heM' with rfl | he
      · rw [Sym2.mem_iff] at hxe
        rcases hxe with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · have heM : e ∈ M := Finset.mem_of_mem_erase he
        have hene : e ≠ Sym2.mk a d := (Finset.mem_erase.mp he).1
        refine Or.inr (Or.inr
          ⟨aux637_mem_ends.mpr ⟨e, heM, hxe⟩, ?_, ?_⟩)
        · intro hxa
          rw [hxa] at hxe
          obtain ⟨w', -, -, huniq⟩ := aux637_partner hM haends
          have h1 := huniq e heM hxe
          have h2 : Sym2.mk a w' = Sym2.mk a d :=
            (huniq (Sym2.mk a d) had (by simp [Sym2.mem_iff])).symm
          exact hene (h1.trans h2)
        · intro hxd
          rw [hxd] at hxe
          obtain ⟨w', -, -, huniq⟩ := aux637_partner hM hdends
          have h1 := huniq e heM hxe
          have h2 : Sym2.mk d w' = Sym2.mk a d :=
            (huniq (Sym2.mk a d) had (by simp [Sym2.mem_iff])).symm
          exact hene (h1.trans h2)
    · rintro (rfl | rfl | ⟨hx, hxa, hxd⟩)
      · exact aux637_mem_ends.mpr
          ⟨Sym2.mk x c, Finset.mem_insert_self _ _, by simp [Sym2.mem_iff]⟩
      · exact aux637_mem_ends.mpr
          ⟨Sym2.mk b x, Finset.mem_insert_self _ _, by simp [Sym2.mem_iff]⟩
      · obtain ⟨w', hw'M, -, -⟩ := aux637_partner hM hx
        refine aux637_mem_ends.mpr ⟨Sym2.mk x w', ?_, by simp [Sym2.mem_iff]⟩
        rw [hM', Finset.mem_insert]
        refine Or.inr (Finset.mem_erase.mpr ⟨?_, hw'M⟩)
        intro h
        have h := aux637_mk_inj h
        rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hxa h1
        · exact hxd h1
  have hcard : M'.card = M.card := by
    rw [hM', Finset.card_insert_of_notMem]
    · rw [Finset.card_erase_of_mem had]
      have hpos : 0 < M.card := Finset.card_pos.mpr ⟨Sym2.mk a d, had⟩
      omega
    · simp [Finset.mem_erase, hnew_notin]
  refine ⟨⟨?_, ?_, ?_⟩, hcard, Finset.mem_insert_self _ _⟩
  · intro e he
    rw [hM', Finset.mem_insert] at he
    rcases he with rfl | he
    · rw [SimpleGraph.mem_edgeFinset]
      exact hbc
    · exact hM.1 e (Finset.mem_of_mem_erase he)
  · intro x hx
    rw [hends'] at hx
    rcases hx with rfl | rfl | ⟨hxM, hxa, hxd⟩
    · refine ⟨Sym2.mk x c, ⟨Finset.mem_insert_self _ _, by simp [Sym2.mem_iff]⟩,
        ?_⟩
      rintro e ⟨heM', hxe⟩
      rw [hM', Finset.mem_insert] at heM'
      rcases heM' with rfl | he
      · rfl
      · exact absurd (aux637_mem_ends.mpr
          ⟨e, Finset.mem_of_mem_erase he, hxe⟩) hb
    · refine ⟨Sym2.mk b x, ⟨Finset.mem_insert_self _ _, by simp [Sym2.mem_iff]⟩,
        ?_⟩
      rintro e ⟨heM', hxe⟩
      rw [hM', Finset.mem_insert] at heM'
      rcases heM' with rfl | he
      · rfl
      · exact absurd (aux637_mem_ends.mpr
          ⟨e, Finset.mem_of_mem_erase he, hxe⟩) hc
    · obtain ⟨w', hw'M, -, huniq⟩ := aux637_partner hM hxM
      have hene : Sym2.mk x w' ≠ Sym2.mk a d := by
        intro h
        have h := aux637_mk_inj h
        rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hxa h1
        · exact hxd h1
      refine ⟨Sym2.mk x w', ⟨?_, by simp [Sym2.mem_iff]⟩, ?_⟩
      · rw [hM', Finset.mem_insert]
        exact Or.inr (Finset.mem_erase.mpr ⟨hene, hw'M⟩)
      · rintro e ⟨heM', hxe⟩
        rw [hM', Finset.mem_insert] at heM'
        rcases heM' with rfl | he
        · rw [Sym2.mem_iff] at hxe
          rcases hxe with rfl | rfl
          · exact absurd hxM hb
          · exact absurd hxM hc
        · exact huniq e (Finset.mem_of_mem_erase he) hxe
  · intro x hx y hy hadjxy
    rw [hends'] at hx hy
    have hxM : x = b ∨ x = c ∨ x ∈ Audit.A7415.edgeEnds M := by
      rcases hx with rfl | rfl | ⟨h, -, -⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)
    have hyM : y = b ∨ y = c ∨ y ∈ Audit.A7415.edgeEnds M := by
      rcases hy with rfl | rfl | ⟨h, -, -⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)
    have hxa : x ≠ a ∧ x ≠ d := by
      rcases hx with rfl | rfl | ⟨-, h1, h2⟩
      · exact ⟨fun h => hb (h ▸ haends), fun h => hb (h ▸ hdends)⟩
      · exact ⟨fun h => hc (h ▸ haends), fun h => hc (h ▸ hdends)⟩
      · exact ⟨h1, h2⟩
    have hya : y ≠ a ∧ y ≠ d := by
      rcases hy with rfl | rfl | ⟨-, h1, h2⟩
      · exact ⟨fun h => hb (h ▸ haends), fun h => hb (h ▸ hdends)⟩
      · exact ⟨fun h => hc (h ▸ haends), fun h => hc (h ▸ hdends)⟩
      · exact ⟨h1, h2⟩
    rcases hxM with rfl | rfl | hxM
    · rcases hyM with rfl | rfl | hyM
      · exact absurd hadjxy G.irrefl
      · exact Finset.mem_insert_self _ _
      · exact absurd hadjxy (hbna y hyM hya.1 hya.2).1
    · rcases hyM with rfl | rfl | hyM
      · rw [aux637_mk_comm]
        exact Finset.mem_insert_self _ _
      · exact absurd hadjxy G.irrefl
      · exact absurd hadjxy (hbna y hyM hya.1 hya.2).2
    · rcases hyM with rfl | rfl | hyM
      · exact absurd hadjxy.symm (hbna x hxM hxa.1 hxa.2).1
      · exact absurd hadjxy.symm (hbna x hxM hxa.1 hxa.2).2
      · have hmem : Sym2.mk x y ∈ M := hM.2.2 x hxM y hyM hadjxy
        rw [hM', Finset.mem_insert]
        refine Or.inr (Finset.mem_erase.mpr ⟨?_, hmem⟩)
        intro h
        have h := aux637_mk_inj h
        rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hxa.1 h1
        · exact hxa.2 h1

theorem prove_claim_3 : Audit.A7415.claim_3 := by
  intro V _ _ G _ u₀ u₁ u₂ u₃ hcycle
  obtain ⟨hadj01, hadj12, hadj23, hadj30, hne02, hne13, -, hdeg1, hdeg2, -⟩ :=
    hcycle
  have hnbr1 : ∀ y : V, G.Adj u₁ y → y = u₀ ∨ y = u₂ := by
    have hsub : ({u₀, u₂} : Finset V) ⊆ Audit.A7415.nbrs G u₁ := by
      intro y hy
      rw [Finset.mem_insert, Finset.mem_singleton] at hy
      unfold Audit.A7415.nbrs
      rw [SimpleGraph.mem_neighborFinset]
      rcases hy with rfl | rfl
      · exact hadj01.symm
      · exact hadj12
    have hcard : (Audit.A7415.nbrs G u₁).card ≤ ({u₀, u₂} : Finset V).card := by
      have hpair : ({u₀, u₂} : Finset V).card = 2 := Finset.card_pair hne02
      unfold Audit.A7415.deg at hdeg1
      omega
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    intro y hy
    have hymem : y ∈ Audit.A7415.nbrs G u₁ := by
      unfold Audit.A7415.nbrs
      rw [SimpleGraph.mem_neighborFinset]
      exact hy
    rw [← heq, Finset.mem_insert, Finset.mem_singleton] at hymem
    exact hymem
  have hnbr2 : ∀ y : V, G.Adj u₂ y → y = u₁ ∨ y = u₃ := by
    have hsub : ({u₁, u₃} : Finset V) ⊆ Audit.A7415.nbrs G u₂ := by
      intro y hy
      rw [Finset.mem_insert, Finset.mem_singleton] at hy
      unfold Audit.A7415.nbrs
      rw [SimpleGraph.mem_neighborFinset]
      rcases hy with rfl | rfl
      · exact hadj12.symm
      · exact hadj23
    have hcard : (Audit.A7415.nbrs G u₂).card ≤ ({u₁, u₃} : Finset V).card := by
      have hpair : ({u₁, u₃} : Finset V).card = 2 := Finset.card_pair hne13
      unfold Audit.A7415.deg at hdeg2
      omega
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    intro y hy
    have hymem : y ∈ Audit.A7415.nbrs G u₂ := by
      unfold Audit.A7415.nbrs
      rw [SimpleGraph.mem_neighborFinset]
      exact hy
    rw [← heq, Finset.mem_insert, Finset.mem_singleton] at hymem
    exact hymem
  -- If a maximum induced matching covers u₁, one containing u₁u₂ exists.
  have hcover1 : ∀ M : Finset (Sym2 V),
      Audit.A7415.IsMaximumInducedMatching G M →
      u₁ ∈ Audit.A7415.edgeEnds M →
      ∃ M' : Finset (Sym2 V), Audit.A7415.IsMaximumInducedMatching G M' ∧
        Sym2.mk u₁ u₂ ∈ M' := by
    intro M hMmax h1ends
    obtain ⟨hMind, hMcard⟩ := hMmax
    by_cases hmem : Sym2.mk u₁ u₂ ∈ M
    · exact ⟨M, ⟨hMind, hMcard⟩, hmem⟩
    obtain ⟨w, hwM, hadj1w, -⟩ := aux637_partner hMind h1ends
    have hw0 : w = u₀ := by
      rcases hnbr1 w hadj1w with rfl | rfl
      · rfl
      · exact absurd hwM hmem
    rw [hw0] at hwM
    have h0ends : u₀ ∈ Audit.A7415.edgeEnds M :=
      aux637_mem_ends.mpr ⟨Sym2.mk u₁ u₀, hwM, by simp [Sym2.mem_iff]⟩
    have h03notin : Sym2.mk u₀ u₃ ∉ M := by
      intro h03
      obtain ⟨w', -, -, huniq⟩ := aux637_partner hMind h0ends
      have h1 : Sym2.mk u₀ u₁ = Sym2.mk u₀ w' :=
        huniq (Sym2.mk u₀ u₁) (by rw [aux637_mk_comm]; exact hwM)
          (by simp [Sym2.mem_iff])
      have h2 : Sym2.mk u₀ u₃ = Sym2.mk u₀ w' :=
        huniq (Sym2.mk u₀ u₃) h03 (by simp [Sym2.mem_iff])
      have h3 : Sym2.mk u₀ u₁ = Sym2.mk u₀ u₃ := h1.trans h2.symm
      have h3 := aux637_mk_inj h3
      rcases h3 with ⟨-, h4⟩ | ⟨h4, h5⟩
      · exact hne13 h4
      · exact hadj01.ne h5.symm
    have h2not : u₂ ∉ Audit.A7415.edgeEnds M := by
      intro h2ends
      obtain ⟨w2, hw2M, hadj2w2, -⟩ := aux637_partner hMind h2ends
      have hw23 : w2 = u₃ := by
        rcases hnbr2 w2 hadj2w2 with rfl | rfl
        · exact absurd (by rwa [aux637_mk_comm] at hw2M) hmem
        · rfl
      rw [hw23] at hw2M
      have h3ends : u₃ ∈ Audit.A7415.edgeEnds M :=
        aux637_mem_ends.mpr ⟨Sym2.mk u₂ u₃, hw2M, by simp [Sym2.mem_iff]⟩
      exact h03notin (hMind.2.2 u₀ h0ends u₃ h3ends hadj30.symm)
    have h3not : u₃ ∉ Audit.A7415.edgeEnds M := fun h3ends =>
      h03notin (hMind.2.2 u₀ h0ends u₃ h3ends hadj30.symm)
    have hbna : ∀ y ∈ Audit.A7415.edgeEnds M, y ≠ u₁ → y ≠ u₀ →
        ¬ G.Adj u₂ y := by
      intro y hyends hy1 _ hadj
      rcases hnbr2 y hadj with rfl | rfl
      · exact hy1 rfl
      · exact h3not hyends
    obtain ⟨hMind', hcard', -, -, hmem'⟩ :=
      aux637_replace hMind hwM hadj12 h2not hbna
    exact ⟨insert (Sym2.mk u₁ u₂) (M.erase (Sym2.mk u₁ u₀)),
      ⟨hMind', fun M'' hM'' => hcard' ▸ hMcard M'' hM''⟩, hmem'⟩
  -- Symmetric statement for u₂.
  have hcover2 : ∀ M : Finset (Sym2 V),
      Audit.A7415.IsMaximumInducedMatching G M →
      u₂ ∈ Audit.A7415.edgeEnds M →
      ∃ M' : Finset (Sym2 V), Audit.A7415.IsMaximumInducedMatching G M' ∧
        Sym2.mk u₁ u₂ ∈ M' := by
    intro M hMmax h2ends
    obtain ⟨hMind, hMcard⟩ := hMmax
    by_cases hmem : Sym2.mk u₁ u₂ ∈ M
    · exact ⟨M, ⟨hMind, hMcard⟩, hmem⟩
    obtain ⟨w, hwM, hadj2w, -⟩ := aux637_partner hMind h2ends
    have hw3 : w = u₃ := by
      rcases hnbr2 w hadj2w with rfl | rfl
      · exact absurd (by rwa [aux637_mk_comm] at hwM) hmem
      · rfl
    rw [hw3] at hwM
    have h3ends : u₃ ∈ Audit.A7415.edgeEnds M :=
      aux637_mem_ends.mpr ⟨Sym2.mk u₂ u₃, hwM, by simp [Sym2.mem_iff]⟩
    have h30notin : Sym2.mk u₃ u₀ ∉ M := by
      intro h30
      obtain ⟨w', -, -, huniq⟩ := aux637_partner hMind h3ends
      have h1 : Sym2.mk u₃ u₂ = Sym2.mk u₃ w' :=
        huniq (Sym2.mk u₃ u₂) (by rw [aux637_mk_comm]; exact hwM)
          (by simp [Sym2.mem_iff])
      have h2 : Sym2.mk u₃ u₀ = Sym2.mk u₃ w' :=
        huniq (Sym2.mk u₃ u₀) h30 (by simp [Sym2.mem_iff])
      have h3 : Sym2.mk u₃ u₂ = Sym2.mk u₃ u₀ := h1.trans h2.symm
      have h3 := aux637_mk_inj h3
      rcases h3 with ⟨-, h4⟩ | ⟨h4, h5⟩
      · exact hne02 h4.symm
      · exact hadj23.ne h5
    have h1not : u₁ ∉ Audit.A7415.edgeEnds M := by
      intro h1ends
      obtain ⟨w1, hw1M, hadj1w1, -⟩ := aux637_partner hMind h1ends
      have hw10 : w1 = u₀ := by
        rcases hnbr1 w1 hadj1w1 with rfl | rfl
        · rfl
        · exact absurd hw1M hmem
      rw [hw10] at hw1M
      have h0ends : u₀ ∈ Audit.A7415.edgeEnds M :=
        aux637_mem_ends.mpr ⟨Sym2.mk u₁ u₀, hw1M, by simp [Sym2.mem_iff]⟩
      exact h30notin (hMind.2.2 u₃ h3ends u₀ h0ends hadj30)
    have h0not : u₀ ∉ Audit.A7415.edgeEnds M := fun h0ends =>
      h30notin (hMind.2.2 u₃ h3ends u₀ h0ends hadj30)
    have hbna : ∀ y ∈ Audit.A7415.edgeEnds M, y ≠ u₂ → y ≠ u₃ →
        ¬ G.Adj u₁ y := by
      intro y hyends hy2 _ hadj
      rcases hnbr1 y hadj with rfl | rfl
      · exact h0not hyends
      · exact hy2 rfl
    obtain ⟨hMind', hcard', -, -, hmem'⟩ :=
      aux637_replace hMind hwM hadj12.symm h1not hbna
    refine ⟨insert (Sym2.mk u₂ u₁) (M.erase (Sym2.mk u₂ u₃)),
      ⟨hMind', fun M'' hM'' => hcard' ▸ hMcard M'' hM''⟩, ?_⟩
    rwa [aux637_mk_comm] at hmem' ⊢
  obtain ⟨M, hMind, hMcard⟩ := aux637_exists_max G
  by_cases hmem : Sym2.mk u₁ u₂ ∈ M
  · exact ⟨M, ⟨hMind, hMcard⟩, hmem⟩
  by_cases h1ends : u₁ ∈ Audit.A7415.edgeEnds M
  · exact hcover1 M ⟨hMind, hMcard⟩ h1ends
  by_cases h2ends : u₂ ∈ Audit.A7415.edgeEnds M
  · exact hcover2 M ⟨hMind, hMcard⟩ h2ends
  by_cases h0ends : u₀ ∈ Audit.A7415.edgeEnds M
  · obtain ⟨w, hwM, hadj0w, -⟩ := aux637_partner hMind h0ends
    by_cases hw3 : w = u₃
    · rw [hw3] at hwM
      have hbna : ∀ y ∈ Audit.A7415.edgeEnds M, y ≠ u₀ → y ≠ u₃ →
          ¬ G.Adj u₁ y ∧ ¬ G.Adj u₂ y := by
        intro y hyends hy0 hy3
        constructor
        · intro hadj
          rcases hnbr1 y hadj with rfl | rfl
          · exact hy0 rfl
          · exact h2ends hyends
        · intro hadj
          rcases hnbr2 y hadj with rfl | rfl
          · exact h1ends hyends
          · exact hy3 rfl
      obtain ⟨hMind', hcard', hmem'⟩ :=
        aux637_replace_disjoint hMind hwM hadj12 h1ends h2ends hbna
      exact ⟨insert (Sym2.mk u₁ u₂) (M.erase (Sym2.mk u₀ u₃)),
        ⟨hMind', fun M' hM' => hcard' ▸ hMcard M' hM'⟩, hmem'⟩
    · have hbna : ∀ y ∈ Audit.A7415.edgeEnds M, y ≠ u₀ → y ≠ w →
          ¬ G.Adj u₁ y := by
        intro y hyends hy0 _ hadj
        rcases hnbr1 y hadj with rfl | rfl
        · exact hy0 rfl
        · exact h2ends hyends
      obtain ⟨hMind', hcard', -, h1ends', -⟩ :=
        aux637_replace hMind hwM hadj01 h1ends hbna
      exact hcover1 _ ⟨hMind', fun M' hM' => hcard' ▸ hMcard M' hM'⟩ h1ends'
  by_cases h3ends : u₃ ∈ Audit.A7415.edgeEnds M
  · obtain ⟨w, hwM, -, -⟩ := aux637_partner hMind h3ends
    have hbna : ∀ y ∈ Audit.A7415.edgeEnds M, y ≠ u₃ → y ≠ w →
        ¬ G.Adj u₂ y := by
      intro y hyends hy3 _ hadj
      rcases hnbr2 y hadj with rfl | rfl
      · exact h1ends hyends
      · exact hy3 rfl
    obtain ⟨hMind', hcard', -, h2ends', -⟩ :=
      aux637_replace hMind hwM hadj23.symm h2ends hbna
    exact hcover2 _ ⟨hMind', fun M' hM' => hcard' ▸ hMcard M' hM'⟩ h2ends'
  · have hna : ∀ y ∈ Audit.A7415.edgeEnds M,
        ¬ G.Adj u₁ y ∧ ¬ G.Adj u₂ y := by
      intro y hyends
      constructor
      · intro hadj
        rcases hnbr1 y hadj with rfl | rfl
        · exact h0ends hyends
        · exact h2ends hyends
      · intro hadj
        rcases hnbr2 y hadj with rfl | rfl
        · exact h1ends hyends
        · exact h3ends hyends
    obtain ⟨hMind', hcard', -⟩ :=
      aux637_add hMind hadj12 h1ends h2ends hna
    have hle := hMcard _ hMind'
    omega

end Sub.S9671
