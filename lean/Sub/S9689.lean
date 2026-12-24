import Mathlib
import Audit.A7415

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9689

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

lemma aux641_ends_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)}
    (hM : Audit.A7415.IsInducedMatching G M) :
    (Audit.A7415.edgeEnds M).card = 2 * M.card := by
  classical
  unfold Audit.A7415.edgeEnds
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (g := fun _ => 2) ?_]
    · rw [Finset.sum_const, smul_eq_mul, mul_comm]
    · intro e he
      obtain ⟨a, b, rfl⟩ := (Sym2.exists (f := fun z => z = e)).mp ⟨e, rfl⟩
      have hadj : G.Adj a b :=
        SimpleGraph.mem_edgeFinset.mp (hM.1 _ he)
      have hne : a ≠ b := hadj.ne
      have hset : s(a, b).toFinset = {a, b} := by
        ext x
        simp [Sym2.mem_toFinset, Sym2.mem_iff]
      rw [hset, Finset.card_pair hne]
  · intro e he e' he' hne
    show Disjoint e.toFinset e'.toFinset
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have hxends : x ∈ Audit.A7415.edgeEnds M :=
      aux637_mem_ends.mpr ⟨e, he, by
        have : x ∈ e.toFinset := hx
        simpa [Sym2.mem_toFinset] using this⟩
    have huniq := (hM.2.1 x hxends).unique
      ⟨he, by simpa [Sym2.mem_toFinset] using hx⟩
      ⟨he', by simpa [Sym2.mem_toFinset] using hx'⟩
    exact hne huniq

lemma aux641_subset_matching {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M N : Finset (Sym2 V)}
    (hM : Audit.A7415.IsInducedMatching G M) (hN : N ⊆ M) :
    Audit.A7415.IsInducedMatching G N := by
  have hends : Audit.A7415.edgeEnds N ⊆ Audit.A7415.edgeEnds M := by
    intro x hx
    obtain ⟨e, heN, hxe⟩ := aux637_mem_ends.mp hx
    exact aux637_mem_ends.mpr ⟨e, hN heN, hxe⟩
  refine ⟨fun e he => hM.1 e (hN he), ?_, ?_⟩
  · intro x hx
    obtain ⟨e, heN, hxe⟩ := aux637_mem_ends.mp hx
    refine ⟨e, ⟨heN, hxe⟩, ?_⟩
    rintro e' ⟨he'N, hxe'⟩
    exact (hM.2.1 x (hends hx)).unique ⟨hN he'N, hxe'⟩ ⟨hN heN, hxe⟩
  · intro x hx y hy hadj
    have hmem : Sym2.mk x y ∈ M := hM.2.2 x (hends hx) y (hends hy) hadj
    obtain ⟨e, heN, hxe⟩ := aux637_mem_ends.mp hx
    have heq : e = Sym2.mk x y :=
      (hM.2.1 x (hends hx)).unique ⟨hN heN, hxe⟩
        ⟨hmem, by simp [Sym2.mem_iff]⟩
    rw [← heq]
    exact heN

lemma aux641_union_matching {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M₁ M₂ : Finset (Sym2 V)}
    (h₁ : Audit.A7415.IsInducedMatching G M₁)
    (h₂ : Audit.A7415.IsInducedMatching G M₂)
    (hdisj : Disjoint (Audit.A7415.edgeEnds M₁)
      (Audit.A7415.edgeEnds M₂))
    (hcross : ∀ x ∈ Audit.A7415.edgeEnds M₁,
      ∀ y ∈ Audit.A7415.edgeEnds M₂, ¬ G.Adj x y) :
    Audit.A7415.IsInducedMatching G (M₁ ∪ M₂) ∧
      Audit.A7415.edgeEnds (M₁ ∪ M₂) =
        Audit.A7415.edgeEnds M₁ ∪ Audit.A7415.edgeEnds M₂ := by
  have hends : Audit.A7415.edgeEnds (M₁ ∪ M₂) =
      Audit.A7415.edgeEnds M₁ ∪ Audit.A7415.edgeEnds M₂ := by
    ext x
    simp only [aux637_mem_ends, Finset.mem_union]
    constructor
    · rintro ⟨e, he, hxe⟩
      rcases he with he | he
      · exact Or.inl ⟨e, he, hxe⟩
      · exact Or.inr ⟨e, he, hxe⟩
    · rintro (⟨e, he, hxe⟩ | ⟨e, he, hxe⟩)
      · exact ⟨e, Or.inl he, hxe⟩
      · exact ⟨e, Or.inr he, hxe⟩
  refine ⟨⟨?_, ?_, ?_⟩, hends⟩
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact h₁.1 e he
    · exact h₂.1 e he
  · intro x hx
    rw [hends, Finset.mem_union] at hx
    rcases hx with hx | hx
    · obtain ⟨e, he, hxe⟩ := aux637_mem_ends.mp hx
      refine ⟨e, ⟨Finset.mem_union_left M₂ he, hxe⟩, ?_⟩
      rintro e' ⟨he', hxe'⟩
      rcases Finset.mem_union.mp he' with he' | he'
      · exact (h₁.2.1 x hx).unique ⟨he', hxe'⟩ ⟨he, hxe⟩
      · exact absurd hx (Finset.disjoint_left.mp hdisj.symm
          (aux637_mem_ends.mpr ⟨e', he', hxe'⟩))
    · obtain ⟨e, he, hxe⟩ := aux637_mem_ends.mp hx
      refine ⟨e, ⟨Finset.mem_union_right M₁ he, hxe⟩, ?_⟩
      rintro e' ⟨he', hxe'⟩
      rcases Finset.mem_union.mp he' with he' | he'
      · exact absurd hx (Finset.disjoint_left.mp hdisj
          (aux637_mem_ends.mpr ⟨e', he', hxe'⟩))
      · exact (h₂.2.1 x hx).unique ⟨he', hxe'⟩ ⟨he, hxe⟩
  · intro x hx y hy hadj
    rw [hends, Finset.mem_union] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Finset.mem_union_left M₂ (h₁.2.2 x hx y hy hadj)
    · exact absurd hadj (hcross x hx y hy)
    · exact absurd hadj.symm (hcross y hy x hx)
    · exact Finset.mem_union_right M₁ (h₂.2.2 x hx y hy hadj)

theorem prove_claim_1 : Audit.A7415.claim_1 := by
  classical
  intro V _ _ G _ C H R hcrown
  obtain ⟨hpart, hCH, hCR, hHR, hnoCR, hCdeg, Mmap, hMedge, hMendsC,
    hMadj, hMinj⟩ := hcrown
  -- membership helpers from partition
  have hmem : ∀ x : V, x ∈ C ∨ x ∈ H ∨ x ∈ R := by
    intro x
    have hx : x ∈ C ∪ H ∪ R := by
      rw [hpart]
      exact Finset.mem_univ x
    simpa [Finset.mem_union] using hx
  have hnotCH : ∀ x ∈ C, x ∉ H := by
    intro x hxC hxH
    have : x ∈ C ∩ H := Finset.mem_inter.mpr ⟨hxC, hxH⟩
    rw [hCH] at this
    exact Finset.notMem_empty x this
  have hnotCR : ∀ x ∈ C, x ∉ R := by
    intro x hxC hxR
    have : x ∈ C ∩ R := Finset.mem_inter.mpr ⟨hxC, hxR⟩
    rw [hCR] at this
    exact Finset.notMem_empty x this
  have hnotHR : ∀ x ∈ H, x ∉ R := by
    intro x hxH hxR
    have : x ∈ H ∩ R := Finset.mem_inter.mpr ⟨hxH, hxR⟩
    rw [hHR] at this
    exact Finset.notMem_empty x this
  -- C-internal matching
  set MC : Finset (Sym2 V) :=
    G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ C) with hMCdef
  have hMCmem : ∀ e, e ∈ MC ↔ e ∈ G.edgeFinset ∧ ∀ x ∈ e, x ∈ C := by
    intro e
    rw [hMCdef, Finset.mem_filter]
  have hMCunique : ∀ c ∈ C, ∃! e, e ∈ MC ∧ c ∈ e := by
    intro c hc
    have hcard : ((Audit.A7415.nbrs G c) ∩ C).card = 1 := hCdeg c hc
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcard
    have hdmem : d ∈ Audit.A7415.nbrs G c ∩ C := by
      rw [hd]
      exact Finset.mem_singleton_self d
    rw [Finset.mem_inter] at hdmem
    have hadj : G.Adj c d := by
      have h := hdmem.1
      unfold Audit.A7415.nbrs at h
      exact (SimpleGraph.mem_neighborFinset G c d).mp h
    have hdC : d ∈ C := hdmem.2
    refine ⟨Sym2.mk c d, ⟨?_, by simp [Sym2.mem_iff]⟩, ?_⟩
    · rw [hMCmem]
      refine ⟨SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
      intro x hx
      rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact hc
      · exact hdC
    · rintro e ⟨heMC, hce⟩
      obtain ⟨a, b, rfl⟩ := (Sym2.exists (f := fun z => z = e)).mp ⟨e, rfl⟩
      rw [Sym2.mem_iff] at hce
      have heC : ∀ x ∈ Sym2.mk a b, x ∈ C := ((hMCmem _).mp heMC).2
      have hadjab : G.Adj a b :=
        SimpleGraph.mem_edgeFinset.mp ((hMCmem _).mp heMC).1
      rcases hce with rfl | rfl
      · have hbmem : b ∈ Audit.A7415.nbrs G c ∩ C := by
          rw [Finset.mem_inter]
          refine ⟨?_, heC b (by simp [Sym2.mem_iff])⟩
          unfold Audit.A7415.nbrs
          exact (SimpleGraph.mem_neighborFinset G c b).mpr hadjab
        rw [hd, Finset.mem_singleton] at hbmem
        rw [hbmem]
      · have hamem : a ∈ Audit.A7415.nbrs G c ∩ C := by
          rw [Finset.mem_inter]
          refine ⟨?_, heC a (by simp [Sym2.mem_iff])⟩
          unfold Audit.A7415.nbrs
          exact (SimpleGraph.mem_neighborFinset G c a).mpr hadjab.symm
        rw [hd, Finset.mem_singleton] at hamem
        rw [hamem, aux637_mk_comm]
  have hMCends : Audit.A7415.edgeEnds MC = C := by
    ext x
    constructor
    · intro hx
      obtain ⟨e, heMC, hxe⟩ := aux637_mem_ends.mp hx
      exact ((hMCmem e).mp heMC).2 x hxe
    · intro hx
      obtain ⟨e, ⟨heMC, hxe⟩, -⟩ := hMCunique x hx
      exact aux637_mem_ends.mpr ⟨e, heMC, hxe⟩
  have hMCmatching : Audit.A7415.IsInducedMatching G MC := by
    refine ⟨fun e he => ((hMCmem e).mp he).1, ?_, ?_⟩
    · intro x hx
      rw [hMCends] at hx
      exact hMCunique x hx
    · intro x hx y hy hadj
      rw [hMCends] at hx hy
      rw [hMCmem]
      refine ⟨SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
      intro z hz
      rw [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
  -- maximum induced matching inside R
  obtain ⟨MR, hMR, hMRmax⟩ : ∃ MR : Finset (Sym2 V),
      (Audit.A7415.IsInducedMatching G MR ∧
        Audit.A7415.edgeEnds MR ⊆ R) ∧
      ∀ M' : Finset (Sym2 V), Audit.A7415.IsInducedMatching G M' →
        Audit.A7415.edgeEnds M' ⊆ R → M'.card ≤ MR.card := by
    obtain ⟨MR, hMRmem, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun M : Finset (Sym2 V) =>
        Audit.A7415.IsInducedMatching G M ∧
          Audit.A7415.edgeEnds M ⊆ R) Finset.card
      ⟨∅, by
        simp [Audit.A7415.IsInducedMatching, Audit.A7415.edgeEnds]⟩
    rw [Finset.mem_filter] at hMRmem
    refine ⟨MR, hMRmem.2, fun M' hM' hM'ends => hmax M' ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ M', hM', hM'ends⟩
  obtain ⟨hMRmatching, hMRends⟩ := hMR
  -- combined matching on C ∪ ends MR
  have hdisj : Disjoint (Audit.A7415.edgeEnds MC)
      (Audit.A7415.edgeEnds MR) := by
    rw [hMCends]
    apply Finset.disjoint_left.mpr
    intro x hxC hxMR
    exact hnotCR x hxC (hMRends hxMR)
  have hcross : ∀ x ∈ Audit.A7415.edgeEnds MC,
      ∀ y ∈ Audit.A7415.edgeEnds MR, ¬ G.Adj x y := by
    intro x hx y hy
    rw [hMCends] at hx
    exact hnoCR x hx y (hMRends hy)
  obtain ⟨hMstar, hMstarends⟩ :=
    aux641_union_matching hMCmatching hMRmatching hdisj hcross
  rw [hMCends] at hMstarends
  set S : Finset V := H ∪ (R \ Audit.A7415.edgeEnds MR) with hSdef
  have hScompl : Sᶜ = C ∪ Audit.A7415.edgeEnds MR := by
    ext x
    simp only [Finset.mem_compl, hSdef, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hx
      push_neg at hx
      rcases hmem x with hxC | hxH | hxR
      · exact Or.inl hxC
      · exact absurd hxH hx.1
      · exact Or.inr (hx.2 hxR)
    · rintro (hxC | hxMR)
      · rintro (hxH | ⟨hxR, -⟩)
        · exact hnotCH x hxC hxH
        · exact hnotCR x hxC hxR
      · have hxR : x ∈ R := hMRends hxMR
        rintro (hxH | ⟨-, hxnot⟩)
        · exact hnotHR x hxH hxR
        · exact hxnot hxMR
  refine ⟨S, ⟨⟨MC ∪ MR, hMstar, by rw [hMstarends, hScompl]⟩, ?_⟩, ?_⟩
  · -- minimality
    rintro S' ⟨N, hNmatching, hNends⟩
    -- split N into RR edges and the rest
    set NRR : Finset (Sym2 V) :=
      N.filter (fun e => ∀ x ∈ e, x ∈ R) with hNRRdef
    have hNRRsub : NRR ⊆ N := Finset.filter_subset _ _
    have hNRRmatching : Audit.A7415.IsInducedMatching G NRR :=
      aux641_subset_matching hNmatching hNRRsub
    have hNRRends : Audit.A7415.edgeEnds NRR ⊆ R := by
      intro x hx
      obtain ⟨e, he, hxe⟩ := aux637_mem_ends.mp hx
      rw [hNRRdef, Finset.mem_filter] at he
      exact he.2 x hxe
    have hNRRcard : NRR.card ≤ MR.card :=
      hMRmax NRR hNRRmatching hNRRends
    -- injection from N \ NRR into MC
    set φ : Sym2 V → Sym2 V := fun e =>
      if h : ∃ h ∈ H, h ∈ e then Mmap h.choose else e with hφdef
    have hφ : ∀ e ∈ N \ NRR, φ e ∈ MC ∧
        ((∃ h ∈ H, h ∈ e ∧ φ e = Mmap h) ∨ φ e = e) := by
      intro e he
      rw [Finset.mem_sdiff] at he
      by_cases hex : ∃ h ∈ H, h ∈ e
      · have hφe : φ e = Mmap hex.choose := by
          rw [hφdef]
          simp only [dif_pos hex]
        have hchooseH : hex.choose ∈ H := hex.choose_spec.1
        refine ⟨?_, Or.inl ⟨hex.choose, hchooseH, hex.choose_spec.2, hφe⟩⟩
        rw [hφe, hMCmem]
        exact ⟨hMedge _ hchooseH, hMendsC _ hchooseH⟩
      · have hφe : φ e = e := by
          rw [hφdef]
          simp only [dif_neg hex]
        refine ⟨?_, Or.inr hφe⟩
        rw [hφe]
        obtain ⟨a, b, rfl⟩ := (Sym2.exists (f := fun z => z = e)).mp ⟨e, rfl⟩
        have hadj : G.Adj a b :=
          SimpleGraph.mem_edgeFinset.mp (hNmatching.1 _ he.1)
        have haH : a ∉ H := fun h => hex ⟨a, h, by simp [Sym2.mem_iff]⟩
        have hbH : b ∉ H := fun h => hex ⟨b, h, by simp [Sym2.mem_iff]⟩
        have hnotRR : ¬ ∀ x ∈ Sym2.mk a b, x ∈ R := by
          intro hall
          apply he.2
          rw [hNRRdef, Finset.mem_filter]
          exact ⟨he.1, hall⟩
        have haC : a ∈ C := by
          rcases hmem a with h | h | h
          · exact h
          · exact absurd h haH
          · rcases hmem b with hb | hb | hb
            · exact absurd hadj.symm (hnoCR b hb a h)
            · exact absurd hb hbH
            · exact absurd (fun x hx => by
                rw [Sym2.mem_iff] at hx
                rcases hx with rfl | rfl
                · exact h
                · exact hb) hnotRR
        have hbC : b ∈ C := by
          rcases hmem b with h | h | h
          · exact h
          · exact absurd h hbH
          · exact absurd hadj (hnoCR a haC b h)
        rw [hMCmem]
        refine ⟨SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
        intro x hx
        rw [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact haC
        · exact hbC
    have hφinj : Set.InjOn φ ↑(N \ NRR) := by
      intro e₁ he₁ e₂ he₂ hφeq
      rw [Finset.mem_coe, Finset.mem_sdiff] at he₁ he₂
      have hcontra : ∀ (e₁ e₂ : Sym2 V), e₁ ∈ N → e₂ ∈ N →
          ∀ h ∈ H, h ∈ e₁ → φ e₁ = Mmap h → φ e₂ = e₂ →
          φ e₁ = φ e₂ → False := by
        intro e₁ e₂ he₁N he₂N h hhH hhe₁ hφ₁ hφ₂ hφeq
        obtain ⟨u, huM, huadj⟩ := hMadj h hhH
        have he₂eq : e₂ = Mmap h := by rw [← hφ₂, ← hφeq, hφ₁]
        have huends : u ∈ Audit.A7415.edgeEnds N :=
          aux637_mem_ends.mpr ⟨e₂, he₂N, he₂eq.symm ▸ huM⟩
        have hhends : h ∈ Audit.A7415.edgeEnds N :=
          aux637_mem_ends.mpr ⟨e₁, he₁N, hhe₁⟩
        have hmkN : Sym2.mk h u ∈ N :=
          hNmatching.2.2 h hhends u huends huadj.symm
        have hmkeq : Sym2.mk h u = e₂ :=
          (hNmatching.2.1 u huends).unique
            ⟨hmkN, by simp [Sym2.mem_iff]⟩
            ⟨he₂N, he₂eq.symm ▸ huM⟩
        have hhM : h ∈ Mmap h := by
          rw [← he₂eq, ← hmkeq]
          simp [Sym2.mem_iff]
        exact hnotCH h (hMendsC h hhH h hhM) hhH
      rcases (hφ e₁ (Finset.mem_sdiff.mpr he₁)).2 with
          ⟨h₁, hh₁, h₁e₁, hφ₁⟩ | hφ₁ <;>
        rcases (hφ e₂ (Finset.mem_sdiff.mpr he₂)).2 with
          ⟨h₂, hh₂, h₂e₂, hφ₂⟩ | hφ₂
      · have hMeq : Mmap h₁ = Mmap h₂ := by rw [← hφ₁, ← hφ₂, hφeq]
        have hheq : h₁ = h₂ := hMinj h₁ hh₁ h₂ hh₂ hMeq
        have hhends : h₁ ∈ Audit.A7415.edgeEnds N :=
          aux637_mem_ends.mpr ⟨e₁, he₁.1, h₁e₁⟩
        exact (hNmatching.2.1 h₁ hhends).unique
          ⟨he₁.1, h₁e₁⟩ ⟨he₂.1, hheq.symm ▸ h₂e₂⟩
      · exact absurd hφeq (fun h => hcontra e₁ e₂ he₁.1 he₂.1 h₁ hh₁ h₁e₁
          hφ₁ hφ₂ h)
      · exact absurd hφeq.symm (fun h => hcontra e₂ e₁ he₂.1 he₁.1 h₂ hh₂
          h₂e₂ hφ₂ hφ₁ h)
      · rw [← hφ₁, ← hφ₂, hφeq]
    have hrestcard : (N \ NRR).card ≤ MC.card :=
      Finset.card_le_card_of_injOn φ
        (fun e he => (hφ e he).1) hφinj
    have hNcard : N.card ≤ MC.card + MR.card := by
      have hsplit : (N \ NRR).card = N.card - NRR.card :=
        Finset.card_sdiff_of_subset hNRRsub
      have hle : NRR.card ≤ N.card := Finset.card_le_card hNRRsub
      omega
    have hMCdisjMR : Disjoint MC MR := by
      apply Finset.disjoint_left.mpr
      intro e heMC heMR
      obtain ⟨a, b, rfl⟩ := (Sym2.exists (f := fun z => z = e)).mp ⟨e, rfl⟩
      have haC : a ∈ C :=
        ((hMCmem _).mp heMC).2 a (by simp [Sym2.mem_iff])
      have haMR : a ∈ Audit.A7415.edgeEnds MR :=
        aux637_mem_ends.mpr ⟨Sym2.mk a b, heMR, by simp [Sym2.mem_iff]⟩
      exact hnotCR a haC (hMRends haMR)
    have hcardS : S.card + 2 * (MC.card + MR.card) = Fintype.card V := by
      have h1 : S.card + Sᶜ.card = Fintype.card V := by
        rw [← Finset.card_univ]
        exact Finset.card_add_card_compl S
      have h2 : Sᶜ.card = 2 * (MC.card + MR.card) := by
        rw [hScompl, ← hMstarends, aux641_ends_card hMstar,
          Finset.card_union_of_disjoint hMCdisjMR]
      omega
    have hcardS' : S'.card + 2 * N.card = Fintype.card V := by
      have h1 : S'.card + S'ᶜ.card = Fintype.card V := by
        rw [← Finset.card_univ]
        exact Finset.card_add_card_compl S'
      have h2 : S'ᶜ.card = 2 * N.card := by
        rw [← hNends, aux641_ends_card hNmatching]
      omega
    omega
  · intro x hx
    rw [hSdef]
    exact Finset.mem_union_left _ hx

end Sub.S9689
