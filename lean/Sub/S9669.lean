import Mathlib
import Audit.A7415

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9669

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

theorem prove_claim_2 : Audit.A7415.claim_2 := by
  intro V _ _ G _ v u hdom hex
  obtain ⟨hadjvu, hsub⟩ := hdom
  obtain ⟨M, hMmax, hvends⟩ := hex
  obtain ⟨hMind, hMcard⟩ := hMmax
  by_cases huends : u ∈ Audit.A7415.edgeEnds M
  · refine ⟨M, ⟨hMind, hMcard⟩, ?_⟩
    exact hMind.2.2 v hvends u huends hadjvu
  · obtain ⟨w, hwM, hadjvw, -⟩ := aux637_partner hMind hvends
    have hbna : ∀ y ∈ Audit.A7415.edgeEnds M, y ≠ v → y ≠ w →
        ¬ G.Adj u y := by
      intro y hyends hyv hyw hadjuy
      have hyclosed : y ∈ Audit.A7415.closedNbrs G u := by
        unfold Audit.A7415.closedNbrs Audit.A7415.nbrs
        exact Finset.mem_union_left _ (by
          rw [SimpleGraph.mem_neighborFinset]
          exact hadjuy)
      have hyvclosed := hsub hyclosed
      unfold Audit.A7415.closedNbrs Audit.A7415.nbrs at hyvclosed
      rw [Finset.mem_union, SimpleGraph.mem_neighborFinset,
        Finset.mem_singleton] at hyvclosed
      rcases hyvclosed with hadjvy | rfl
      · have hmem : Sym2.mk v y ∈ M := hMind.2.2 v hvends y hyends hadjvy
        obtain ⟨w', -, -, huniq⟩ := aux637_partner hMind hvends
        have h1 := huniq (Sym2.mk v y) hmem (by simp [Sym2.mem_iff])
        have h2 : Sym2.mk v w = Sym2.mk v w' :=
          huniq (Sym2.mk v w) hwM (by simp [Sym2.mem_iff])
        have h3 : Sym2.mk v y = Sym2.mk v w := h1.trans h2.symm
        have h3 := aux637_mk_inj h3
        rcases h3 with ⟨-, h4⟩ | ⟨-, h4⟩
        · exact hyw h4
        · exact hyv h4
      · exact hyv rfl
    obtain ⟨hMind', hcard', -, -, hmem'⟩ :=
      aux637_replace hMind hwM hadjvu huends hbna
    exact ⟨insert (Sym2.mk v u) (M.erase (Sym2.mk v w)),
      ⟨hMind', fun M' hM' => hcard' ▸ hMcard M' hM'⟩, hmem'⟩

end Sub.S9669
