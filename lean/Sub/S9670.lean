import Mathlib
import Audit.A7415

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9670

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

theorem prove_claim_4 : Audit.A7415.claim_4 := by
  intro V _ _ G _ u₀ u₁ u₂ u₃ hchain
  obtain ⟨⟨hadj01, hadj12, hadj23, -, hdeg1, hdeg2, -⟩, hne30, hnonadj03⟩ :=
    hchain
  have hne02 : u₀ ≠ u₂ := by
    rintro rfl
    exact hnonadj03 hadj23
  have hne13 : u₁ ≠ u₃ := by
    rintro rfl
    exact hnonadj03 hadj01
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
  obtain ⟨M, hMind, hMcard⟩ := aux637_exists_max G
  by_cases h1ends : u₁ ∈ Audit.A7415.edgeEnds M
  · exact ⟨M, ⟨hMind, hMcard⟩, Or.inl h1ends⟩
  by_cases h2ends : u₂ ∈ Audit.A7415.edgeEnds M
  · exact ⟨M, ⟨hMind, hMcard⟩, Or.inr h2ends⟩
  by_cases h0ends : u₀ ∈ Audit.A7415.edgeEnds M
  · obtain ⟨w, hwM, -, -⟩ := aux637_partner hMind h0ends
    have hbna : ∀ y ∈ Audit.A7415.edgeEnds M, y ≠ u₀ → y ≠ w →
        ¬ G.Adj u₁ y := by
      intro y hyends hy0 _ hadj
      rcases hnbr1 y hadj with rfl | rfl
      · exact hy0 rfl
      · exact h2ends hyends
    obtain ⟨hMind', hcard', -, h1ends', -⟩ :=
      aux637_replace hMind hwM hadj01 h1ends hbna
    exact ⟨insert (Sym2.mk u₀ u₁) (M.erase (Sym2.mk u₀ w)),
      ⟨hMind', fun M' hM' => hcard' ▸ hMcard M' hM'⟩, Or.inl h1ends'⟩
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
    exact ⟨insert (Sym2.mk u₃ u₂) (M.erase (Sym2.mk u₃ w)),
      ⟨hMind', fun M' hM' => hcard' ▸ hMcard M' hM'⟩, Or.inr h2ends'⟩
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

end Sub.S9670
