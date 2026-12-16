import Mathlib
import Audit.A3777
import Audit.A3777s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3777s8

open Finset

private lemma zar_eq_zarankiewicz (m n : ℕ) :
    Audit.A3777s8.zar m n = SimpleGraph.zarankiewicz m n 2 2 := by
  unfold Audit.A3777s8.zar
  have hbdd : BddAbove (({0} : Set ℕ) ∪
      {t : ℕ | ∃ E : Finset (Fin m × Fin n), Audit.A3777s8.C4Free E ∧ t = E.card}) := by
    refine ⟨Fintype.card (Fin m × Fin n), ?_⟩
    rintro t (rfl | ⟨E, _, rfl⟩)
    · exact Nat.zero_le _
    · exact Finset.card_le_univ E
  have hne : (({0} : Set ℕ) ∪
      {t : ℕ | ∃ E : Finset (Fin m × Fin n), Audit.A3777s8.C4Free E ∧ t = E.card}).Nonempty :=
    ⟨0, Or.inl rfl⟩
  apply le_antisymm
  · refine csSup_le hne ?_
    rintro t (rfl | ⟨E, hfree, rfl⟩)
    · exact Nat.zero_le _
    · have hnotC4 : ¬ Audit.A3777.hasC4 E := by
        rintro ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22⟩
        exact hfree ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22⟩
      exact (Audit.A3777.thm3_1_aux1 _).mp le_rfl E hnotC4
  · rw [Audit.A3777.thm3_1_aux1]
    intro E hnotC4
    have hfree : Audit.A3777s8.C4Free E := by
      rintro ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22⟩
      exact hnotC4 ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22⟩
    exact le_csSup hbdd (Or.inr ⟨E, hfree, rfl⟩)

private lemma not_hasC4_iff_C4Free {m n : ℕ} (E : Finset (Fin m × Fin n)) :
    ¬ Audit.A3777.hasC4 E ↔ Audit.A3777s8.C4Free E := by
  constructor
  · rintro h ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22⟩
    exact h ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22⟩
  · rintro h ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22⟩
    exact h ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22⟩

private lemma to_augGraph {m n : ℕ}
    (E₁ : Finset (Fin m × Fin n)) (E₂ : Finset (Sym2 (Fin m × Fin n)))
    (haug : Audit.A3777.isAugGraph E₁ E₂)
    (hnd : ∀ (i p : Fin m) (j q : Fin n), s((i, j), (p, q)) ∈ E₂ → i ≠ p ∧ j ≠ q)
    (hnoGen : ¬ Audit.A3777.hasGenC4 E₁ E₂) :
    ∃ G : Audit.A3777s8.AugGraph m n,
      Audit.A3777s8.ValidTwo G ∧ Audit.A3777s8.Simple G ∧ Audit.A3777s8.AllNondeg G ∧
      Audit.A3777s8.NoGenC4 G ∧ G.E1 = E₁ ∧ G.E2.card = E₂.card := by
  classical
  let f : Sym2 (Fin m × Fin n) → (Fin m × Fin n) × (Fin m × Fin n) := Quot.out
  have hf_eq : ∀ e : Sym2 (Fin m × Fin n), s((f e).1, (f e).2) = e := fun e =>
    Quot.out_eq e
  have hf_inj : Function.Injective f := by
    intro e₁ e₂ h
    rw [← hf_eq e₁, ← hf_eq e₂, h]
  let G : Audit.A3777s8.AugGraph m n := ⟨E₁, E₂.image f⟩
  have htwo : ∀ c, c ∈ Audit.A3777s8.twoCells G ↔ ∃ e ∈ E₂, c ∈ e := by
    intro c
    simp only [Audit.A3777s8.twoCells, G, Finset.mem_biUnion, Finset.mem_image,
      Audit.A3777s8.halves, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, ⟨e, he, rfl⟩, hc⟩
      refine ⟨e, he, ?_⟩
      rw [← hf_eq e, Sym2.mem_iff]
      exact hc
    · rintro ⟨e, he, hc⟩
      refine ⟨f e, ⟨e, he, rfl⟩, ?_⟩
      rw [← hf_eq e, Sym2.mem_iff] at hc
      exact hc
  have hocc : ∀ c, Audit.A3777s8.Occupied G c ↔ c ∈ E₁ ∨ ∃ e ∈ E₂, c ∈ e := by
    intro c
    simp only [Audit.A3777s8.Occupied, G, htwo]
  have hvalid : Audit.A3777s8.ValidTwo G := by
    rintro p hp
    simp only [G, Finset.mem_image] at hp
    rcases hp with ⟨e, he, rfl⟩
    intro heq
    apply haug.2.1 e he
    rw [← hf_eq e, heq, Sym2.mk_isDiag_iff]
  have hsimple : Audit.A3777s8.Simple G := by
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      rw [htwo] at hc₂
      rcases hc₂ with ⟨e, he, hce⟩
      exact haug.2.2.1 e he c hce hc₁
    · rintro p hp q hq hne
      simp only [G, Finset.mem_image] at hp hq
      rcases hp with ⟨e₁, he₁, rfl⟩
      rcases hq with ⟨e₂, he₂, rfl⟩
      have hene : e₁ ≠ e₂ := fun h => hne (congrArg f h)
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      simp only [Audit.A3777s8.halves, Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
      rw [← Sym2.mem_iff, hf_eq e₁] at hc₁
      rw [← Sym2.mem_iff, hf_eq e₂] at hc₂
      exact haug.2.2.2 e₁ he₁ e₂ he₂ hene c hc₁ hc₂
  have hallnd : Audit.A3777s8.AllNondeg G := by
    rintro p hp
    simp only [G, Finset.mem_image] at hp
    rcases hp with ⟨e, he, rfl⟩
    rcases hp1 : (f e).1 with ⟨i, j⟩
    rcases hp2 : (f e).2 with ⟨p', q⟩
    have he' : s((i, j), (p', q)) ∈ E₂ := by
      have : s((f e).1, (f e).2) = e := hf_eq e
      rw [hp1, hp2] at this
      rwa [this]
    simpa [Audit.A3777s8.Nondeg, hp1, hp2] using hnd i p' j q he'
  have hnoGenG : Audit.A3777s8.NoGenC4 G := by
    refine ⟨?_, ?_, ?_⟩
    · exact (not_hasC4_iff_C4Free E₁).mp haug.1
    · rintro ⟨p, hp, ⟨hi, hj⟩, hoc1, hoc2⟩
      simp only [G, Finset.mem_image] at hp
      rcases hp with ⟨e, he, rfl⟩
      apply hnoGen
      right; left
      refine ⟨(f e).1.1, (f e).2.1, (f e).1.2, (f e).2.2, hi, hj, ?_, ?_, ?_⟩
      · simpa only [Prod.mk.eta, hf_eq e] using he
      · exact (hocc _).mp hoc1
      · exact (hocc _).mp hoc2
    · rintro ⟨p, hp, k, l, _, _, hki, hkp, hlj, hlq, hkl, hkj, hkq, hil, hpl, _⟩
      simp only [G, Finset.mem_image] at hp
      rcases hp with ⟨e, he, rfl⟩
      apply hnoGen
      right; right
      refine ⟨(f e).1.1, (f e).2.1, k, (f e).1.2, (f e).2.2, l, ?_,
        hki, hkp, hlj, hlq,
        (hocc _).mp hkl, (hocc _).mp hkj, (hocc _).mp hkq,
        (hocc _).mp hil, (hocc _).mp hpl, ?_⟩
      · simpa only [Prod.mk.eta, hf_eq e] using he
      · rintro ⟨hip, hjq⟩
        simp only [List.nodup_cons, List.mem_cons, not_or, Prod.mk.injEq,
          List.nodup_nil, and_true]
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> simp_all
  refine ⟨G, hvalid, hsimple, hallnd, hnoGenG, rfl, ?_⟩
  exact Finset.card_image_of_injective E₂ hf_inj

private lemma from_augGraph {m n : ℕ} (G : Audit.A3777s8.AugGraph m n)
    (hvalid : Audit.A3777s8.ValidTwo G) (hsimple : Audit.A3777s8.Simple G)
    (hallnd : Audit.A3777s8.AllNondeg G) (hnoGen : Audit.A3777s8.NoGenC4 G) :
    ∃ E₂ : Finset (Sym2 (Fin m × Fin n)),
      Audit.A3777.isAugGraph G.E1 E₂ ∧
      (∀ (i p : Fin m) (j q : Fin n), s((i, j), (p, q)) ∈ E₂ → i ≠ p ∧ j ≠ q) ∧
      ¬ Audit.A3777.hasGenC4 G.E1 E₂ ∧ E₂.card = G.E2.card := by
  let g : (Fin m × Fin n) × (Fin m × Fin n) → Sym2 (Fin m × Fin n) :=
    fun p => s(p.1, p.2)
  let E₂ : Finset (Sym2 (Fin m × Fin n)) := G.E2.image g
  have hinj : Set.InjOn g (↑G.E2) := by
    intro p hp q hq heq
    by_contra hne
    have hdisj := hsimple.2 p hp q hq hne
    rw [Finset.disjoint_left] at hdisj
    apply hdisj (a := p.1) (by simp [Audit.A3777s8.halves])
    have hp1 : p.1 ∈ g q := by
      rw [← heq]
      exact Sym2.mem_mk_left p.1 p.2
    rw [Sym2.mem_iff] at hp1
    simpa [Audit.A3777s8.halves] using hp1
  have htwo : ∀ c, (∃ e ∈ E₂, c ∈ e) ↔ c ∈ Audit.A3777s8.twoCells G := by
    intro c
    simp only [E₂, g, Finset.mem_image, Audit.A3777s8.twoCells, Finset.mem_biUnion,
      Audit.A3777s8.halves, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨e, ⟨p, hp, rfl⟩, hc⟩
      rw [Sym2.mem_iff] at hc
      exact ⟨p, hp, hc⟩
    · rintro ⟨p, hp, hc⟩
      refine ⟨s(p.1, p.2), ⟨p, hp, rfl⟩, ?_⟩
      rw [Sym2.mem_iff]
      exact hc
  have hocc : ∀ c, (c ∈ G.E1 ∨ ∃ e ∈ E₂, c ∈ e) ↔ Audit.A3777s8.Occupied G c := by
    intro c
    simp only [Audit.A3777s8.Occupied, htwo]
  have haug : Audit.A3777.isAugGraph G.E1 E₂ := by
    refine ⟨(not_hasC4_iff_C4Free G.E1).mpr hnoGen.1, ?_, ?_, ?_⟩
    · intro e he
      simp only [E₂, g, Finset.mem_image] at he
      rcases he with ⟨p, hp, rfl⟩
      rw [Sym2.mk_isDiag_iff]
      exact hvalid p hp
    · intro e he c hce hcE1
      have htc : c ∈ Audit.A3777s8.twoCells G := (htwo c).mp ⟨e, he, hce⟩
      exact Finset.disjoint_left.mp hsimple.1 hcE1 htc
    · intro e₁ he₁ e₂ he₂ hne c hc₁ hc₂
      simp only [E₂, g, Finset.mem_image] at he₁ he₂
      rcases he₁ with ⟨p, hp, rfl⟩
      rcases he₂ with ⟨q, hq, rfl⟩
      have hpq : p ≠ q := fun h => hne (congrArg g h)
      rw [Sym2.mem_iff] at hc₁ hc₂
      have h1 : c ∈ Audit.A3777s8.halves p := by simpa [Audit.A3777s8.halves] using hc₁
      have h2 : c ∈ Audit.A3777s8.halves q := by simpa [Audit.A3777s8.halves] using hc₂
      exact Finset.disjoint_left.mp (hsimple.2 p hp q hq hpq) h1 h2
  have hnd : ∀ (i p : Fin m) (j q : Fin n), s((i, j), (p, q)) ∈ E₂ → i ≠ p ∧ j ≠ q := by
    intro i p j q he
    simp only [E₂, g, Finset.mem_image, Sym2.eq_iff] at he
    rcases he with ⟨r, hr, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rcases r with ⟨⟨r1, r2⟩, ⟨r3, r4⟩⟩
      obtain ⟨hr1, hr2⟩ := hallnd ((r1, r2), (r3, r4)) hr
      simp only [Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩
      rcases h2 with ⟨rfl, rfl⟩
      exact ⟨hr1, hr2⟩
    · rcases r with ⟨⟨r1, r2⟩, ⟨r3, r4⟩⟩
      obtain ⟨hr1, hr2⟩ := hallnd ((r1, r2), (r3, r4)) hr
      simp only [Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩
      rcases h2 with ⟨rfl, rfl⟩
      exact ⟨hr1.symm, hr2.symm⟩
  have hnoGen' : ¬ Audit.A3777.hasGenC4 G.E1 E₂ := by
    rintro (hc4 | ⟨i, k, j, l, hik, hjl, he, hil, hkj⟩ |
      ⟨i, p, k, j, q, l, he, hki, hkp, hlj, hlq, hkl, hkj, hkq, hil, hpl, _⟩)
    · exact (not_hasC4_iff_C4Free G.E1).mpr hnoGen.1 hc4
    · simp only [E₂, g, Finset.mem_image, Sym2.eq_iff] at he
      rcases he with ⟨r, hr, ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩⟩
      · apply hnoGen.2.1
        refine ⟨r, hr, ⟨?_, ?_⟩, ?_, ?_⟩
        · rw [hr1, hr2]; exact hik
        · rw [hr1, hr2]; exact hjl
        · rw [hr1, hr2]; exact (hocc _).mp hil
        · rw [hr1, hr2]; exact (hocc _).mp hkj
      · apply hnoGen.2.1
        refine ⟨r, hr, ⟨?_, ?_⟩, ?_, ?_⟩
        · rw [hr1, hr2]; exact hik.symm
        · rw [hr1, hr2]; exact hjl.symm
        · rw [hr1, hr2]; exact (hocc _).mp hkj
        · rw [hr1, hr2]; exact (hocc _).mp hil
    · simp only [E₂, g, Finset.mem_image, Sym2.eq_iff] at he
      rcases he with ⟨r, hr, ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩⟩
      · apply hnoGen.2.2
        refine ⟨r, hr, k, l, ?_, ?_, ?_, ?_, ?_, ?_,
          (hocc _).mp hkl, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hr1]; exact fun h => hki (congrArg Prod.fst h)
        · rw [hr2]; exact fun h => hkp (congrArg Prod.fst h)
        · rw [hr1]; exact hki
        · rw [hr2]; exact hkp
        · rw [hr1]; exact hlj
        · rw [hr2]; exact hlq
        · rw [hr1]; exact (hocc _).mp hkj
        · rw [hr2]; exact (hocc _).mp hkq
        · rw [hr1]; exact (hocc _).mp hil
        · rw [hr2]; exact (hocc _).mp hpl
        · intro _
          rw [hr1, hr2]
          refine ⟨fun h => hlj (congrArg Prod.snd h), fun h => hlq (congrArg Prod.snd h),
            fun h => hki (congrArg Prod.fst h), fun h => hkp (congrArg Prod.fst h),
            fun h => (hallnd r hr).2 (by simpa [hr1, hr2] using congrArg Prod.snd h),
            fun h => hki (congrArg Prod.fst h), fun h => hkp (congrArg Prod.fst h),
            fun h => hki (congrArg Prod.fst h), fun h => hkp (congrArg Prod.fst h),
            fun h => (hallnd r hr).1 (by simpa [hr1, hr2] using congrArg Prod.fst h)⟩
      · apply hnoGen.2.2
        refine ⟨r, hr, k, l, ?_, ?_, ?_, ?_, ?_, ?_,
          (hocc _).mp hkl, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hr1]; exact fun h => hkp (congrArg Prod.fst h)
        · rw [hr2]; exact fun h => hki (congrArg Prod.fst h)
        · rw [hr1]; exact hkp
        · rw [hr2]; exact hki
        · rw [hr1]; exact hlq
        · rw [hr2]; exact hlj
        · rw [hr1]; exact (hocc _).mp hkq
        · rw [hr2]; exact (hocc _).mp hkj
        · rw [hr1]; exact (hocc _).mp hpl
        · rw [hr2]; exact (hocc _).mp hil
        · intro _
          rw [hr1, hr2]
          refine ⟨fun h => hlq (congrArg Prod.snd h), fun h => hlj (congrArg Prod.snd h),
            fun h => hkp (congrArg Prod.fst h), fun h => hki (congrArg Prod.fst h),
            fun h => (hallnd r hr).2 (by simpa [hr1, hr2] using congrArg Prod.snd h),
            fun h => hkp (congrArg Prod.fst h), fun h => hki (congrArg Prod.fst h),
            fun h => hkp (congrArg Prod.fst h), fun h => hki (congrArg Prod.fst h),
            fun h => (hallnd r hr).1 (by simpa [hr1, hr2] using congrArg Prod.fst h)⟩
  refine ⟨E₂, haug, hnd, hnoGen', ?_⟩
  exact Finset.card_image_of_injOn hinj

theorem solution : Audit.A3777.claim_8 ↔ Audit.A3777s8.claim_1 := by
  unfold Audit.A3777.claim_8 Audit.A3777s8.claim_1 Audit.A3777s8.limNondegMax
  have hzar : Audit.A3777s8.zar 5 4 = SimpleGraph.zarankiewicz 5 4 2 2 :=
    zar_eq_zarankiewicz 5 4
  let S : Set ℕ := {t : ℕ | ∃ G : Audit.A3777s8.AugGraph 5 4,
    Audit.A3777s8.ValidTwo G ∧ Audit.A3777s8.Simple G ∧ Audit.A3777s8.AllNondeg G ∧
    Audit.A3777s8.NoGenC4 G ∧ G.E1.card = Audit.A3777s8.zar 5 4 ∧
    t = Audit.A3777s8.EdgeCount G}
  have hbdd : BddAbove (({0} : Set ℕ) ∪ S) := by
    refine ⟨Fintype.card (Fin 5 × Fin 4) + Fintype.card ((Fin 5 × Fin 4) × (Fin 5 × Fin 4)), ?_⟩
    rintro t (rfl | ⟨G, _, _, _, _, _, rfl⟩)
    · exact Nat.zero_le _
    · exact Nat.add_le_add (Finset.card_le_univ G.E1) (Finset.card_le_univ G.E2)
  have hne : (({0} : Set ℕ) ∪ S).Nonempty := ⟨0, Or.inl rfl⟩
  constructor
  · rintro ⟨⟨E₁, E₂, haug, hE1, hnd, hnoGen, hcard⟩, hle⟩
    obtain ⟨G, hvalid, hsimple, hallnd, hnoGenG, hGE1, hGE2⟩ :=
      to_augGraph E₁ E₂ haug hnd hnoGen
    have hmem : 11 ∈ ({0} : Set ℕ) ∪ S := by
      refine Or.inr ⟨G, hvalid, hsimple, hallnd, hnoGenG, ?_, ?_⟩
      · rw [hGE1, hE1, hzar]
      · simp only [Audit.A3777s8.EdgeCount, hGE1, hGE2, hcard]
    apply le_antisymm
    · refine csSup_le hne ?_
      rintro t (rfl | ⟨G', hvalid', hsimple', hallnd', hnoGenG', hGE1', rfl⟩)
      · exact Nat.zero_le 11
      · obtain ⟨E₂', haug', hnd', hnoGen', hE2'⟩ :=
          from_augGraph G' hvalid' hsimple' hallnd' hnoGenG'
        have hE1' : G'.E1.card = SimpleGraph.zarankiewicz 5 4 2 2 := by
          rw [hGE1', hzar]
        have := hle G'.E1 E₂' haug' hE1' hnd' hnoGen'
        simp only [Audit.A3777s8.EdgeCount, ← hE2']
        exact this
    · exact le_csSup hbdd hmem
  · intro hsup
    have hmem : 11 ∈ ({0} : Set ℕ) ∪ S := by
      rw [← hsup]
      exact Nat.sSup_mem hne hbdd
    rcases hmem with h0 | ⟨G, hvalid, hsimple, hallnd, hnoGenG, hGE1, hcard⟩
    · simp at h0
    · refine ⟨?_, ?_⟩
      · obtain ⟨E₂, haug, hnd, hnoGen, hE2⟩ :=
          from_augGraph G hvalid hsimple hallnd hnoGenG
        refine ⟨G.E1, E₂, haug, ?_, hnd, hnoGen, ?_⟩
        · rw [hGE1, hzar]
        · simp only [Audit.A3777s8.EdgeCount] at hcard
          omega
      · intro E₁ E₂ haug hE1 hnd hnoGen
        obtain ⟨G', hvalid', hsimple', hallnd', hnoGenG', hGE1', hGE2'⟩ :=
          to_augGraph E₁ E₂ haug hnd hnoGen
        have hmem' : E₁.card + E₂.card ∈ ({0} : Set ℕ) ∪ S := by
          refine Or.inr ⟨G', hvalid', hsimple', hallnd', hnoGenG', ?_, ?_⟩
          · rw [hGE1', hE1, hzar]
          · simp only [Audit.A3777s8.EdgeCount, hGE1', hGE2']
        rw [← hsup]
        exact le_csSup hbdd hmem'

end Sub.S3777s8
