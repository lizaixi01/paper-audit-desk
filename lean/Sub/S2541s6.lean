import Mathlib
import Audit.A2541
import Audit.A2541s6

set_option autoImplicit false

namespace Sub.S2541s6

theorem solution : Audit.A2541.claim_6 ↔ Audit.A2541s6.claim_1 := by
  constructor
  · intro _
    unfold Audit.A2541s6.claim_1
    intro n
    have hpart : ∀ x : ℕ → Prop, Audit.A2541s6.SatisfiesFn n x → Audit.A2541s6.IsPartitionNoTriple n {i | Audit.A2541s6.InRange n i ∧ x i} {i | Audit.A2541s6.InRange n i ∧ ¬ x i} := by
      intro x hx
      unfold Audit.A2541s6.SatisfiesFn at hx
      unfold Audit.A2541s6.IsPartitionNoTriple
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi
        exact hi.1
      · intro i hi
        exact hi.1
      · intro i hi
        by_cases hxi : x i
        · exact Or.inl ⟨⟨hi, hxi⟩, fun hneg => hneg.2 hxi⟩
        · exact Or.inr ⟨fun hpos => hxi hpos.2, ⟨hi, hxi⟩⟩
      · intro a b c ha hb hc hp
        have hnc := hx a b c ha hb hc hp
        unfold Audit.A2541s6.NotEqualConstraint at hnc
        constructor
        · rintro ⟨hpa, hpb, hpc⟩
          rcases hnc.2 with hu | hu | hu
          · exact hu hpa.2
          · exact hu hpb.2
          · exact hu hpc.2
        · rintro ⟨hna, hnb, hnc2⟩
          rcases hnc.1 with hu | hu | hu
          · exact hna.2 hu
          · exact hnb.2 hu
          · exact hnc2.2 hu
    have hsat : ∀ x : ℕ → Prop, Audit.A2541s6.IsPartitionNoTriple n {i | Audit.A2541s6.InRange n i ∧ x i} {i | Audit.A2541s6.InRange n i ∧ ¬ x i} → Audit.A2541s6.SatisfiesFn n x := by
      intro x hx
      unfold Audit.A2541s6.IsPartitionNoTriple at hx
      obtain ⟨h1, h2, h3, h4⟩ := hx
      unfold Audit.A2541s6.SatisfiesFn
      intro a b c ha hb hc hp
      unfold Audit.A2541s6.NotEqualConstraint
      constructor
      · by_cases hxa : x a
        · exact Or.inl hxa
        · by_cases hxb : x b
          · exact Or.inr (Or.inl hxb)
          · by_cases hxc : x c
            · exact Or.inr (Or.inr hxc)
            · exfalso
              exact (h4 a b c ha hb hc hp).2 ⟨⟨ha, hxa⟩, ⟨hb, hxb⟩, ⟨hc, hxc⟩⟩
      · by_cases hxa : x a
        · by_cases hxb : x b
          · by_cases hxc : x c
            · exfalso
              exact (h4 a b c ha hb hc hp).1 ⟨⟨ha, hxa⟩, ⟨hb, hxb⟩, ⟨hc, hxc⟩⟩
            · exact Or.inr (Or.inr hxc)
          · exact Or.inr (Or.inl hxb)
        · exact Or.inl hxa
    refine ⟨?_, ?_⟩
    · intro x
      exact ⟨fun hx => hpart x hx, fun hx => hsat x hx⟩
    · constructor
      · rintro ⟨x, hx⟩
        exact ⟨_, _, hpart x hx⟩
      · rintro ⟨pos, neg, hpn⟩
        unfold Audit.A2541s6.IsPartitionNoTriple at hpn
        obtain ⟨h1, h2, h3, h4⟩ := hpn
        refine ⟨fun i => i ∈ pos, ?_⟩
        unfold Audit.A2541s6.SatisfiesFn
        intro a b c ha hb hc hp
        unfold Audit.A2541s6.NotEqualConstraint
        constructor
        · by_cases hpa : a ∈ pos
          · exact Or.inl hpa
          · by_cases hpb : b ∈ pos
            · exact Or.inr (Or.inl hpb)
            · by_cases hpc : c ∈ pos
              · exact Or.inr (Or.inr hpc)
              · exfalso
                have hna : a ∈ neg := by
                  rcases h3 a ha with hh | hh
                  · exact absurd hh.1 hpa
                  · exact hh.2
                have hnb : b ∈ neg := by
                  rcases h3 b hb with hh | hh
                  · exact absurd hh.1 hpb
                  · exact hh.2
                have hnc : c ∈ neg := by
                  rcases h3 c hc with hh | hh
                  · exact absurd hh.1 hpc
                  · exact hh.2
                exact (h4 a b c ha hb hc hp).2 ⟨hna, hnb, hnc⟩
        · by_cases hpa : a ∈ pos
          · by_cases hpb : b ∈ pos
            · by_cases hpc : c ∈ pos
              · exfalso
                exact (h4 a b c ha hb hc hp).1 ⟨hpa, hpb, hpc⟩
              · exact Or.inr (Or.inr hpc)
            · exact Or.inr (Or.inl hpb)
          · exact Or.inl hpa
  · intro _
    exact Audit.A2541.prove_claim_6

end Sub.S2541s6
