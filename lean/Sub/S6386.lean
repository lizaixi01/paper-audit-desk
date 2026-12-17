import Audit.A4248
import Audit.A4248s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6386

open scoped Classical

private def vertEquiv (m d : ℕ) :
    ((_ : Fin m) × Bool × Fin d) ≃ (Fin m × Bool × Fin d) where
  toFun x := (x.1, x.2)
  invFun x := ⟨x.1, x.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

private lemma indSets_card_eq (m d : ℕ)
    (dec : DecidablePred (fun S : Finset ((_ : Fin m) × Bool × Fin d) =>
      ∀ u ∈ S, ∀ v ∈ S, ¬ (u.1 = v.1 ∧ u.2.1 ≠ v.2.1))) :
    (@Finset.filter _ _ dec Finset.univ).card =
      (Finset.univ.filter (fun S : Finset (Fin m × Bool × Fin d) =>
        Audit.A4248s1.IsIndepFinset (Audit.A4248s1.kddUnion d m) S)).card := by
  refine Finset.card_bij (fun S _ => S.map (vertEquiv m d).toEmbedding) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    intro u hu v hv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    exact hS u' hu' v' hv'
  · intro S₁ _ S₂ _ h
    ext x
    have hx := Finset.ext_iff.mp h (vertEquiv m d x)
    simpa only [Finset.mem_map_equiv, Equiv.symm_apply_apply] using hx
  · intro T hT
    refine ⟨T.map (vertEquiv m d).symm.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      intro u hu v hv
      obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
      exact hT u' hu' v' hv'
    · ext x
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]

theorem solution : Audit.A4248.claim_1 ↔ Audit.A4248s1.claim_1 := by
  constructor
  · intro h d m
    by_cases hd : 0 < d
    · exact (indSets_card_eq m d _).symm.trans (h m d hd)
    · have hd0 : d = 0 := by omega
      subst hd0
      have hfilt : (Finset.univ.filter (fun S : Finset (Fin m × Bool × Fin 0) =>
          Audit.A4248s1.IsIndepFinset (Audit.A4248s1.kddUnion 0 m) S)) = {∅} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _
          ext x
          exact Fin.elim0 x.2.2
        · rintro rfl u hu
          exact (Finset.notMem_empty u hu).elim
      rw [hfilt, Finset.card_singleton]
      simp
  · intro h m d _
    exact (indSets_card_eq m d _).trans (h d m)

end Sub.S6386
