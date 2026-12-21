import Mathlib
import Audit.A8152

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9009

open scoped Classical BigOperators

lemma mono_indicator_8152 {m : ℕ} (S T : Finset (Fin m)) :
    Audit.A8152.mono S (fun i => if i ∈ T then (1 : ZMod 2) else 0) = if S ⊆ T then 1 else 0 := by
  classical
  unfold Audit.A8152.mono
  by_cases h : S ⊆ T
  · rw [if_pos h]
    exact Finset.prod_eq_one (fun i hi => by simp [h hi])
  · rw [if_neg h]
    obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero hiS (by simp [hiT])

lemma mono_linearIndependent_8152 (m : ℕ) :
    LinearIndependent (ZMod 2) (fun S : Finset (Fin m) => Audit.A8152.mono S) := by
  classical
  rw [linearIndependent_iff']
  intro t c hc
  have h_eval : ∀ T : Finset (Fin m), (t.filter (fun S => S ⊆ T)).sum c = 0 := by
    intro T
    have h := congrFun hc (fun i => if i ∈ T then (1 : ZMod 2) else 0)
    have h1 : t.sum (fun S => c S * (if S ⊆ T then (1 : ZMod 2) else 0)) = 0 := by
      simpa [mono_indicator_8152, Finset.sum_apply, smul_eq_mul] using h
    have h2 : (t.filter (fun S => S ⊆ T)).sum c
        = t.sum (fun S => c S * (if S ⊆ T then (1 : ZMod 2) else 0)) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl (fun S _ => by by_cases hST : S ⊆ T <;> simp [hST])
    rw [h2, h1]
  have key : ∀ n, ∀ T ∈ t, T.card = n → c T = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro T hT hcard
      have hsum := h_eval T
      have hset : t.filter (fun S => S ⊆ T) = insert T (t.filter (fun S => S ⊂ T)) := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hSt, hsub⟩
          by_cases hST : S = T
          · exact Or.inl hST
          · exact Or.inr ⟨hSt, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hST⟩⟩
        · rintro (hST | ⟨hSt, hsub⟩)
          · rw [hST]
            exact ⟨hT, Finset.Subset.refl T⟩
          · exact ⟨hSt, hsub.subset⟩
      have hsmall : (t.filter (fun S => S ⊂ T)).sum c = 0 := by
        apply Finset.sum_eq_zero
        intro S hS
        rw [Finset.mem_filter] at hS
        have hlt : S.card < n := by
          rw [← hcard]
          exact Finset.card_lt_card hS.2
        exact ih S.card hlt S hS.1 rfl
      rw [hset, Finset.sum_insert (by simp), hsmall, add_zero] at hsum
      exact hsum
  intro T hT
  exact key T.card T hT rfl

theorem prove_claim_1 : Audit.A8152.claim_1 := by
  intro m I
  have hli : LinearIndependent (ZMod 2) (fun S : I => Audit.A8152.mono (S : Finset (Fin m))) :=
    (mono_linearIndependent_8152 m).comp (fun S : I => (S : Finset (Fin m))) Subtype.val_injective
  have h := finrank_span_eq_card hli
  rw [show Audit.A8152.monomialCode I
      = Submodule.span (ZMod 2)
          (Set.range (fun S : I => Audit.A8152.mono (S : Finset (Fin m)))) from rfl]
  rw [h]
  exact Fintype.card_coe I

end Sub.S9009
