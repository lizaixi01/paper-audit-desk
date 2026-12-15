import Mathlib
import Audit.A3450
import Audit.A3450s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3450s10

theorem solution : Audit.A3450.claim_10 ↔ Audit.A3450s10.claim_1 := by
  constructor
  · intro h ε hε
    obtain ⟨d, M, h⟩ := h ε hε
    refine ⟨d, M, ?_⟩
    intro X _ Ψ hbound r hr ψ hψ
    haveI : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
    have h1 : ∀ x : X, (⨆ i, ψ i x) =
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr))
          (fun i => ψ i x) := by
      intro x
      apply le_antisymm
      · exact ciSup_le (fun i => Finset.le_sup' (fun i => ψ i x) (Finset.mem_univ i))
      · apply Finset.sup'_le
        intro i _
        exact le_ciSup
          (f := fun i => ψ i x)
          ⟨Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr))
            (fun i => ψ i x), by
            rintro y ⟨j, rfl⟩
            exact Finset.le_sup' (fun i => ψ i x) (Finset.mem_univ j)⟩ i
    by_cases hX : Nonempty X
    · haveI := hX
      obtain ⟨ω, hω, hlt⟩ := h r hr X Ψ hbound ψ hψ
      obtain ⟨σ, hσ, rfl⟩ := hω
      refine ⟨M • σ, ⟨σ, ?_, rfl⟩, ?_⟩
      · have hset : Audit.A3450.signedProducts Ψ d =
            {f : X → ℝ | ∃ (j : ℕ) (_ : j ≤ d) (φ : Fin j → (X → ℝ)),
              (∀ i, φ i ∈ Ψ) ∧ (f = ∏ i, φ i ∨ f = -∏ i, φ i)} := by
          ext f
          simp only [Audit.A3450.signedProducts, Set.mem_setOf_eq]
          constructor
          · rintro ⟨s, j, hj, φ, hφ, rfl⟩
            refine ⟨j, hj, φ, hφ, ?_⟩
            cases s with
            | false =>
              right
              funext x
              simp [Finset.prod_apply]
            | true =>
              left
              funext x
              simp [Finset.prod_apply]
          · rintro ⟨j, hj, φ, hφ, rfl | rfl⟩
            · exact ⟨true, j, hj, φ, hφ, by funext x; simp [Finset.prod_apply]⟩
            · exact ⟨false, j, hj, φ, hφ, by funext x; simp [Finset.prod_apply]⟩
        rw [hset] at hσ
        exact hσ
      · intro x
        have hle : |max (Finset.univ.sup'
              (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr))
              (fun i => ψ i x)) 0 - (M • σ) x| ≤
            Audit.A3450.LInfNorm
              (Audit.A3450.fnPosPart (Audit.A3450.maxFun r hr ψ) - M • σ) :=
          Finset.le_sup'
            (fun y => |Audit.A3450.fnPosPart (Audit.A3450.maxFun r hr ψ) y - (M • σ) y|)
            (Finset.mem_univ x)
        rw [h1 x]
        exact lt_of_le_of_lt hle hlt
    · haveI : IsEmpty X := not_nonempty_iff.mp hX
      refine ⟨M • (0 : X → ℝ), ⟨0, ?_, rfl⟩, ?_⟩
      · apply subset_convexHull ℝ _
        refine ⟨0, Nat.zero_le d, Fin.elim0, ?_, Or.inl ?_⟩
        · intro i
          exact Fin.elim0 i
        · funext x
          exact (IsEmpty.false x).elim
      · intro x
        exact (IsEmpty.false x).elim
  · intro h ε hε
    obtain ⟨d, M, h⟩ := h ε hε
    refine ⟨d, M, ?_⟩
    intro r hr X _ _ Ψ hbound ψ hψ
    haveI : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
    obtain ⟨ω, ⟨σ, hσ, rfl⟩, hlt⟩ := h X Ψ hbound r hr ψ hψ
    refine ⟨M • σ, ⟨σ, ?_, rfl⟩, ?_⟩
    · have hset : {f : X → ℝ | ∃ (j : ℕ) (_ : j ≤ d) (φ : Fin j → (X → ℝ)),
            (∀ i, φ i ∈ Ψ) ∧ (f = ∏ i, φ i ∨ f = -∏ i, φ i)} =
          Audit.A3450.signedProducts Ψ d := by
        ext f
        simp only [Audit.A3450.signedProducts, Set.mem_setOf_eq]
        constructor
        · rintro ⟨j, hj, φ, hφ, rfl | rfl⟩
          · exact ⟨true, j, hj, φ, hφ, by funext x; simp [Finset.prod_apply]⟩
          · exact ⟨false, j, hj, φ, hφ, by funext x; simp [Finset.prod_apply]⟩
        · rintro ⟨s, j, hj, φ, hφ, rfl⟩
          refine ⟨j, hj, φ, hφ, ?_⟩
          cases s with
          | false =>
            right
            funext x
            simp [Finset.prod_apply]
          | true =>
            left
            funext x
            simp [Finset.prod_apply]
      rw [hset] at hσ
      exact hσ
    · rw [Audit.A3450.LInfNorm, Finset.sup'_lt_iff]
      intro x _
      have h1 : (⨆ i, ψ i x) =
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr))
            (fun i => ψ i x) := by
        apply le_antisymm
        · exact ciSup_le (fun i => Finset.le_sup' (fun i => ψ i x) (Finset.mem_univ i))
        · apply Finset.sup'_le
          intro i _
          exact le_ciSup
            (f := fun i => ψ i x)
            ⟨Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr))
              (fun i => ψ i x), by
              rintro y ⟨j, rfl⟩
              exact Finset.le_sup' (fun i => ψ i x) (Finset.mem_univ j)⟩ i
      have hx := hlt x
      rw [h1] at hx
      exact hx

end Sub.S3450s10
