import Mathlib
import Audit.A5249

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7648

theorem solution : ¬ Audit.A5249.claim_1 := by
  intro h
  let nu : Fin 2 → ℝ := fun i => if i = 0 then 0 else 2
  let l : Fin 2 → ℕ → ℝ := fun i _ => nu i
  have hlim : ∀ i : Fin 2, Filter.Tendsto (l i) Filter.atTop (nhds (nu i)) :=
    fun i => tendsto_const_nhds
  have hlt : nu ⟨0, by omega⟩ < nu ⟨1, by omega⟩ := by
    simp [nu]
  have hmono : Monotone nu := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [nu] at hij ⊢
  have h1 := (h 2 (by omega) l nu hlim hlt hmono).1
  have hnonBest : Finset.univ.filter (fun i : Fin 2 => 0 < i.val) = {⟨1, by omega⟩} := by
    decide
  have hgam : Audit.A5249.gammaBarInv (by omega : 0 < 2) l nu ((nu ⟨1, by omega⟩ - nu ⟨0, by omega⟩) / 2) = 1 := by
    have hle : Audit.A5249.gammaBar (by omega : 0 < 2) l nu 1 ≤ (nu ⟨1, by omega⟩ - nu ⟨0, by omega⟩) / 2 := by
      unfold Audit.A5249.gammaBar
      apply (Finset.sup'_le_iff _ _).mpr
      intro i _
      unfold Audit.A5249.armGamma
      have hset : {r : ℝ | ∃ tau : ℕ, max 1 1 ≤ tau ∧ r = |l i tau - nu i|} = {0} := by
        ext r
        simp [l]
        exact fun _ => ⟨1, le_rfl⟩
      rw [hset, csSup_singleton]
      simp [nu]
    unfold Audit.A5249.gammaBarInv
    have hne : ({t : ℕ | 1 ≤ t ∧ Audit.A5249.gammaBar (by omega : 0 < 2) l nu t ≤ (nu ⟨1, by omega⟩ - nu ⟨0, by omega⟩) / 2}).Nonempty :=
      ⟨1, le_rfl, hle⟩
    apply le_antisymm
    · exact Nat.sInf_le ⟨le_rfl, hle⟩
    · exact le_csInf hne (fun t ht => ht.1)
  have hclog : Nat.clog 2 2 = 1 := by decide
  simp only [hnonBest, Finset.sup'_singleton, Finset.sum_singleton, hgam, hclog] at h1
  norm_num at h1

end Sub.S7648
