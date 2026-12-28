import Mathlib
import Audit.A10219
import Audit.A10219s49

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s49

open Audit.A10219 Audit.A10219s49

private theorem coherenceAttains {n : ℕ} (hn : 0 < n) (U : Matrix (Fin n) (Fin n) ℂ) :
    unitaryIndex U (unitaryCoherence n U) := by
  let f := fun p : Fin n × Fin n => Complex.normSq (U p.1 p.2)
  let F := Set.range f
  have hf : F.Finite := Set.finite_range f
  let i0 : Fin n := ⟨0,hn⟩
  have he : F.Nonempty := ⟨f (i0,i0), (i0,i0), rfl⟩
  constructor
  · intro i j
    rw [Complex.sq_norm]
    exact mul_le_mul_of_nonneg_left
      (le_csSup hf.bddAbove (show f (i,j) ∈ F from ⟨(i,j),rfl⟩)) (Nat.cast_nonneg n)
  · obtain ⟨⟨i,j⟩,hij⟩ := he.csSup_mem hf
    refine ⟨i,j,?_⟩
    rw [Complex.sq_norm]
    exact congrArg (fun z : ℝ => (n : ℝ) * z) hij.symm

private theorem uniqueIndex {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} {a b : ℝ}
    (ha : unitaryIndex U a) (hb : unitaryIndex U b) : a = b := by
  obtain ⟨ma,i,j,hi⟩ := ha
  obtain ⟨mb,k,l,hk⟩ := hb
  exact le_antisymm (hi.trans_le (mb i j)) (hk.trans_le (ma k l))

theorem solution : Audit.A10219.claim_49 ↔ Audit.A10219s49.claim_1 := by
  constructor
  · intro h n hn
    constructor
    · intro U hu
      obtain ⟨hl,hh,he,_⟩ := h n U _ hn ⟨hu.2,hu.1⟩ (coherenceAttains hn U)
      refine ⟨hl,hh,fun H => he ?_⟩
      intro i j k l
      rw [Complex.norm_def, Complex.norm_def, H i j k l]
    · have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ :=
        (Matrix.unitaryGroup (Fin n) ℂ).one_mem
      exact (h n 1 _ hn h1 (coherenceAttains hn 1)).2.2.2 rfl
  · intro h n U a hn hu ha
    obtain ⟨hall,hone⟩ := h n hn
    rw [uniqueIndex ha (coherenceAttains hn U)]
    obtain ⟨hl,hh,he⟩ := hall U ⟨hu.2,hu.1⟩
    refine ⟨hl,hh,?_,?_⟩
    · intro H
      apply he
      intro i j k l
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, H i j k l]
    · intro hU
      rw [hU]
      exact hone

end Sub.S10219s49
