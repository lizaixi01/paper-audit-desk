import Mathlib
import Audit.A3110
import Audit.A3110s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3110s3

theorem solution : Audit.A3110.claim_3 ↔ Audit.A3110s3.claim_1 := by
  constructor
  · intro hA n p e hp he hmono
    obtain ⟨S, hS⟩ := hA p n e hp (fun i => (Nat.succ_le_iff).mpr (he i)) hmono
    have hAdd : ∀ A B : Matrix (Fin n) (Fin n) ℤ,
          Audit.A3110s3.RpCond p e A →
          Audit.A3110s3.RpCond p e B →
          Audit.A3110s3.RpCond p e (A + B) := by
      intro A B hA' hB'
      have hA_mem : A ∈ S := (hS A).2 hA'
      have hB_mem : B ∈ S := (hS B).2 hB'
      have hmem : A + B ∈ S := S.add_mem hA_mem hB_mem
      exact (hS (A + B)).1 hmem
    have hMul : ∀ A B : Matrix (Fin n) (Fin n) ℤ,
          Audit.A3110s3.RpCond p e A →
          Audit.A3110s3.RpCond p e B →
          Audit.A3110s3.RpCond p e (A * B) := by
      intro A B hA' hB'
      have hA_mem : A ∈ S := (hS A).2 hA'
      have hB_mem : B ∈ S := (hS B).2 hB'
      have hmem : A * B ∈ S := S.mul_mem hA_mem hB_mem
      exact (hS (A * B)).1 hmem
    have hZero : Audit.A3110s3.RpCond p e (0 : Matrix (Fin n) (Fin n) ℤ) :=
      (hS (0 : Matrix (Fin n) (Fin n) ℤ)).1 S.zero_mem
    have hOne : Audit.A3110s3.RpCond p e (1 : Matrix (Fin n) (Fin n) ℤ) :=
      (hS (1 : Matrix (Fin n) (Fin n) ℤ)).1 S.one_mem
    have hNeg : ∀ A : Matrix (Fin n) (Fin n) ℤ,
          Audit.A3110s3.RpCond p e A →
          Audit.A3110s3.RpCond p e (-A) := by
      intro A hA'
      have hA_mem : A ∈ S := (hS A).2 hA'
      have hmem : -A ∈ S := S.neg_mem hA_mem
      exact (hS (-A)).1 hmem
    exact ⟨hAdd, hMul, hZero, hOne, hNeg⟩
  · intro hB p n e hp he hmono
    obtain ⟨hAdd, hMul, hZero, hOne, hNeg⟩ :=
      hB e hp (fun i => (Nat.succ_le_iff).mp (he i)) hmono
    let S : Subring (Matrix (Fin n) (Fin n) ℤ) :=
      { carrier := {A | Audit.A3110.rpCond p e A}
        add_mem' := by
          intro A B hA hB
          exact hAdd A B hA hB
        zero_mem' := hZero
        mul_mem' := by
          intro A B hA hB
          exact hMul A B hA hB
        one_mem' := hOne
        neg_mem' := by
          intro A hA
          exact hNeg A hA }
    refine ⟨S, ?_⟩
    intro A
    rfl

end Sub.S3110s3
