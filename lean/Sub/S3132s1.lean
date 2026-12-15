import Mathlib
import Audit.A3132
import Audit.A3132s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3132s1

theorem solution : Audit.A3132.claim_1 ↔ Audit.A3132s1.claim_1 := by
  have hpartsdef : ∀ (n : ℕ) (α : Equiv.Perm (Fin n)),
      (Audit.A3132.permPartition α).parts =
        Equiv.Perm.cycleType α + Multiset.replicate (n - α.support.card) 1 :=
    fun _ _ => rfl
  have hfilt : ∀ m : ℕ,
      Multiset.filter (fun k => k ≠ 1) (Multiset.replicate m 1) = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => simp [Multiset.replicate_succ, ih]
  have hct : ∀ (n : ℕ) (α : Equiv.Perm (Fin n)),
      Equiv.Perm.cycleType α =
        Multiset.filter (fun k => k ≠ 1) (Audit.A3132.permPartition α).parts := by
    intro n α
    rw [hpartsdef, Multiset.filter_add, hfilt,
      Multiset.filter_eq_self.mpr
        (fun k hk => Nat.ne_of_gt (Equiv.Perm.one_lt_of_mem_cycleType hk)),
      add_zero]
  have mkext : ∀ (n : ℕ) (p q : Nat.Partition n), p.parts = q.parts → p = q := by
    intro n p q h
    cases p
    cases q
    simp only [Nat.Partition.mk.injEq]
    first
      | exact h
      | exact ⟨h, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have key : ∀ (n : ℕ) (α α' : Equiv.Perm (Fin n)),
      Audit.A3132.permPartition α = Audit.A3132.permPartition α' ↔
        Equiv.Perm.cycleType α = Equiv.Perm.cycleType α' := by
    intro n α α'
    constructor
    · intro h
      have h2 := congrArg
        (fun p : Nat.Partition n => Multiset.filter (fun k => k ≠ 1) p.parts) h
      rw [← hct n α, ← hct n α'] at h2
      exact h2
    · intro h
      have hsumα := Equiv.Perm.sum_cycleType α
      have hsumα' := Equiv.Perm.sum_cycleType α'
      rw [h] at hsumα
      have hcard : α.support.card = α'.support.card := hsumα.symm.trans hsumα'
      refine mkext n _ _ ?_
      rw [hpartsdef, hpartsdef, hcard, h]
  unfold Audit.A3132.claim_1 Audit.A3132s1.claim_1 Audit.A3132s1.SameCycleType
  constructor
  · intro h n α α'
    rw [← key n α α']
    exact h n α α'
  · intro h n α α'
    rw [key n α α']
    exact h n α α'

end Sub.S3132s1
