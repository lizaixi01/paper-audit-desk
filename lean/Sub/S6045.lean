import Audit.A4030
import Audit.A4030s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6045

private lemma unim_equiv (n : ℕ) (f : ℕ → ℕ) :
    Audit.A4030.unimS n f ↔
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        (∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ m → f i ≤ f j) ∧
        (∀ i j : ℕ, m ≤ i → i ≤ j → j ≤ n → f j ≤ f i) := by
  constructor
  · rintro ⟨m, hm1, hmn, hup, hdn⟩
    refine ⟨m, hm1, hmn, ?_, ?_⟩
    · intro i j hi hij hjm
      induction j, hij using Nat.le_induction with
      | base => exact le_rfl
      | succ j hij ih =>
        exact (ih (by omega)).trans (hup j (by omega) (by omega))
    · intro i j hmi hij hjn
      induction j, hij using Nat.le_induction with
      | base => exact le_rfl
      | succ j hij ih =>
        exact (hdn j (by omega) (by omega)).trans (ih (by omega))
  · rintro ⟨m, hm1, hmn, hup, hdn⟩
    refine ⟨m, hm1, hmn, ?_, ?_⟩
    · intro i hi him
      exact hup i (i + 1) hi (by omega) (by omega)
    · intro i hmi hin
      exact hdn i (i + 1) hmi (by omega) (by omega)

theorem solution : Audit.A4030.claim_13 ↔ Audit.A4030s13.claim_1 := by
  constructor
  · intro h F instF instFin instDec b
    exact (unim_equiv (Fintype.card F - 1)
      (fun i => Audit.A4030.numS i b (Audit.A4030.nzS F))).mp (@h F instF instDec instFin b)
  · intro h F instF instDec instFin b
    exact (unim_equiv (Fintype.card F - 1)
      (fun i => Audit.A4030.numS i b (Audit.A4030.nzS F))).mpr (@h F instF instFin instDec b)

end Sub.S6045
