import Mathlib
import Audit.A2823
import Audit.A2823s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2823s8

theorem solution : Audit.A2823.claim_8 ↔ Audit.A2823s8.claim_1 := by
  have hmat : ∀ (F : Type) [Field F] (k m : ℕ) (U : Submodule F (Fin k → F)),
      Audit.A2823.matSubspace (F := F) (k := k) m U = Audit.A2823s8.matSub F k m U := by
    intro F _ k m U
    ext M
    constructor
    · intro hM j
      have hle : Audit.A2823.colsp M ≤ U := hM
      have hcol : (fun r => M r j) ∈ Audit.A2823.colsp M :=
        Submodule.subset_span ⟨j, rfl⟩
      exact hle hcol
    · intro hM
      change Audit.A2823.colsp M ≤ U
      change Submodule.span F (Set.range fun j : Fin m => fun i : Fin k => M i j) ≤ U
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hM j
  have hvec : ∀ (F : Type) [Field F] (k : ℕ) (U : Submodule F (Fin k → F)),
      Audit.A2823.vecDual (F := F) (k := k) U = Audit.A2823s8.dualVec F k U := by
    intro F _ k U
    ext x
    constructor
    · intro hx u hu
      exact hx u hu
    · intro hx u hu
      exact hx u hu
  have hdual : ∀ (F : Type) [Field F] (k m : ℕ)
      (C : Submodule F (Matrix (Fin k) (Fin m) F)),
      Audit.A2823.delsarteDual (F := F) (k := k) (m := m) C =
        Audit.A2823s8.dualMat F k m C := by
    intro F _ k m C
    ext N
    constructor
    · intro hN M hM
      exact hN M hM
    · intro hN M hM
      exact hN M hM
  constructor
  · intro h8 q F _ _ _ _ k m hk hm U
    have h := h8 F k m hk hm U
    rw [hdual F k m (Audit.A2823.matSubspace (F := F) (k := k) m U),
      hmat F k m U,
      hmat F k m (Audit.A2823.vecDual (F := F) (k := k) U),
      hvec F k U] at h
    exact h
  · intro h1 F _ _ k m hk hm U
    have hpp : IsPrimePow (Fintype.card F) := FiniteField.isPrimePow_card F
    have h := h1 (Fintype.card F) F hpp rfl k m hk hm U
    rw [← hdual F k m (Audit.A2823s8.matSub F k m U),
      ← hmat F k m U,
      ← hvec F k U,
      ← hmat F k m (Audit.A2823.vecDual (F := F) (k := k) U)] at h
    exact h

end Sub.S2823s8
