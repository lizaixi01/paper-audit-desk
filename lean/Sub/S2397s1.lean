import Mathlib
import Audit.A2397
import Audit.A2397s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2397s1

private theorem ordinal_agrees (x y : Option ℕ) :
    Audit.A2397.ordinalLe x y ↔ (show WithTop ℕ from x) ≤ (show WithTop ℕ from y) := by
  cases y with
  | none =>
    change True ↔ (show WithTop ℕ from x) ≤ ⊤
    exact ⟨fun _ => le_top,fun _ => trivial⟩
  | some n =>
    cases x with
    | none =>
      change False ↔ (⊤ : WithTop ℕ) ≤ (n : WithTop ℕ)
      exact ⟨fun h => h.elim,fun h => not_lt_of_ge h (WithTop.coe_lt_top n)⟩
    | some m =>
      change m ≤ n ↔ (m : WithTop ℕ) ≤ (n : WithTop ℕ)
      exact WithTop.coe_le_coe.symm

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2397.claim_1 ↔ Audit.A2397s1.claim_1 := by
  unfold Audit.A2397.claim_1 Audit.A2397s1.claim_1
  constructor
  · rintro ⟨d,hNonneg,hZero,hRecip,hTri,hSep⟩
    refine ⟨d, ?_, ?_, hNonneg, ?_, hTri⟩
    · intro x y h
      exact hZero x y ((ordinal_agrees x y).mpr h)
    · intro x j h
      exact hRecip x j (fun hh => (not_le_of_gt h) ((ordinal_agrees x (some j)).mp hh))
    · intro x y hx hy
      exact (hSep x y).mp ⟨hx,hy⟩
  · rintro ⟨d,hZero,hRecip,hNonneg,hSep,hTri⟩
    refine ⟨d,hNonneg, ?_, ?_,hTri,?_⟩
    · intro x y h
      exact hZero x y ((ordinal_agrees x y).mp h)
    · intro x j h
      exact hRecip x j (lt_of_not_ge (fun hh => h ((ordinal_agrees x (some j)).mpr hh)))
    · intro x y
      constructor
      · rintro ⟨hx,hy⟩
        exact hSep x y hx hy
      · rintro rfl
        exact ⟨hZero x x le_rfl,hZero x x le_rfl⟩

end Sub.S2397s1
