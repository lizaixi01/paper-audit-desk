import Audit.A2581
import Audit.A2581s12
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10923

open Audit.A2581 Audit.A2581s12
private def cents (x : ℕ × ℕ × ℕ) : Prop :=
  SumEq ((x.1:ℚ) / 100) ((x.2.1:ℚ) / 100) ((x.2.2:ℚ) / 100)

private theorem centSum (x : ℕ × ℕ × ℕ) :
    x.1 + x.2.1 = x.2.2 ↔ cents x := by
  unfold cents SumEq
  rw [← add_div, div_left_inj₀ (by norm_num : (100:ℚ) ≠ 0), ← Nat.cast_add, Nat.cast_inj]

private theorem rowEq (j z : ℕ) (a b c d : ℕ × ℕ × ℕ)
    (hz : a.2.2 < z) (hb : a.2.2 < b.2.2) (hc : a.2.2 < c.2.2) (hd : a.2.2 < d.2.2) :
    rowCheck (j,[a,b,c,d],z) = true ↔
      (j = j ∧ cents a ∧ cents b ∧ cents c ∧ cents d ∧ (z:ℚ)/100 = (z:ℚ)/100) := by
  simp [rowCheck, hz,hb,hc,hd,centSum]

private theorem decSum (a b c : ℕ) (A B C : ℚ) (ha : (a:ℚ) / 100 = A)
    (hb : (b:ℚ) / 100 = B) (hc : (c:ℚ) / 100 = C) :
    cents (a,b,c) ↔ SumEq A B C := by
  subst A
  subst B
  subst C
  rfl
private theorem useRow (j z : ℕ) (a b c d : ℕ × ℕ × ℕ)
    {A B C D : Prop} {Z : ℚ}
    (hz : a.2.2 < z) (hb : a.2.2 < b.2.2) (hc : a.2.2 < c.2.2) (hd : a.2.2 < d.2.2)
    (ea : cents a ↔ A) (eb : cents b ↔ B) (ec : cents c ↔ C) (ed : cents d ↔ D)
    (ez : (z:ℚ)/100 = Z) :
    rowCheck (j,[a,b,c,d],z) = true ↔ (j = j ∧ A ∧ B ∧ C ∧ D ∧ Z = Z) := by
  rw [rowEq j z a b c d hz hb hc hd, ea, eb, ec, ed, ez]

private theorem byRows {a b c d e : SecondsRow} {A B C D E : Prop}
    (ea : rowCheck a = true ↔ A) (eb : rowCheck b = true ↔ B)
    (ec : rowCheck c = true ↔ C) (ed : rowCheck d = true ↔ D)
    (ee : rowCheck e = true ↔ E) :
    [a,b,c,d,e].all rowCheck = true ↔ (A ∧ B ∧ C ∧ D ∧ E) := by
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true, ea, eb, ec, ed, ee]
theorem solution : Audit.A2581.claim_12 ↔ Audit.A2581s12.claim_1 := by
  unfold Audit.A2581.claim_12 Audit.A2581s12.claim_1 Audit.A2581.timing
  refine (and_iff_right (by rfl)).trans ?_
  apply byRows
  all_goals
    refine useRow _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by norm_num)
  all_goals
    apply decSum <;> norm_num

end Sub.S10923
