import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Set.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4765s36

/-- The 10-element finite lattice L of Figure 3 of arXiv:2601.07146v1:
0 < a < b < {c, d, h} < g < {e, f} < 1. -/
inductive Fig3 : Type
  | zero | a | b | c | d | h | g | e | f | one
  deriving DecidableEq

/-- Rank function for Fig3 levels: 0:0, a:1, b:2, {c,d,h}:3, g:4, {e,f}:5, 1:6. -/
def Fig3.rank : Fig3 → ℕ
  | .zero => 0
  | .a => 1
  | .b => 2
  | .c => 3
  | .d => 3
  | .h => 3
  | .g => 4
  | .e => 5
  | .f => 5
  | .one => 6

/-- Order relation on Fig3: x ≤ y iff x = y or rank(x) < rank(y). -/
def Fig3.le (x y : Fig3) : Prop :=
  x = y ∨ x.rank < y.rank

instance : LE Fig3 := ⟨Fig3.le⟩

instance : DecidableRel (· ≤ · : Fig3 → Fig3 → Prop) :=
  fun x y => inferInstanceAs (Decidable (x = y ∨ x.rank < y.rank))

/-- Printed Definition 4.2 of semi-linear sum (with printed condition (i2): i ≤ j → b_i ≤ a_j). -/
def IsPrintedSemiLinearSum {L : Type} [PartialOrder L] {m : ℕ}
    (a b : Fin (m + 1) → L) : Prop :=
  (∀ i : Fin (m + 1), (Set.Ioc (a i) (b i)).Nonempty) ∧
  (∀ i j : Fin (m + 1), i ≤ j → b i ≤ a j) ∧
  (∀ i j : Fin (m + 1), i ≠ j → Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) ∧
  (∀ (x : L) (i : Fin (m + 1)), (x ≤ a i ∨ a i ≤ x) ∧ (x ≤ b i ∨ b i ≤ x))

instance : PartialOrder Fig3 where
  le := Fig3.le
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | h1 <;> rcases hyz with rfl | h2
    · exact Or.inl rfl
    · exact Or.inr h2
    · exact Or.inr h1
    · exact Or.inr (Nat.lt_trans h1 h2)
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | h1
    · rfl
    · rcases hyx with rfl | h2
      · rfl
      · exact False.elim (Nat.lt_asymm h1 h2)

/-- Examples 4.1 and 4.2 of arXiv:2601.07146v1 (printed semi-linear sum hypothesis):
The lattice Fig3 is a semi-linear sum of {[b, g]} and also of {[0, a], [g, 1]}. -/
def claim_1 : Prop :=
  IsPrintedSemiLinearSum (m := 0) (fun _ => Fig3.b) (fun _ => Fig3.g) ∧
  IsPrintedSemiLinearSum (m := 1)
    (fun i => if i.1 = 0 then Fig3.zero else Fig3.g)
    (fun i => if i.1 = 0 then Fig3.a else Fig3.one)

end Audit.A4765s36
