import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3591s62

open Matrix
open scoped BigOperators Classical
abbrev SignedMatrix (V : Type) := Matrix V V ℝ

def signedEntry (x : ℝ) : Prop := x = 0 ∨ x = 1 ∨ x = -1
def signedAdj {V : Type} (A : SignedMatrix V) : Prop :=
  (∀ i, A i i = 0) ∧ (∀ i j, A i j = A j i) ∧ ∀ i j, signedEntry (A i j)
def incidence {V E : Type} [Fintype V] [Fintype E]
    (A : SignedMatrix V) (H : Matrix V E ℝ) : Prop :=
  signedAdj A ∧ (∀ i e, signedEntry (H i e)) ∧ (∀ e, ∑ i, |H i e| = 2) ∧
    ∀ i j, i ≠ j →
      (∑ e, |H i e| * |H j e|) = |A i j| ∧
      ∀ e, H i e ≠ 0 → H j e ≠ 0 → H i e * H j e = -A i j

noncomputable def signedLine {V E : Type} [Fintype V] [DecidableEq E]
    (H : Matrix V E ℝ) : SignedMatrix E :=
  Matrix.of fun e f => if e = f then 0 else -(∑ i, H i e * H i f)
noncomputable def degree {V : Type} [Fintype V] (A : SignedMatrix V) (v : V) : ℝ :=
  ∑ w, |A v w|

noncomputable def plainLine {V E : Type} [Fintype V] [DecidableEq E]
    (H : Matrix V E ℝ) : SignedMatrix E :=
  Matrix.of fun e f => if e = f then 0 else ∑ i, |H i e| * |H i f|

def closedSimpleCycle {V : Type} (A : SignedMatrix V) (length : ℕ)
    (v : ℕ → V) : Prop :=
  3 ≤ length ∧ v length = v 0 ∧ Set.InjOn v (Set.Iio length) ∧
    ∀ i < length, A (v i) (v (i+1)) ≠ 0

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq E]
    (A : SignedMatrix V) (H : Matrix V E ℝ),
    incidence A H → signedAdj A ∧ (∀ i j, 0 ≤ A i j) →
    signedLine H = plainLine H →
    (∀ i, degree A i ≤ 2) ∧ (∀ n v, closedSimpleCycle A n v → Even n)

end Audit.A3591s62
