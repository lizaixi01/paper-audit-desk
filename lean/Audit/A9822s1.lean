import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9822s1

open Set
variable {L : Type} [Lattice L]

def betweenPt (p q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((1-t)*p.1 + t*q.1, (1-t)*p.2 + t*q.2)

def link (A : Set L) (x y : L) : Prop :=
  x ∈ A ∧ y ∈ A ∧ x < y ∧ ∀ z ∈ A, x < z → z < y → False

def flat (A : Set L) : Prop :=
  ∃ P : L → ℝ × ℝ, InjOn P A ∧
  (∀ a b, link A a b → (P a).2 < (P b).2) ∧
  (∀ a b, link A a b → ∀ x ∈ A, ∀ t : ℝ, 0 < t → t < 1 →
    betweenPt (P a) (P b) t ≠ P x) ∧
  (∀ a b c d, link A a b → link A c d → (a,b) ≠ (c,d) →
    ∀ s t : ℝ, 0 < s → s < 1 → 0 < t → t < 1 →
      betweenPt (P a) (P b) s ≠ betweenPt (P c) (P d) t)

def bi (A : Set L) (q : L) : Prop :=
  q ∈ A ∧ ∀ x ∈ A, ∀ y ∈ A, (q = x ⊔ y ∨ q = x ⊓ y) → q = x ∨ q = y

def asSum (lower : Bool) (K : Type) [Lattice K] : Prop :=
  ∃ C S : Set K, C.Nonempty ∧ S.Nontrivial ∧ C ∪ S = univ ∧
    (∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x) ∧
    (∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S ∧ x ⊓ y ∈ S) ∧ flat S ∧
    ∀ x ∈ C, ∀ y ∈ S, if lower then x < y else y < x

def claim_1 : Prop :=
  ∀ (K : Type) [Lattice K] [BoundedOrder K] [Finite K] [Nontrivial K],
    flat (univ : Set K) →
      (bi univ (⊥ : K) → asSum true K) ∧ (bi univ (⊤ : K) → asSum false K)

end Audit.A9822s1
