import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Set.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4765s28

open scoped Classical

/-- A complete lattice L is a linear sum of {[c_i, c_{i+1}] | i ∈ {0,...,m}} when
c : Fin (m + 2) → L is a strictly increasing chain from ⊥ to ⊤ such that every element
of L is comparable with every c_j. -/
def IsLinearSumChain {L : Type} [CompleteLattice L] {m : ℕ} (c : Fin (m + 2) → L) : Prop :=
  StrictMono c ∧ c 0 = ⊥ ∧ c (Fin.last (m + 1)) = ⊤ ∧
  ∀ (x : L) (j : Fin (m + 2)), x ≤ c j ∨ c j ≤ x

/-- A binary operator on [a, b] is annihilating (Definition 4.1) if T(a, y) = a for all y ∈ [a, b]. -/
def IsAnnihilatingIcc {L : Type} [CompleteLattice L] {a b : L} (hab : a ≤ b)
    (T : Set.Icc a b → Set.Icc a b → Set.Icc a b) : Prop :=
  ∀ y : Set.Icc a b, (T ⟨a, le_rfl, hab⟩ y).1 = a

/-- A binary operator on [a, b] is a t-subnorm if it is monotone, commutative, associative,
and bounded above by meet. -/
def IsTSubnormIcc {L : Type} [CompleteLattice L] {a b : L}
    (T : Set.Icc a b → Set.Icc a b → Set.Icc a b) : Prop :=
  (∀ x y z : Set.Icc a b, y.1 ≤ z.1 → (T x y).1 ≤ (T x z).1) ∧
  (∀ x y : Set.Icc a b, T x y = T y x) ∧
  (∀ x y z : Set.Icc a b, T (T x y) z = T x (T y z)) ∧
  (∀ x y : Set.Icc a b, (T x y).1 ≤ x.1 ⊓ y.1)

/-- A binary operator on [a, b] is a t-norm if b is a left neutral element and it is
monotone, commutative, and associative. -/
def IsTNormIcc {L : Type} [CompleteLattice L] {a b : L} (hab : a ≤ b)
    (T : Set.Icc a b → Set.Icc a b → Set.Icc a b) : Prop :=
  (∀ x : Set.Icc a b, T ⟨b, hab, le_rfl⟩ x = x) ∧
  (∀ x y z : Set.Icc a b, y.1 ≤ z.1 → (T x y).1 ≤ (T x z).1) ∧
  (∀ x y : Set.Icc a b, T x y = T y x) ∧
  (∀ x y z : Set.Icc a b, T (T x y) z = T x (T y z))

/-- Left-continuity of a binary operator on [a, b] for nonempty subsets S ⊆ [a, b]. -/
def IsLeftContinuousIcc {L : Type} [CompleteLattice L] {a b : L}
    (T : Set.Icc a b → Set.Icc a b → Set.Icc a b) : Prop :=
  ∀ (x : Set.Icc a b) (S : Set (Set.Icc a b)), S.Nonempty →
    ∀ (hs : sSup (Subtype.val '' S) ∈ Set.Icc a b),
      (T x ⟨sSup (Subtype.val '' S), hs⟩).1 = sSup ((fun s : Set.Icc a b => (T x s).1) '' S)

/-- A t-norm on a complete lattice L. -/
def IsTNorm {L : Type} [CompleteLattice L] (T : L → L → L) : Prop :=
  (∀ a : L, T ⊤ a = a) ∧
  (∀ a b c : L, b ≤ c → T a b ≤ T a c) ∧
  (∀ a b : L, T a b = T b a) ∧
  (∀ a b c : L, T (T a b) c = T a (T b c))

/-- Left-continuity of a binary operator on a complete lattice L. -/
def IsLeftContinuous {L : Type} [CompleteLattice L] (T : L → L → L) : Prop :=
  ∀ (a : L) (S : Set L), S.Nonempty → T a (sSup S) = sSup (T a '' S)

/-- Ordinal sum operator T defined by Equation (1) of arXiv:2601.07146v1. -/
noncomputable def ordinalSum {L : Type} [CompleteLattice L] {m : ℕ}
    (c : Fin (m + 2) → L)
    (Ti : ∀ i : Fin (m + 1),
      Set.Icc (c i.castSucc) (c i.succ) →
      Set.Icc (c i.castSucc) (c i.succ) →
      Set.Icc (c i.castSucc) (c i.succ))
    (x y : L) : L :=
  if h : ∃ i : Fin (m + 1),
      (c i.castSucc < x ∧ x ≤ c i.succ) ∧ (c i.castSucc < y ∧ y ≤ c i.succ) then
    let i := Classical.choose h
    let hi := Classical.choose_spec h
    (Ti i ⟨x, hi.1.1.le, hi.1.2⟩ ⟨y, hi.2.1.le, hi.2.2⟩).1
  else
    x ⊓ y

/-- Theorem 4.1 of arXiv:2601.07146v1:
For a complete lattice L that is a linear sum of {[c_i, c_{i+1}]} and annihilating
binary operators T_i on [c_i, c_{i+1}], the ordinal sum T is a left-continuous t-norm
iff each lower T_i is a left-continuous t-subnorm and the top T_{n-1} is a left-continuous t-norm. -/
def claim_1 : Prop :=
  ∀ (L : Type) [CompleteLattice L] (m : ℕ) (c : Fin (m + 2) → L) (hc : IsLinearSumChain c)
    (Ti : ∀ i : Fin (m + 1),
      Set.Icc (c i.castSucc) (c i.succ) →
      Set.Icc (c i.castSucc) (c i.succ) →
      Set.Icc (c i.castSucc) (c i.succ)),
    (∀ i : Fin (m + 1), IsAnnihilatingIcc (hc.1 (show i.castSucc < i.succ from Nat.lt_succ_self i.1)).le (Ti i)) →
    ((IsTNorm (ordinalSum c Ti) ∧ IsLeftContinuous (ordinalSum c Ti)) ↔
      ((∀ i : Fin m,
          IsTSubnormIcc (Ti i.castSucc) ∧ IsLeftContinuousIcc (Ti i.castSucc)) ∧
       (IsTNormIcc (hc.1 (show (Fin.last m).castSucc < (Fin.last m).succ from Nat.lt_succ_self m)).le (Ti (Fin.last m)) ∧
        IsLeftContinuousIcc (Ti (Fin.last m)))))

end Audit.A4765s28
