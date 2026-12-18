import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Set.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4765s30

open scoped Classical

/-- Linear sum chain condition on L. -/
def IsLinearSumChain {L : Type} [CompleteLattice L] {m : ℕ} (c : Fin (m + 2) → L) : Prop :=
  StrictMono c ∧ c 0 = ⊥ ∧ c (Fin.last (m + 1)) = ⊤ ∧
  ∀ (x : L) (j : Fin (m + 2)), x ≤ c j ∨ c j ≤ x

/-- Annihilating binary operator on [a, b] (Definition 4.1): T(a, y) = a for all y ∈ [a, b]. -/
def IsAnnihilatingIcc {L : Type} [CompleteLattice L] {a b : L} (hab : a ≤ b)
    (T : Set.Icc a b → Set.Icc a b → Set.Icc a b) : Prop :=
  ∀ y : Set.Icc a b, (T ⟨a, le_rfl, hab⟩ y).1 = a

/-- A t-norm on L. -/
def IsTNorm {L : Type} [CompleteLattice L] (T : L → L → L) : Prop :=
  (∀ a : L, T ⊤ a = a) ∧
  (∀ a b c : L, b ≤ c → T a b ≤ T a c) ∧
  (∀ a b : L, T a b = T b a) ∧
  (∀ a b c : L, T (T a b) c = T a (T b c))

/-- Left-continuity on L. -/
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

/-- Reconstruction step in the necessity proof of Theorem 4.1 of arXiv:2601.07146v1:
If the ordinal sum T of annihilating operators T_i is a left-continuous t-norm on L,
then for every i and x, y ∈ [c_i, c_{i+1}], T_i(x, y) = T(x, y) if (x, y) ∈ (c_i, c_{i+1}]^2
and c_i otherwise. -/
def claim_1 : Prop :=
  ∀ (L : Type) [CompleteLattice L] (m : ℕ) (c : Fin (m + 2) → L) (hc : IsLinearSumChain c)
    (Ti : ∀ i : Fin (m + 1),
      Set.Icc (c i.castSucc) (c i.succ) →
      Set.Icc (c i.castSucc) (c i.succ) →
      Set.Icc (c i.castSucc) (c i.succ)),
    (∀ i : Fin (m + 1), IsAnnihilatingIcc (hc.1 (show i.castSucc < i.succ from Nat.lt_succ_self i.1)).le (Ti i)) →
    IsTNorm (ordinalSum c Ti) →
    IsLeftContinuous (ordinalSum c Ti) →
    ∀ (i : Fin (m + 1)) (x y : Set.Icc (c i.castSucc) (c i.succ)),
      (Ti i x y).1 =
        if c i.castSucc < x.1 ∧ c i.castSucc < y.1 then
          ordinalSum c Ti x.1 y.1
        else
          c i.castSucc

end Audit.A4765s30
