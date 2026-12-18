import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Set.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4765s34

open scoped Classical

/-- Semi-linear sum condition (Definition 4.2, strict-index reading: i < j → b_i ≤ a_j). -/
def IsSemiLinearSum {L : Type} [CompleteLattice L] {m : ℕ}
    (a b : Fin (m + 1) → L) : Prop :=
  (∀ i : Fin (m + 1), a i < b i) ∧
  (∀ i j : Fin (m + 1), i < j → b i ≤ a j) ∧
  (∀ i j : Fin (m + 1), i ≠ j → Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) ∧
  (∀ (x : L) (i : Fin (m + 1)), (x ≤ a i ∨ a i ≤ x) ∧ (x ≤ b i ∨ b i ≤ x))

/-- Annihilating binary operator on [u, v] (Definition 4.1): T(u, y) = u for all y ∈ [u, v]. -/
def IsAnnihilatingIcc {L : Type} [CompleteLattice L] {u v : L} (huv : u ≤ v)
    (T : Set.Icc u v → Set.Icc u v → Set.Icc u v) : Prop :=
  ∀ y : Set.Icc u v, (T ⟨u, le_rfl, huv⟩ y).1 = u

/-- A t-subnorm on [u, v]. -/
def IsTSubnormIcc {L : Type} [CompleteLattice L] {u v : L}
    (T : Set.Icc u v → Set.Icc u v → Set.Icc u v) : Prop :=
  (∀ x y z : Set.Icc u v, y.1 ≤ z.1 → (T x y).1 ≤ (T x z).1) ∧
  (∀ x y : Set.Icc u v, T x y = T y x) ∧
  (∀ x y z : Set.Icc u v, T (T x y) z = T x (T y z)) ∧
  (∀ x y : Set.Icc u v, (T x y).1 ≤ x.1 ⊓ y.1)

/-- A strong t-subnorm on [u, v]: t-subnorm with T(v, v) = v. -/
def IsStrongTSubnormIcc {L : Type} [CompleteLattice L] {u v : L} (huv : u ≤ v)
    (T : Set.Icc u v → Set.Icc u v → Set.Icc u v) : Prop :=
  IsTSubnormIcc T ∧ (T ⟨v, huv, le_rfl⟩ ⟨v, huv, le_rfl⟩).1 = v

/-- Left-continuity on [u, v]. -/
def IsLeftContinuousIcc {L : Type} [CompleteLattice L] {u v : L}
    (T : Set.Icc u v → Set.Icc u v → Set.Icc u v) : Prop :=
  ∀ (x : Set.Icc u v) (S : Set (Set.Icc u v)), S.Nonempty →
    ∀ (hs : sSup (Subtype.val '' S) ∈ Set.Icc u v),
      (T x ⟨sSup (Subtype.val '' S), hs⟩).1 = sSup ((fun s : Set.Icc u v => (T x s).1) '' S)

/-- Weak f-mapping on [u, v] (Definition 3.1). -/
def IsWeakFMapIcc {L : Type} [CompleteLattice L] {u v : L}
    (f : Set.Icc u v → Set.Icc u v) : Prop :=
  (∀ x : Set.Icc u v, (f x).1 ≤ x.1) ∧
  (∀ x : Set.Icc u v, f (f x) = f x) ∧
  (∀ (S : Set (Set.Icc u v)), S.Nonempty →
    ∀ (hs : sSup (Subtype.val '' S) ∈ Set.Icc u v),
      (f ⟨sSup (Subtype.val '' S), hs⟩).1 = sSup ((fun s : Set.Icc u v => (f s).1) '' S)) ∧
  (∀ (x : Set.Icc u v) (S : Set (Set.Icc u v)), S.Nonempty →
    ∀ (hs : sSup ((fun s : Set.Icc u v => (f s).1) '' S) ∈ Set.Icc u v)
      (hm : (f x).1 ⊓ sSup ((fun s : Set.Icc u v => (f s).1) '' S) ∈ Set.Icc u v),
      (f ⟨(f x).1 ⊓ sSup ((fun s : Set.Icc u v => (f s).1) '' S), hm⟩).1 =
        sSup ((fun s : Set.Icc u v =>
          (f ⟨(f x).1 ⊓ (f s).1,
            ⟨le_inf (f x).2.1 (f s).2.1, inf_le_left.trans (f x).2.2⟩⟩).1) '' S))

/-- An f-mapping on [u, v] (Definition 3.1): weak f-mapping preserving top v. -/
def IsFMapIcc {L : Type} [CompleteLattice L] {u v : L} (huv : u ≤ v)
    (f : Set.Icc u v → Set.Icc u v) : Prop :=
  IsWeakFMapIcc f ∧ (f ⟨v, huv, le_rfl⟩).1 = v

/-- A t-norm on L. -/
def IsTNorm {L : Type} [CompleteLattice L] (T : L → L → L) : Prop :=
  (∀ x : L, T ⊤ x = x) ∧
  (∀ x y z : L, y ≤ z → T x y ≤ T x z) ∧
  (∀ x y : L, T x y = T y x) ∧
  (∀ x y z : L, T (T x y) z = T x (T y z))

/-- Left-continuity on L. -/
def IsLeftContinuous {L : Type} [CompleteLattice L] (T : L → L → L) : Prop :=
  ∀ (x : L) (S : Set L), S.Nonempty → T x (sSup S) = sSup (T x '' S)

/-- Operator T defined in Equation (2) of Theorem 4.2 of arXiv:2601.07146v1. -/
noncomputable def semiOrdinalSum {L : Type} [CompleteLattice L] {m : ℕ}
    (a b : Fin (m + 1) → L)
    (Ti : ∀ i : Fin (m + 1), Set.Icc (a i) (b i) → Set.Icc (a i) (b i) → Set.Icc (a i) (b i))
    (f0 : Set.Icc (⊥ : L) (a 0) → Set.Icc (⊥ : L) (a 0))
    (fi : ∀ i : Fin m, Set.Icc (b i.castSucc) (a i.succ) → Set.Icc (b i.castSucc) (a i.succ))
    (Ttop : Set.Icc (b (Fin.last m)) ⊤ → Set.Icc (b (Fin.last m)) ⊤ → Set.Icc (b (Fin.last m)) ⊤)
    (x y : L) : L :=
  if htop : b (Fin.last m) < ⊤ ∧ (b (Fin.last m) < x ∧ x ≤ ⊤) ∧ (b (Fin.last m) < y ∧ y ≤ ⊤) then
    (Ttop ⟨x, htop.2.1.1.le, htop.2.1.2⟩ ⟨y, htop.2.2.1.le, htop.2.2.2⟩).1
  else if hT : ∃ i : Fin (m + 1), (a i < x ∧ x ≤ b i) ∧ (a i < y ∧ y ≤ b i) then
    let i := Classical.choose hT
    let hi := Classical.choose_spec hT
    (Ti i ⟨x, hi.1.1.le, hi.1.2⟩ ⟨y, hi.2.1.le, hi.2.2⟩).1
  else if hf : ∃ i : Fin m,
      (b i.castSucc < x ∧ x ≤ a i.succ) ∧ (b i.castSucc < y ∧ y ≤ a i.succ) then
    let i := Classical.choose hf
    let hi := Classical.choose_spec hf
    let fx := fi i ⟨x, hi.1.1.le, hi.1.2⟩
    let fy := fi i ⟨y, hi.2.1.le, hi.2.2⟩
    (fi i ⟨fx.1 ⊓ fy.1, ⟨le_inf fx.2.1 fy.2.1, inf_le_left.trans fx.2.2⟩⟩).1
  else if h0 : (⊥ < x ∧ x ≤ a 0) ∧ (⊥ < y ∧ y ≤ a 0) then
    let fx := f0 ⟨x, h0.1.1.le, h0.1.2⟩
    let fy := f0 ⟨y, h0.2.1.le, h0.2.2⟩
    (f0 ⟨fx.1 ⊓ fy.1, ⟨le_inf fx.2.1 fy.2.1, inf_le_left.trans fx.2.2⟩⟩).1
  else
    x ⊓ y

/-- Theorem 4.2 (3)(i) of arXiv:2601.07146v1 (strict-index reading):
If T is a left-continuous t-norm, then for all i ∈ {2,...,n}, T|_{[a_i, b_i]} = T_i
iff f_{i-1} is an f-mapping when b_{i-1} < a_i and T_{i-1} is a left-continuous
strong t-subnorm when b_{i-1} = a_i. -/
def claim_1 : Prop :=
  ∀ (L : Type) [CompleteLattice L] (m : ℕ) (a b : Fin (m + 1) → L)
    (hs : IsSemiLinearSum a b)
    (Ti : ∀ i : Fin (m + 1), Set.Icc (a i) (b i) → Set.Icc (a i) (b i) → Set.Icc (a i) (b i))
    (f0 : Set.Icc (⊥ : L) (a 0) → Set.Icc (⊥ : L) (a 0))
    (fi : ∀ i : Fin m, Set.Icc (b i.castSucc) (a i.succ) → Set.Icc (b i.castSucc) (a i.succ))
    (Ttop : Set.Icc (b (Fin.last m)) ⊤ → Set.Icc (b (Fin.last m)) ⊤ → Set.Icc (b (Fin.last m)) ⊤),
    (∀ i : Fin (m + 1), IsAnnihilatingIcc (hs.1 i).le (Ti i)) →
    IsWeakFMapIcc f0 →
    (∀ i : Fin m, IsWeakFMapIcc (fi i)) →
    IsAnnihilatingIcc (le_top : b (Fin.last m) ≤ ⊤) Ttop →
    IsTNorm (semiOrdinalSum a b Ti f0 fi Ttop) →
    IsLeftContinuous (semiOrdinalSum a b Ti f0 fi Ttop) →
    ∀ i : Fin m,
      (∀ x y : Set.Icc (a i.succ) (b i.succ),
        semiOrdinalSum a b Ti f0 fi Ttop x.1 y.1 = (Ti i.succ x y).1) ↔
      ((b i.castSucc < a i.succ →
          IsFMapIcc (hs.2.1 i.castSucc i.succ (Nat.lt_succ_self i.1)) (fi i)) ∧
       (b i.castSucc = a i.succ →
          IsStrongTSubnormIcc (hs.1 i.castSucc).le (Ti i.castSucc) ∧
          IsLeftContinuousIcc (Ti i.castSucc)))

end Audit.A4765s34
