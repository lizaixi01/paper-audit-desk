import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Set.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4765s29

open scoped Classical

/-- Linear sum chain condition on L. -/
def IsLinearSumChain {L : Type} [CompleteLattice L] {m : ℕ} (c : Fin (m + 2) → L) : Prop :=
  StrictMono c ∧ c 0 = ⊥ ∧ c (Fin.last (m + 1)) = ⊤ ∧
  ∀ (x : L) (j : Fin (m + 2)), x ≤ c j ∨ c j ≤ x

/-- Annihilating binary operator on [a, b] (Definition 4.1): T(a, y) = a for all y ∈ [a, b]. -/
def IsAnnihilatingIcc {L : Type} [CompleteLattice L] {a b : L} (hab : a ≤ b)
    (T : Set.Icc a b → Set.Icc a b → Set.Icc a b) : Prop :=
  ∀ y : Set.Icc a b, (T ⟨a, le_rfl, hab⟩ y).1 = a

/-- A t-norm on [a, b]. -/
def IsTNormIcc {L : Type} [CompleteLattice L] {a b : L} (hab : a ≤ b)
    (T : Set.Icc a b → Set.Icc a b → Set.Icc a b) : Prop :=
  (∀ x : Set.Icc a b, T ⟨b, hab, le_rfl⟩ x = x) ∧
  (∀ x y z : Set.Icc a b, y.1 ≤ z.1 → (T x y).1 ≤ (T x z).1) ∧
  (∀ x y : Set.Icc a b, T x y = T y x) ∧
  (∀ x y z : Set.Icc a b, T (T x y) z = T x (T y z))

/-- Left-continuity on [a, b]. -/
def IsLeftContinuousIcc {L : Type} [CompleteLattice L] {a b : L}
    (T : Set.Icc a b → Set.Icc a b → Set.Icc a b) : Prop :=
  ∀ (x : Set.Icc a b) (S : Set (Set.Icc a b)), S.Nonempty →
    ∀ (hs : sSup (Subtype.val '' S) ∈ Set.Icc a b),
      (T x ⟨sSup (Subtype.val '' S), hs⟩).1 = sSup ((fun s : Set.Icc a b => (T x s).1) '' S)

/-- Weak f-mapping on [a, b] (Definition 3.1): contractive, idempotent, preserves nonempty
joins, and Im(f) is join-infinite distributive under the induced order of L
(where the meet of u, v ∈ Im(f) in Im(f) is f(u ⊓ v)). -/
def IsWeakFMapIcc {L : Type} [CompleteLattice L] {a b : L}
    (f : Set.Icc a b → Set.Icc a b) : Prop :=
  (∀ x : Set.Icc a b, (f x).1 ≤ x.1) ∧
  (∀ x : Set.Icc a b, f (f x) = f x) ∧
  (∀ (S : Set (Set.Icc a b)), S.Nonempty →
    ∀ (hs : sSup (Subtype.val '' S) ∈ Set.Icc a b),
      (f ⟨sSup (Subtype.val '' S), hs⟩).1 = sSup ((fun s : Set.Icc a b => (f s).1) '' S)) ∧
  (∀ (u : Set.Icc a b) (S : Set (Set.Icc a b)), S.Nonempty →
    ∀ (hs : sSup ((fun s : Set.Icc a b => (f s).1) '' S) ∈ Set.Icc a b)
      (hm : (f u).1 ⊓ sSup ((fun s : Set.Icc a b => (f s).1) '' S) ∈ Set.Icc a b),
      (f ⟨(f u).1 ⊓ sSup ((fun s : Set.Icc a b => (f s).1) '' S), hm⟩).1 =
        sSup ((fun s : Set.Icc a b =>
          (f ⟨(f u).1 ⊓ (f s).1,
            ⟨le_inf (f u).2.1 (f s).2.1, inf_le_left.trans (f u).2.2⟩⟩).1) '' S))

/-- A t-norm on L. -/
def IsTNorm {L : Type} [CompleteLattice L] (T : L → L → L) : Prop :=
  (∀ a : L, T ⊤ a = a) ∧
  (∀ a b c : L, b ≤ c → T a b ≤ T a c) ∧
  (∀ a b : L, T a b = T b a) ∧
  (∀ a b c : L, T (T a b) c = T a (T b c))

/-- Left-continuity on L. -/
def IsLeftContinuous {L : Type} [CompleteLattice L] (T : L → L → L) : Prop :=
  ∀ (a : L) (S : Set L), S.Nonempty → T a (sSup S) = sSup (T a '' S)

/-- Operator T defined in Corollary 4.1 of arXiv:2601.07146v1. -/
noncomputable def corOp {L : Type} [CompleteLattice L] {m : ℕ}
    (c : Fin (m + 2) → L)
    (Tlast : Set.Icc (c (Fin.last m).castSucc) (c (Fin.last m).succ) →
             Set.Icc (c (Fin.last m).castSucc) (c (Fin.last m).succ) →
             Set.Icc (c (Fin.last m).castSucc) (c (Fin.last m).succ))
    (fi : ∀ i : Fin m,
      Set.Icc (c i.castSucc.castSucc) (c i.castSucc.succ) →
      Set.Icc (c i.castSucc.castSucc) (c i.castSucc.succ))
    (x y : L) : L :=
  if htop : (c (Fin.last m).castSucc < x ∧ x ≤ c (Fin.last m).succ) ∧
            (c (Fin.last m).castSucc < y ∧ y ≤ c (Fin.last m).succ) then
    (Tlast ⟨x, htop.1.1.le, htop.1.2⟩ ⟨y, htop.2.1.le, htop.2.2⟩).1
  else if hlow : ∃ i : Fin m,
      (c i.castSucc.castSucc < x ∧ x ≤ c i.castSucc.succ) ∧
      (c i.castSucc.castSucc < y ∧ y ≤ c i.castSucc.succ) then
    let i := Classical.choose hlow
    let hi := Classical.choose_spec hlow
    let fx := fi i ⟨x, hi.1.1.le, hi.1.2⟩
    let fy := fi i ⟨y, hi.2.1.le, hi.2.2⟩
    (fi i ⟨fx.1 ⊓ fy.1, ⟨le_inf fx.2.1 fy.2.1, inf_le_left.trans fx.2.2⟩⟩).1
  else
    x ⊓ y

/-- Corollary 4.1 of arXiv:2601.07146v1:
Under the linear sum decomposition and weak f-mappings f_i on lower intervals plus an
annihilating operator T_{n-1} on [c_{n-1}, c_n], T is a left-continuous t-norm iff
T_{n-1} is a left-continuous t-norm. -/
def claim_1 : Prop :=
  ∀ (L : Type) [CompleteLattice L] (m : ℕ) (c : Fin (m + 2) → L) (hc : IsLinearSumChain c)
    (Tlast : Set.Icc (c (Fin.last m).castSucc) (c (Fin.last m).succ) →
             Set.Icc (c (Fin.last m).castSucc) (c (Fin.last m).succ) →
             Set.Icc (c (Fin.last m).castSucc) (c (Fin.last m).succ))
    (fi : ∀ i : Fin m,
      Set.Icc (c i.castSucc.castSucc) (c i.castSucc.succ) →
      Set.Icc (c i.castSucc.castSucc) (c i.castSucc.succ)),
    IsAnnihilatingIcc (hc.1 (show (Fin.last m).castSucc < (Fin.last m).succ from Nat.lt_succ_self m)).le Tlast →
    (∀ i : Fin m, IsWeakFMapIcc (fi i)) →
    ((IsTNorm (corOp c Tlast fi) ∧ IsLeftContinuous (corOp c Tlast fi)) ↔
      (IsTNormIcc (hc.1 (show (Fin.last m).castSucc < (Fin.last m).succ from Nat.lt_succ_self m)).le Tlast ∧
       IsLeftContinuousIcc Tlast))

end Audit.A4765s29
