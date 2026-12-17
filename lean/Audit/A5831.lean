import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5831

open Equiv Equiv.Perm

def claim_2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ w : Perm (Fin n),
    (∃ u : Perm (Fin n), u ^ 2 = w) →
    Even (w.cycleType.filter Even).card

def luoEE {n : ℕ} (w : Perm (Fin n)) : Prop :=
  Even (w.cycleType.filter Even).card

noncomputable def luoE (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w : Perm (Fin n) => luoEE w)).card

noncomputable def luoO (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w : Perm (Fin n) => Odd (w.cycleType.filter Even).card)).card

def claim_5 : Prop := ∀ n : ℕ, 1 < n → luoE n = luoO n
def claim_6 : Prop := ∀ n : ℕ, 0 < n → luoE (2*n+1) = (2*n+1)*luoE (2*n)

noncomputable def luoLengths {n : ℕ} (w : Perm (Fin n)) : Multiset ℕ :=
  w.cycleType + Multiset.replicate (n - w.support.card) 1

def claim_1 : Prop := ∀ n m : ℕ, 0 < n → 0 < m → m ≤ n →
    ∀ u : Perm (Fin n), luoLengths u = {m} + Multiset.replicate (n-m) 1 →
    (Even m → luoLengths (u^2) =
      ({m/2, m/2} : Multiset ℕ) + Multiset.replicate (n-m) 1) ∧
    (Odd m → luoLengths (u^2) = {m} + Multiset.replicate (n-m) 1)

def luoType {n : ℕ} (i : ℕ) (w : Perm (Fin n)) : Prop :=
  let oddLengths := (luoLengths w).filter Odd
  let typeOne := oddLengths = Multiset.replicate (n%2) 1
  let typeTwo := ∀ m ∈ luoLengths w, Odd m
  luoEE w ∧ ((i = 1 ∧ typeOne) ∨ (i = 2 ∧ typeTwo) ∨
    (i = 3 ∧ ¬typeOne ∧ ¬typeTwo))

noncomputable def luoCount (n i : ℕ) (sq : Bool) : ℕ := by
  classical
  exact (Finset.univ.filter fun w : Perm (Fin n) =>
    luoType i w ∧ (sq = true → ∃ u : Perm (Fin n), u^2 = w)).card

def claim_3 : Prop := ∀ n i : ℕ, 0 < n → 1 ≤ i → i ≤ 3 →
  luoCount (2*n+1) i false = (2*n+1) * luoCount (2*n) i false

def claim_4 : Prop := ∀ n i : ℕ, 0 < n → 1 ≤ i → i ≤ 3 →
  luoCount (2*n+1) i true = (2*n+1) * luoCount (2*n) i true

def claim_7 : Prop := ∀ n c : ℕ, 0 < c → c < n →
  ∀ A : Finset (Fin (2*n+1)), A.card = 2*c+1 →
  Nonempty ({w : Perm (Fin (2*n+1)) // luoType 3 w ∧
    ∀ x, x ∈ A ↔ Odd (Function.minimalPeriod w x)} ≃
    ({u : Perm (Fin (2*n-2*c)) // luoType 1 u} ×
     {v : Perm (Fin (2*c+1)) // luoType 2 v}))

open Equiv Equiv.Perm Function

open Equiv Equiv.Perm Function

open Equiv Equiv.Perm Function

end Audit.A5831
