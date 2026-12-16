import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s4

def corr (N : Nat) (s : Fin N → Int) (k : Nat) : Int :=
  ∑ j : Fin (N - k),
    s ⟨j.val, by have hj : j.val < N - k := j.isLt; omega⟩ *
      s ⟨j.val + k, by have hj : j.val < N - k := j.isLt; omega⟩

def enrg (N : Nat) (s : Fin N → Int) : Int :=
  ∑ k ∈ Finset.Ico 1 N, (corr N s k) ^ 2

def agrees (N m : Nat) (s t : Fin N → Int) : Prop :=
  ∀ i : Fin N, i.val < m ∨ N - m ≤ i.val → s i = t i

def freeSet (N m : Nat) (s : Fin N → Int) : Set (Fin N → Int) :=
  {t : Fin N → Int | agrees N m s t ∧ ∀ i, t i = 1 ∨ t i = -1}

def claim_1 : Prop :=
  ∀ (N m : Nat), 0 < N → 2 * m ≤ N →
    ∀ (s : Fin N → Int), (∀ i, s i = 1 ∨ s i = -1) →
      let E_min := sInf (enrg N '' freeSet N m s)
      let sum_min_sq := ∑ k ∈ Finset.Ico 1 N,
        sInf (Set.image (fun t => (corr N t k) ^ 2) (freeSet N m s))
      let sum_min_abs_sq := ∑ k ∈ Finset.Ico 1 N,
        (sInf (Set.image (fun t => |corr N t k|) (freeSet N m s))) ^ 2
      sum_min_sq = sum_min_abs_sq ∧ sum_min_sq ≤ E_min

end Audit.A3489s4
