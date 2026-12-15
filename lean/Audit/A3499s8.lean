import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3499s8

def pfpSuffix (α : Type) [LinearOrder α] (T : ℕ → α) (n i : ℕ) : List α :=
  (List.range (n - i)).map (fun j => T (i + j))

def pfpSA (α : Type) [LinearOrder α] (T : ℕ → α) (n : ℕ) : List ℕ :=
  (List.range n).mergeSort (fun a b => pfpSuffix α T n a ≤ pfpSuffix α T n b)

def pfpBWT (α : Type) [LinearOrder α] (T : ℕ → α) (n : ℕ) : List α :=
  (pfpSA α T n).map (fun i => T ((i + n - 1) % n))

def pfpRank {α : Type} [DecidableEq α] (B : List α) (c : α) (i : ℕ) : ℕ :=
  ((B.take (i + 1)).filter (fun a => a = c)).length

def pfpC (α : Type) [LinearOrder α] (T : ℕ → α) (n : ℕ) (c : α) : ℕ :=
  ((List.range n).filter (fun j => T j < c)).length

def pfpIntervalIdx (α : Type) [LinearOrder α] (T : ℕ → α) (n : ℕ) (Q : List α) : List ℕ :=
  (List.range (pfpSA α T n).length).filter
    (fun j => Q.IsPrefix (pfpSuffix α T n ((pfpSA α T n).getD j 0)))

def pfpI (α : Type) [LinearOrder α] (T : ℕ → α) (n : ℕ) (Q : List α) : ℕ × ℕ :=
  ((pfpIntervalIdx α T n Q).headD 0, (pfpIntervalIdx α T n Q).getLastD 0)

def pfpPat (α : Type) (P : ℕ → α) (a b : ℕ) : List α :=
  (List.range (b + 1 - a)).map (fun j => P (a + j))

def claim_1 : Prop :=
  ∀ (α : Type) [LinearOrder α] (T : ℕ → α) (n : ℕ) (P : ℕ → α) (m i : ℕ),
    1 ≤ i → i < m →
    let b := (pfpI α T n (pfpPat α P i (m - 1))).1
    let e := (pfpI α T n (pfpPat α P i (m - 1))).2
    (pfpI α T n (pfpPat α P (i - 1) (m - 1))).1
      = pfpRank (pfpBWT α T n) (P (i - 1)) (b - 1) + pfpC α T n (P (i + 1)) + 1
    ∧ (pfpI α T n (pfpPat α P (i - 1) (m - 1))).2
      = pfpRank (pfpBWT α T n) (P (i - 1)) e + pfpC α T n (P (i + 1))

end Audit.A3499s8
