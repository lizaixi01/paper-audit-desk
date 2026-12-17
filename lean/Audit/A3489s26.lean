import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s26

abbrev EndSpins (m : ℕ) := (Fin m → Bool) × (Fin m → Bool)

def toggle (m : ℕ) (P : Fin m → Prop) [DecidablePred P] :
    Equiv.Perm (Fin m → Bool) := by
  let flip (s : Fin m → Bool) (i : Fin m) : Bool := if P i then !(s i) else s i
  have hinv : Function.Involutive flip := by
    intro s
    funext i
    by_cases hi : P i
    · have h : flip s i = !(s i) := if_pos hi
      have h' : flip (flip s) i = !(flip s i) := if_pos hi
      exact h'.trans ((congrArg Bool.not h).trans (Bool.not_not _))
    · have h : flip s i = s i := if_neg hi
      have h' : flip (flip s) i = flip s i := if_neg hi
      exact h'.trans h
  exact ⟨flip, flip, hinv, hinv⟩

def twist (n m : ℕ) : Equiv.Perm (EndSpins m) :=
  (toggle m (fun i => i.val % 2 = 0)).prodCongr
    (toggle m (fun i => (n - 1 - i.val) % 2 = 0))

def invert (m : ℕ) : Equiv.Perm (EndSpins m) :=
  (toggle m (fun _ => True)).prodCongr (toggle m (fun _ => True))

def borderSymmetries (n m : ℕ) : Subgroup (Equiv.Perm (EndSpins m)) :=
  Subgroup.closure ({Equiv.prodComm _ _, invert m, twist n m} :
    Set (Equiv.Perm (EndSpins m)))

noncomputable def classCount (n m : ℕ) : ℕ :=
  Nat.card (Quotient (MulAction.orbitRel (borderSymmetries n m) (EndSpins m)))

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ n m : ℕ, 0 < m → 2 * m ≤ n → 2 ≤ n →
    (classCount n m : ℝ) = (2 : ℝ) ^ (2 * (m : ℤ) - 3) + (2 : ℝ) ^ ((m : ℤ) - 2 + (n % 2 : ℕ))

end Audit.A3489s26
