import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s20

def reverseSpin (N : ℕ) : Equiv.Perm (Fin N → Bool) :=
  Function.Involutive.toPerm (fun s i => s (Fin.rev i)) (by
    intro s
    funext i
    simp)

def complementSpin (N : ℕ) : Equiv.Perm (Fin N → Bool) :=
  Function.Involutive.toPerm (fun s i => !(s i)) (by
    intro s
    funext i
    simp)

def alternateSpin (N : ℕ) : Equiv.Perm (Fin N → Bool) :=
  Function.Involutive.toPerm
    (fun s i => if i.val % 2 = 0 then !(s i) else s i) (by
    intro s
    funext i
    by_cases h : i.val % 2 = 0 <;> simp [h])

def symmetryGroup (N : ℕ) : Subgroup (Equiv.Perm (Fin N → Bool)) :=
  Subgroup.closure {1, reverseSpin N, complementSpin N, alternateSpin N}

def claim_1 : Prop :=
  ∀ N : ℕ,
    (Even N →
      Nat.card (symmetryGroup N) = 8 ∧
      ¬ (∀ a b : symmetryGroup N, a * b = b * a) ∧
      Nonempty (symmetryGroup N ≃* DihedralGroup 4)) ∧
    (Odd N →
      Nat.card (symmetryGroup N) = 8 ∧
      (∀ a b : symmetryGroup N, a * b = b * a) ∧
      ∀ g : symmetryGroup N, g ^ 2 = 1)

end Audit.A3489s20
