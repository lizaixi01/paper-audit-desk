import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s20

def opR (N : ℕ) : Equiv.Perm (Fin N → ℤ) where
  toFun s i := s i.rev
  invFun s i := s i.rev
  left_inv := by
    intro s
    funext i
    simp
  right_inv := by
    intro s
    funext i
    simp

def opC (N : ℕ) : Equiv.Perm (Fin N → ℤ) where
  toFun s i := - s i
  invFun s i := - s i
  left_inv := by
    intro s
    funext i
    simp
  right_inv := by
    intro s
    funext i
    simp

def opA (N : ℕ) : Equiv.Perm (Fin N → ℤ) where
  toFun s i := (-1 : ℤ) ^ i.val * s i
  invFun s i := (-1 : ℤ) ^ i.val * s i
  left_inv := by
    intro s
    funext i
    show (-1 : ℤ) ^ i.val * ((-1 : ℤ) ^ i.val * s i) = s i
    rw [← mul_assoc, ← pow_add]
    have h : Even (i.val + i.val) := ⟨i.val, rfl⟩
    rw [h.neg_one_pow]
    simp
  right_inv := by
    intro s
    funext i
    show (-1 : ℤ) ^ i.val * ((-1 : ℤ) ^ i.val * s i) = s i
    rw [← mul_assoc, ← pow_add]
    have h : Even (i.val + i.val) := ⟨i.val, rfl⟩
    rw [h.neg_one_pow]
    simp

def Ggen (N : ℕ) : Subgroup (Equiv.Perm (Fin N → ℤ)) :=
  Subgroup.closure {opR N, opC N, opA N}

def claim_1 : Prop :=
  (∀ N : ℕ, Even N → 2 ≤ N →
    (Ggen N).carrier = {1, opR N, opC N, opA N, opR N * opA N, opA N * opR N, opR N * opC N, opA N * opC N} ∧
    Nat.card ↥(Ggen N) = 8 ∧
    (∃ g ∈ Ggen N, ∃ h ∈ Ggen N, g * h ≠ h * g) ∧
    Nonempty (↥(Ggen N) ≃* DihedralGroup 4)) ∧
  (∀ N : ℕ, Odd N → 3 ≤ N →
    (Ggen N).carrier = {1, opR N, opC N, opA N, opR N * opC N, opR N * opA N, opC N * opA N, opR N * opC N * opA N} ∧
    Nat.card ↥(Ggen N) = 8 ∧
    (∀ g ∈ Ggen N, ∀ h ∈ Ggen N, g * h = h * g) ∧
    (∀ g ∈ Ggen N, g ^ 2 = 1))

end Audit.A3489s20
