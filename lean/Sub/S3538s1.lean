import Mathlib
import Audit.A3538
import Audit.A3538s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3538s1

theorem solution : Audit.A3538.claim_1 ↔ Audit.A3538s1.claim_1 := by
  have hfold : ∀ l : List ℕ, ∀ a : ℕ,
      List.foldl (fun acc d => acc * 10 + d) a l
        = a * 10 ^ l.length + List.foldl (fun acc d => acc * 10 + d) 0 l := by
    intro l
    induction l with
    | nil =>
      intro a
      simp
    | cons b l ih =>
      intro a
      simp only [List.foldl_cons, List.length_cons, zero_mul, zero_add]
      rw [ih (a * 10 + b), ih b]
      ring
  have hrev : ∀ n : ℕ, Audit.A3538.revB 10 n = Audit.A3538s1.r10 n := by
    intro n
    have h : ∀ l : List ℕ,
        Nat.ofDigits 10 l.reverse = l.foldl (fun acc d => acc * 10 + d) 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.reverse_cons, Nat.ofDigits_append, List.foldl_cons]
        rw [ih]
        simp [Nat.ofDigits, List.foldr]
        rw [hfold l a]
        ring
    exact h (Nat.digits 10 n)
  have hv : ∀ n : ℕ, (Audit.A3538.vFun n : ℤ) = Audit.A3538s1.vfun n := by
    intro n
    simp only [Audit.A3538.vFun, Audit.A3538s1.vfun, Audit.A3538s1.iota, Nat.cast_sum,
      Nat.cast_add, gt_iff_lt]
  have hpal : ∀ n : ℕ, Audit.A3538.isVP 10 n ↔ Audit.A3538s1.IsVPalindrome n := by
    intro n
    have hcast : Audit.A3538.vFun n = Audit.A3538.vFun (Audit.A3538s1.r10 n) ↔
        Audit.A3538s1.vfun n = Audit.A3538s1.vfun (Audit.A3538s1.r10 n) := by
      rw [← hv n, ← hv (Audit.A3538s1.r10 n), Nat.cast_inj]
    simp only [Audit.A3538.isVP, Audit.A3538s1.IsVPalindrome, hrev n, ge_iff_le]
    rw [hcast]
    exact and_iff_right (by decide)
  have hrhs : ∀ p : ℕ,
      (Nat.Prime p ∧ ∃ m : ℕ, 4 ≤ m ∧ p = 5 * 10 ^ m - 1 ∧ Nat.Prime (5 * 10 ^ m - 3)) ↔
      (∃ m : ℕ, m ≥ 4 ∧ p = 5 * 10 ^ m - 1 ∧ Nat.Prime (5 * 10 ^ m - 1) ∧
        Nat.Prime (5 * 10 ^ m - 3)) := by
    intro p
    constructor
    · rintro ⟨hp, m, hm, rfl, h3⟩
      exact ⟨m, hm, rfl, hp, h3⟩
    · rintro ⟨m, hm, rfl, hp, h3⟩
      exact ⟨hp, m, hm, rfl, h3⟩
  constructor
  · intro h p
    rw [← hpal p, h p, hrhs p]
  · intro h p
    rw [hpal p, h p, ← hrhs p]

end Sub.S3538s1
