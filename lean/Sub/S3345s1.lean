import Mathlib
import Audit.A3345
import Audit.A3345s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3345s1

open Audit.A3345 Audit.A3345s1 Finset

private theorem hEq (n : ℕ) : H n = jacH n := by
  have v : Icc 1 n = Ico 1 (n+1) := by ext; simp <;> omega
  unfold H jacH q jacQ
  rw [v,prod_Ico_eq_prod_range]
  simp [Nat.add_comm 1]

private theorem pairSum (f : ℤ → RatFunc ℚ) (ev : ∀ k, f (-k) = f k) (n : ℕ) :
    (∑ k ∈ Icc (-(n : ℤ)) n, f k) = f 0 + ∑ k ∈ range n, 2 * f ((k+1 : ℕ) : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have v : Icc (-((n+1 : ℕ) : ℤ)) ((n+1 : ℕ) : ℤ) =
        insert (-((n+1 : ℕ) : ℤ)) (insert ((n+1 : ℕ) : ℤ) (Icc (-(n : ℤ)) n)) := by
      ext; simp <;> omega
    rw [v,sum_insert (by simp <;> omega),sum_insert (by simp <;> omega),ev,ih,sum_range_succ]
    ring

private theorem frac (k : ℤ) :
    4 * (-jacQ) ^ (-k) / (1+jacQ ^ (-k))^2 = 4 * (-jacQ) ^ k / (1+jacQ ^ k)^2 := by
  have q0 : jacQ ≠ 0 := RatFunc.X_ne_zero
  have a := zpow_ne_zero k q0
  have b := zpow_ne_zero k (neg_ne_zero.mpr q0)
  have eq : (jacQ ^ k)^2 = ((-jacQ) ^ k)^2 := by
    rw [← zpow_natCast,← zpow_natCast (a := (-jacQ)^k),← zpow_mul,← zpow_mul,
       mul_comm k, zpow_mul,zpow_mul, zpow_natCast,zpow_natCast,neg_sq]
  have inv : 1 + (jacQ ^ k)⁻¹ = (1+jacQ ^ k) / jacQ ^ k := by
    rw [add_div,one_div,div_self a,add_comm]
  rw [zpow_neg,zpow_neg,inv,div_pow,div_div_eq_mul_div,eq,mul_assoc,
      pow_two ((-jacQ)^k),inv_mul_cancel_left₀ b]

private noncomputable def part (n : ℕ) (k : ℤ) :=
  4 * (-jacQ) ^ k / (1+jacQ ^ k)^2 * jacH n ^ 2 *
    jacH ((n : ℤ)+k).toNat * jacH ((n : ℤ)-k).toNat

private theorem partSymm (n : ℕ) (k : ℤ) : part n (-k) = part n k := by
  unfold part
  rw [frac,sub_neg_eq_add,← sub_eq_add_neg,mul_right_comm]

private theorem partNat (n k : ℕ) : part n k = jacF₁ n k := by
  simp [part,jacF₁, show ((n:ℤ)+k).toNat = n+k by omega, show ((n:ℤ)-k).toNat = n-k by omega]

private theorem summed (n : ℕ) : (∑ k ∈ Icc (-(n : ℤ)) n, part n k) =
    jacF₁ n 0 + ∑ k ∈ range n, 2 * jacF₁ n (k+1) := by
  rw [pairSum _ (partSymm n)]
  simp only [partNat,show part n 0 = jacF₁ n 0 from partNat n 0]

theorem solution : Audit.A3345.claim_1 ↔ Audit.A3345s1.claim_1 := by
  unfold Audit.A3345.claim_1 Audit.A3345s1.claim_1
  simp only [hEq]
  constructor
  · intro h z hz
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hz
    rw [Int.toNat_natCast]
    exact (summed n).trans (h n)
  · intro h n
    have g := h n (by omega)
    rw [Int.toNat_natCast] at g
    exact (summed n).symm.trans g

end Sub.S3345s1
