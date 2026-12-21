import Mathlib
import Audit.A3485
import Audit.A3485s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3485s1

theorem solution : Audit.A3485.claim_1 ↔ Audit.A3485s1.claim_1 := by
  have hIoc : ∀ k : ℕ, Finset.Ioc (0 : ℕ) k = Finset.Icc 1 k := by
    intro k
    ext a
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hcong : ∀ (m x : ℕ) (t : ℤ),
      ((x : ZMod m) = (t : ZMod m)) ↔ ((x : ℤ) % (m : ℤ) = t % (m : ℤ)) := by
    intro m x t
    rw [← Int.cast_natCast x, ZMod.intCast_eq_intCast_iff]
    rfl
  have hS : ∀ (n d e : ℕ) (r s : ℤ),
      Audit.A3485.unitSum n (Audit.A3485.plane d e r s) =
        ((Finset.sum
          (Finset.filter
            (fun (a : ℕ) =>
              Nat.Coprime a n ∧ (a : ℤ) % (d : ℤ) = r % (d : ℤ) ∧
              (a : ℤ) % (e : ℤ) = s % (e : ℤ))
            (Finset.Icc (1 : ℕ) n))
          (fun (_ : ℕ) => (1 : ℤ)) : ℤ) : ℂ) := by
    intro n d e r s
    unfold Audit.A3485.unitSum Audit.A3485.plane
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_filter, hIoc n,
      Int.cast_sum]
    refine Finset.sum_congr ?_ (fun _ _ => Int.cast_one.symm)
    ext a
    simp only [Finset.mem_filter, hcong]
  have hM1 : ∀ (n d e : ℕ) (r s : ℤ),
      Finset.sum
        (Finset.filter
          (fun (a : ℕ) => ((a : ℕ) : ZMod d) = r ∧ (a : ZMod e) = s)
          (Finset.Ioc 0 n))
        (fun (a : ℕ) =>
          Finset.sum (Nat.divisors (Nat.gcd a n))
            (fun (δ : ℕ) => (ArithmeticFunction.moebius δ : ℂ))) =
      ((Finset.sum
        (Finset.filter
          (fun (a : ℕ) =>
            (a : ℤ) % (d : ℤ) = r % (d : ℤ) ∧ (a : ℤ) % (e : ℤ) = s % (e : ℤ))
          (Finset.Icc (1 : ℕ) n))
        (fun (a : ℕ) =>
          Finset.sum (Nat.divisors (Nat.gcd a n))
            (fun (δ : ℕ) => ArithmeticFunction.moebius δ)) : ℤ) : ℂ) := by
    intro n d e r s
    rw [hIoc n, Int.cast_sum]
    refine Finset.sum_congr ?_ (fun a _ => by rw [Int.cast_sum])
    ext a
    simp only [Finset.mem_filter, hcong]
  have hM2 : ∀ (n d e : ℕ) (r s : ℤ),
      Finset.sum (Nat.divisors n) (fun (δ : ℕ) =>
        (ArithmeticFunction.moebius δ : ℂ) *
          Finset.sum (Finset.Ioc 0 (n / δ)) (fun (j : ℕ) =>
            Audit.A3485.plane d e r s (δ * j))) =
      ((Finset.sum (Nat.divisors n) (fun (δ : ℕ) =>
        ArithmeticFunction.moebius δ *
          Finset.sum
            (Finset.filter
              (fun (j : ℕ) =>
                ((δ : ℤ) * (j : ℤ)) % (d : ℤ) = r % (d : ℤ) ∧
                ((δ : ℤ) * (j : ℤ)) % (e : ℤ) = s % (e : ℤ))
              (Finset.Icc (1 : ℕ) (n / δ)))
            (fun (_ : ℕ) => (1 : ℤ))) : ℤ) : ℂ) := by
    intro n d e r s
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl (fun δ _ => ?_)
    rw [Int.cast_mul, Int.cast_sum]
    refine congrArg ((ArithmeticFunction.moebius δ : ℂ) * ·) ?_
    unfold Audit.A3485.plane
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hIoc (n / δ)]
    refine Finset.sum_congr ?_ (fun _ _ => Int.cast_one.symm)
    ext j
    simp only [Finset.mem_filter, hcong]
    simp only [Nat.cast_mul]
  constructor
  · intro h n d e hn _ _ hd he r s
    obtain ⟨h1, h2⟩ := h n d e hn hd he r s
    rw [hS n d e r s, hM1 n d e r s, Int.cast_inj] at h1
    rw [hS n d e r s, hM2 n d e r s, Int.cast_inj] at h2
    dsimp only
    exact ⟨h1, h1.symm.trans h2⟩
  · intro h n d e hn hd he r s
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
    have hepos : 0 < e := Nat.pos_of_dvd_of_pos he hn
    obtain ⟨h1, h2⟩ := h n d e hn hdpos hepos hd he r s
    rw [hS n d e r s, hM1 n d e r s, hM2 n d e r s, Int.cast_inj, Int.cast_inj]
    exact ⟨h1, h1.trans h2⟩

end Sub.S3485s1
