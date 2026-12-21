import Mathlib
import Audit.A3485
import Audit.A3485s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3485s15

private lemma unitSum_plane_eq_card (n d e : ℕ) (r s : ℤ) :
    Audit.A3485.unitSum n (Audit.A3485.plane d e r s) =
    ((((Finset.Icc 1 n).filter (fun a : ℕ =>
      Nat.Coprime a n ∧ (d : ℤ) ∣ ((a : ℤ) - r) ∧ (e : ℤ) ∣ ((a : ℤ) - s))).card : ℚ) : ℂ) := by
  rw [Audit.A3485.unitSum]
  have hcongr :
      ∑ a ∈ (Finset.Ioc 0 n).filter (fun a => a.Coprime n), Audit.A3485.plane d e r s a =
      ∑ _a ∈ (Finset.Icc 1 n).filter (fun a : ℕ =>
        Nat.Coprime a n ∧ (d : ℤ) ∣ ((a : ℤ) - r) ∧ (e : ℤ) ∣ ((a : ℤ) - s)), (1 : ℂ) := by
    have hIoc : Finset.Ioc 0 n = Finset.Icc 1 n := by
      ext a; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [hIoc]
    have hmod_d : ∀ a : ℕ, ((a : ZMod d) = (r : ZMod d)) ↔ (d : ℤ) ∣ ((a : ℤ) - r) := by
      intro a
      rw [← sub_eq_zero,
        show ((a : ZMod d) - (r : ZMod d)) = (((a : ℤ) - r : ℤ) : ZMod d) by push_cast; rfl,
        CharP.intCast_eq_zero_iff (ZMod d) d]
    have hmod_e : ∀ a : ℕ, ((a : ZMod e) = (s : ZMod e)) ↔ (e : ℤ) ∣ ((a : ℤ) - s) := by
      intro a
      rw [← sub_eq_zero,
        show ((a : ZMod e) - (s : ZMod e)) = (((a : ℤ) - s : ℤ) : ZMod e) by push_cast; rfl,
        CharP.intCast_eq_zero_iff (ZMod e) e]
    simp only [Audit.A3485.plane, hmod_d, hmod_e]
    rw [← Finset.sum_filter, Finset.filter_filter]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, Rat.cast_natCast]

theorem solution : Audit.A3485.claim_15 ↔ Audit.A3485s15.claim_1 := by
  have hinj : Function.Injective (Rat.cast : ℚ → ℂ) := Rat.cast_injective
  constructor
  · intro h15 n d e r s hn _ _ hd he hr hs hg
    have hr' : r.natAbs.Coprime d := by simpa [Int.gcd, Nat.Coprime] using hr
    have hs' : s.natAbs.Coprime e := by simpa [Int.gcd, Nat.Coprime] using hs
    obtain ⟨h1, h2, h3⟩ := h15 n d e hn hd he r s hr' hs' hg
    rw [unitSum_plane_eq_card] at h1 h2 h3
    have h1q :
        (((Finset.Icc 1 n).filter (fun a : ℕ =>
          Nat.Coprime a n ∧ (d : ℤ) ∣ ((a : ℤ) - r) ∧ (e : ℤ) ∣ ((a : ℤ) - s))).card : ℚ) =
        ((n : ℚ) / (Nat.lcm d e : ℚ)) *
          (∑ δ ∈ n.divisors.filter (fun δ : ℕ => Nat.Coprime δ (d * e)),
            ((ArithmeticFunction.moebius δ : ℤ) : ℚ) / (δ : ℚ)) :=
      hinj (by push_cast; push_cast at h1; exact h1)
    have h2q :
        (((Finset.Icc 1 n).filter (fun a : ℕ =>
          Nat.Coprime a n ∧ (d : ℤ) ∣ ((a : ℤ) - r) ∧ (e : ℤ) ∣ ((a : ℤ) - s))).card : ℚ) =
        ((n : ℚ) / (Nat.lcm d e : ℚ)) *
          (((Nat.totient n : ℚ) / (n : ℚ)) /
            ((Nat.totient (d * e) : ℚ) / ((d * e : ℕ) : ℚ))) :=
      hinj (by push_cast; push_cast at h2; exact h2)
    have h3q :
        (((Finset.Icc 1 n).filter (fun a : ℕ =>
          Nat.Coprime a n ∧ (d : ℤ) ∣ ((a : ℤ) - r) ∧ (e : ℤ) ∣ ((a : ℤ) - s))).card : ℚ) =
        ((Nat.totient n : ℚ) / (Nat.totient (d * e) : ℚ)) * (Nat.gcd d e : ℚ) :=
      hinj (by push_cast; push_cast at h3; exact h3)
    exact ⟨h1q, h1q.symm.trans h2q, h2q.symm.trans h3q⟩
  · intro h1 n d e hn hd he r s hr hs hg
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he hn
    have hr' : Int.gcd r (d : ℤ) = 1 := by simpa [Int.gcd, Nat.Coprime] using hr
    have hs' : Int.gcd s (e : ℤ) = 1 := by simpa [Int.gcd, Nat.Coprime] using hs
    obtain ⟨h1q, h2q, h3q⟩ := h1 n d e r s hn hd_pos he_pos hd he hr' hs' hg
    have hs2q := h1q.trans h2q
    have hs3q := hs2q.trans h3q
    refine ⟨?_, ?_, ?_⟩
    · rw [unitSum_plane_eq_card]
      have h := congr_arg (Rat.cast : ℚ → ℂ) h1q
      push_cast at h ⊢
      exact h
    · rw [unitSum_plane_eq_card]
      have h := congr_arg (Rat.cast : ℚ → ℂ) hs2q
      push_cast at h ⊢
      exact h
    · rw [unitSum_plane_eq_card]
      have h := congr_arg (Rat.cast : ℚ → ℂ) hs3q
      push_cast at h ⊢
      exact h

end Sub.S3485s15
