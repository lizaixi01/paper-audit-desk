import Mathlib
import Audit.A2504
import Audit.A2504s12

set_option autoImplicit false

namespace Sub.S2504s12

theorem solution : Audit.A2504.claim_12 ↔ Audit.A2504s12.claim_1 := by
  have hLeft : ¬ Audit.A2504.claim_12 := Audit.A2504.refute_claim_12
  have hRight : ¬ Audit.A2504s12.claim_1 := by
    intro hImp
    have hShiftMk : ∀ (n : ℕ) [NeZero n] (v : Fin n → ZMod 4),
        Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set (Polynomial (ZMod 4))))
          (∑ j : Fin n, Polynomial.C (v ((finRotate n).symm j)) * Polynomial.X ^ j.val) =
        Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set (Polynomial (ZMod 4))))
          (Polynomial.X * ∑ j : Fin n, Polynomial.C (v j) * Polynomial.X ^ j.val) := by
      intro n hn v
      have hXn : Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set (Polynomial (ZMod 4))))
            (Polynomial.X ^ n) =
          Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set (Polynomial (ZMod 4)))) 1 := by
        rw [Ideal.Quotient.eq]
        exact Ideal.subset_span (Set.mem_singleton _)
      have hreindex : (∑ j : Fin n, Polynomial.C (v ((finRotate n).symm j)) * Polynomial.X ^ j.val) =
          ∑ k : Fin n, Polynomial.C (v k) * Polynomial.X ^ (finRotate n k).val := by
        apply Fintype.sum_equiv (finRotate n).symm
        intro j
        simp
      have hXsum : Polynomial.X * (∑ j : Fin n, Polynomial.C (v j) * Polynomial.X ^ j.val) =
          ∑ k : Fin n, Polynomial.C (v k) * Polynomial.X ^ (k.val + 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [pow_succ]
        ring
      have hterm : ∀ k : Fin n,
          Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set (Polynomial (ZMod 4))))
            (Polynomial.C (v k) * Polynomial.X ^ (finRotate n k).val) =
          Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set (Polynomial (ZMod 4))))
            (Polynomial.C (v k) * Polynomial.X ^ (k.val + 1)) := by
        intro k
        by_cases hk : k.val + 1 < n
        · have hval : (finRotate n k).val = k.val + 1 := by
            have h1n : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
            simp only [finRotate_apply, Fin.val_add, Fin.val_one', h1n, Nat.mod_eq_of_lt hk]
          rw [hval]
        · have hkn : k.val + 1 = n := by have hklt := k.isLt; omega
          have hval : (finRotate n k).val = 0 := by
            have hmod : (k.val + 1 % n) % n = (k.val + 1) % n := by
              rw [Nat.add_mod, Nat.mod_mod]
              exact (Nat.add_mod k.val 1 n).symm
            simp only [finRotate_apply, Fin.val_add, Fin.val_one', hmod, hkn, Nat.mod_self]
          rw [hval, pow_zero, hkn, map_mul, map_mul, hXn]
      rw [hreindex, hXsum]
      simp only [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      exact hterm k
    have hDouble : Audit.A2504s12.doubleCyclicHyp := by
      intro v hv
      obtain ⟨p, hp1, hp2⟩ := hv
      refine ⟨Polynomial.X * p, ?_, ?_⟩
      · calc Ideal.Quotient.mk Audit.A2504s12.I3
              (Audit.A2504s12.tauFirst (Audit.A2504s12.shiftBoth v).1)
            = Ideal.Quotient.mk Audit.A2504s12.I3
              (Polynomial.X * Audit.A2504s12.tauFirst v.1) := hShiftMk 3 v.1
          _ = Ideal.Quotient.mk Audit.A2504s12.I3
              ((Polynomial.X * p) * Audit.A2504s12.lPoly) := by
              simp only [map_mul, hp1, mul_assoc]
      · calc Ideal.Quotient.mk Audit.A2504s12.I63
              (Audit.A2504s12.tauSecond (Audit.A2504s12.shiftBoth v).2)
            = Ideal.Quotient.mk Audit.A2504s12.I63
              (Polynomial.X * Audit.A2504s12.tauSecond v.2) := hShiftMk 63 v.2
          _ = Ideal.Quotient.mk Audit.A2504s12.I63
              ((Polynomial.X * p) * (Audit.A2504s12.fPoly + 2 * Audit.A2504s12.gPoly)) := by
              simp only [map_mul, hp2, mul_assoc]
    have h4 : (4 : Polynomial (ZMod 4)) = 0 := by
      rw [show (4 : Polynomial (ZMod 4)) = Polynomial.C 4 by rfl, show (4 : ZMod 4) = 0 by decide, map_zero]
    have hEq : Audit.A2504s12.fPoly *
        (Polynomial.X ^ 7 + 2 * Polynomial.X ^ 6 + Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 +
          2 * Polynomial.X ^ 3 + Polynomial.X + 3) = Polynomial.X ^ 63 - 1 := by
      unfold Audit.A2504s12.fPoly
      linear_combination (1 + Polynomial.X + Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 + 4 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 5 + 5 * Polynomial.X ^ 6 + 7 * Polynomial.X ^ 7 + 6 * Polynomial.X ^ 8 + 7 * Polynomial.X ^ 9 + 6 * Polynomial.X ^ 10 + 6 * Polynomial.X ^ 11 + 8 * Polynomial.X ^ 12 + 6 * Polynomial.X ^ 13 + 5 * Polynomial.X ^ 14 + 5 * Polynomial.X ^ 15 + 4 * Polynomial.X ^ 16 + 3 * Polynomial.X ^ 17 + 5 * Polynomial.X ^ 18 + 5 * Polynomial.X ^ 19 + 2 * Polynomial.X ^ 20 + 2 * Polynomial.X ^ 21 + 5 * Polynomial.X ^ 22 + 3 * Polynomial.X ^ 23 + 3 * Polynomial.X ^ 24 + 5 * Polynomial.X ^ 25 + 3 * Polynomial.X ^ 26 + 2 * Polynomial.X ^ 27 + 5 * Polynomial.X ^ 28 + 3 * Polynomial.X ^ 29 + 2 * Polynomial.X ^ 30 + 5 * Polynomial.X ^ 31 + 4 * Polynomial.X ^ 32 + 4 * Polynomial.X ^ 33 + 5 * Polynomial.X ^ 34 + 5 * Polynomial.X ^ 35 + 4 * Polynomial.X ^ 36 + 4 * Polynomial.X ^ 37 + 5 * Polynomial.X ^ 38 + 6 * Polynomial.X ^ 39 + 5 * Polynomial.X ^ 40 + 4 * Polynomial.X ^ 41 + 3 * Polynomial.X ^ 42 + 4 * Polynomial.X ^ 43 + 3 * Polynomial.X ^ 44 + 3 * Polynomial.X ^ 45 + 3 * Polynomial.X ^ 46 + 2 * Polynomial.X ^ 47 + 2 * Polynomial.X ^ 48 + 4 * Polynomial.X ^ 49 + 3 * Polynomial.X ^ 50 + 3 * Polynomial.X ^ 51 + 5 * Polynomial.X ^ 52 + 5 * Polynomial.X ^ 53 + 6 * Polynomial.X ^ 54 + 7 * Polynomial.X ^ 55 + 6 * Polynomial.X ^ 56 + 5 * Polynomial.X ^ 57 + 5 * Polynomial.X ^ 58 + 4 * Polynomial.X ^ 59 + 3 * Polynomial.X ^ 60 + 2 * Polynomial.X ^ 61 + Polynomial.X ^ 62) * h4
    have hDvd3 : (Polynomial.X ^ 3 - 1) ∣
        (Polynomial.X ^ 7 + 2 * Polynomial.X ^ 6 + Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 +
          2 * Polynomial.X ^ 3 + Polynomial.X + 3) * Audit.A2504s12.lPoly := by
      refine ⟨Polynomial.X ^ 6 + 3 * Polynomial.X ^ 5 + 2 * Polynomial.X ^ 3 + 1, ?_⟩
      unfold Audit.A2504s12.lPoly
      linear_combination (1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 + 2 * Polynomial.X ^ 5 + Polynomial.X ^ 6 + Polynomial.X ^ 7) * h4
    have hDiv : Audit.A2504s12.divHyp :=
      ⟨Polynomial.X ^ 7 + 2 * Polynomial.X ^ 6 + Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 +
        2 * Polynomial.X ^ 3 + Polynomial.X + 3, hEq.symm, hDvd3,
       ⟨Polynomial.X ^ 7 + 2 * Polynomial.X ^ 6 + Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 +
        2 * Polynomial.X ^ 3 + Polynomial.X + 3, hEq.symm⟩,
       (by unfold Audit.A2504s12.gPoly; exact dvd_refl _)⟩
    have hAnte : Odd 3 ∧ Odd 63 ∧ Audit.A2504s12.doubleCyclicHyp ∧ Audit.A2504s12.divHyp :=
      ⟨⟨1, rfl⟩, ⟨31, rfl⟩, hDouble, hDiv⟩
    have hConseq := hImp hAnte
    have hLeeEq := hConseq.2.2.2.2.2.2.2
    have hMono : ∀ a b : ℕ, MvPolynomial.eval (fun _ : Fin 2 => 2)
        (MvPolynomial.monomial (Audit.A2504s12.exp2 a b) 1) = 2 ^ a * 2 ^ b := by
      intro a b
      have hne10 : (1 : Fin 2) ≠ 0 := by decide
      have hne01 : (0 : Fin 2) ≠ 1 := by decide
      have e0 : Audit.A2504s12.exp2 a b 0 = a := by
        simp [Audit.A2504s12.exp2, Finsupp.single_eq_of_ne hne10]
      have e1 : Audit.A2504s12.exp2 a b 1 = b := by
        simp [Audit.A2504s12.exp2, Finsupp.single_eq_of_ne hne01]
      simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, e0, e1]
    have hlee_le : ∀ x : ZMod 4, Audit.A2504s12.leeOf x ≤ 2 := by
      intro x
      unfold Audit.A2504s12.leeOf
      omega
    have hLeeDiv : (2 : ℕ) ^ 132 ∣
        MvPolynomial.eval (fun _ : Fin 2 => 2) Audit.A2504s12.leeEnum := by
      unfold Audit.A2504s12.leeEnum
      rw [map_sum]
      apply Finset.dvd_sum
      intro v _
      have hwt : Audit.A2504s12.leeWeight v ≤ 132 := by
        unfold Audit.A2504s12.leeWeight
        have h1 : (∑ i : Fin 3, Audit.A2504s12.leeOf (v.1 i)) ≤ ∑ _i : Fin 3, 2 :=
          Finset.sum_le_sum (fun i _ => hlee_le _)
        have h2 : (∑ j : Fin 63, Audit.A2504s12.leeOf (v.2 j)) ≤ ∑ _j : Fin 63, 2 :=
          Finset.sum_le_sum (fun j _ => hlee_le _)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1 h2
        omega
      by_cases hv : v ∈ Audit.A2504s12.codeSet
      · rw [if_pos hv, hMono, ← pow_add, Nat.sub_add_cancel hwt]
      · simp [if_neg hv]
    have hexpEval : MvPolynomial.eval (fun _ : Fin 2 => 2) Audit.A2504s12.explicitEnum =
        2 ^ 132 + 1260 * (2 ^ 76 * 2 ^ 56) + 2016 * (2 ^ 74 * 2 ^ 58) +
        756 * (2 ^ 72 * 2 ^ 60) + 2079 * (2 ^ 58 * 2 ^ 64) + 4160 * (2 ^ 56 * 2 ^ 66) +
        2079 * (2 ^ 54 * 2 ^ 68) + 756 * (2 ^ 50 * 2 ^ 72) + 2016 * (2 ^ 48 * 2 ^ 74) +
        1260 * (2 ^ 46 * 2 ^ 76) + 2 ^ 132 := by
      unfold Audit.A2504s12.explicitEnum
      simp only [map_add, map_mul, MvPolynomial.eval_C, hMono, pow_zero, mul_one, one_mul]
    have hrhs : 2 ^ 132 + 1260 * (2 ^ 76 * 2 ^ 56) + 2016 * (2 ^ 74 * 2 ^ 58) +
        756 * (2 ^ 72 * 2 ^ 60) + 2079 * (2 ^ 58 * 2 ^ 64) + 4160 * (2 ^ 56 * 2 ^ 66) +
        2079 * (2 ^ 54 * 2 ^ 68) + 756 * (2 ^ 50 * 2 ^ 72) + 2016 * (2 ^ 48 * 2 ^ 74) +
        1260 * (2 ^ 46 * 2 ^ 76) + 2 ^ 132 = (4034 * 1024 + 12350) * 2 ^ 122 := by ring
    rw [hLeeEq, hexpEval, hrhs] at hLeeDiv
    have h1024 : 1024 ∣ 4034 * 1024 + 12350 := by
      have h132 : (2 : ℕ) ^ 132 = 1024 * 2 ^ 122 := by norm_num
      rw [h132] at hLeeDiv
      exact (Nat.mul_dvd_mul_iff_right (by positivity : 0 < 2 ^ 122)).mp hLeeDiv
    omega
  exact ⟨fun h => absurd h hLeft, fun h => absurd h hRight⟩

end Sub.S2504s12
