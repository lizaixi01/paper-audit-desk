import Mathlib
import Audit.A3454
import Audit.A3454s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3454s19

theorem solution : Audit.A3454.claim_19 ↔ Audit.A3454s19.claim_1 := by
  have hmin_iff : ∀ {F : Type} [Field F] [DecidableEq F] {n : ℕ}
      (C : Submodule F (Fin n → F)) (d : ℕ),
      Audit.A3454.minDist C = d ↔ Audit.A3454s19.hasMinDist C d := by
    intro F _ _ n C d
    have hwt_eq : ∀ c : Fin n → F, Audit.A3454.wt c = Audit.A3454s19.hammingWeight c := by
      intro c
      unfold Audit.A3454.wt Audit.A3454s19.hammingWeight
      congr 1
    unfold Audit.A3454.minDist Audit.A3454s19.hasMinDist
    by_cases hne : ∃ c ∈ C, c ≠ 0
    · have hCne : C ≠ ⊥ := by
        intro hbot
        obtain ⟨c, hc, hcnz⟩ := hne
        rw [hbot] at hc
        simp only [Submodule.mem_bot] at hc
        exact hcnz hc
      have hSne : ({ w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ Audit.A3454.wt c = w }).Nonempty := by
        obtain ⟨c, hc, hcnz⟩ := hne
        exact ⟨Audit.A3454.wt c, c, hc, hcnz, rfl⟩
      rw [if_pos hne]
      constructor
      · intro hd
        refine ⟨?_, Or.inr ⟨hCne, ?_⟩⟩
        · intro c hc hcnz
          rw [← hd, ← hwt_eq c]
          exact Nat.sInf_le ⟨c, hc, hcnz, rfl⟩
        · have hmem : d ∈ { w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ Audit.A3454.wt c = w } := by
            rw [← hd]
            exact Nat.sInf_mem hSne
          obtain ⟨c, hc, hcnz, hwt⟩ := hmem
          exact ⟨c, hc, hcnz, by rw [← hwt_eq c]; exact hwt⟩
      · rintro ⟨hlb, ⟨hbot, _⟩ | ⟨_, c, hc, hcnz, hwt⟩⟩
        · exfalso
          exact hCne hbot
        · apply le_antisymm
          · exact Nat.sInf_le ⟨c, hc, hcnz, by rw [hwt_eq c]; exact hwt⟩
          · obtain ⟨c₁, hc₁, hc₁nz, hwt₁⟩ := Nat.sInf_mem hSne
            rw [← hwt₁, hwt_eq c₁]
            exact hlb c₁ hc₁ hc₁nz
    · have hCbot : C = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro c hc
        by_cases hcnz : c = 0
        · exact hcnz
        · exfalso
          exact hne ⟨c, hc, hcnz⟩
      rw [if_neg hne]
      constructor
      · intro hd
        refine ⟨?_, Or.inl ⟨hCbot, hd.symm⟩⟩
        intro c hc hcnz
        exfalso
        exact hne ⟨c, hc, hcnz⟩
      · rintro ⟨_, ⟨_, hd⟩ | ⟨hCne, _⟩⟩
        · exact hd.symm
        · exfalso
          exact hCne hCbot
  have hlcd_iff : ∀ (p m : ℕ), Nat.Prime p → 0 < m →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = (p ^ m) ^ 2 →
      ∀ {n : ℕ} (C : Submodule F (Fin n → F)),
      Audit.A3454.IsHermitianLCD (p ^ m) C ↔ Audit.A3454s19.isHermitianLCD (p ^ m) C := by
    intro p m hp _hm F _ _ _ hcard n C
    obtain ⟨c₀, hc₀⟩ := CharP.exists F
    haveI : CharP F c₀ := hc₀
    have hc₀_ne : c₀ ≠ 0 := by
      intro h0
      subst h0
      have hninj : ¬ Function.Injective (Nat.cast : ℕ → F) := not_injective_infinite_finite _
      apply hninj
      intro a b hab
      by_cases hle : a ≤ b
      · have hsub : ((b - a : ℕ) : F) = 0 := by rw [Nat.cast_sub hle, hab, sub_self]
        have hdvd : 0 ∣ b - a := (CharP.cast_eq_zero_iff F 0 (b - a)).mp hsub
        rw [zero_dvd_iff] at hdvd
        omega
      · have hsub : ((a - b : ℕ) : F) = 0 := by rw [Nat.cast_sub (by omega), hab, sub_self]
        have hdvd : 0 ∣ a - b := (CharP.cast_eq_zero_iff F 0 (a - b)).mp hsub
        rw [zero_dvd_iff] at hdvd
        omega
    have hc₀_prime : Nat.Prime c₀ := (CharP.char_is_prime_or_zero F c₀).resolve_right hc₀_ne
    have hdvd_card : c₀ ∣ Fintype.card F := by
      have hord : addOrderOf (1 : F) = c₀ := by
        rw [addOrderOf_eq_iff (Nat.pos_of_ne_zero hc₀_ne)]
        refine ⟨by rw [nsmul_one, CharP.cast_eq_zero F c₀], fun d hd_lt hd_pos => ?_⟩
        rw [nsmul_one]
        intro hd0
        have hdvd := (CharP.cast_eq_zero_iff F c₀ d).mp hd0
        exact Nat.not_lt.mpr (Nat.le_of_dvd hd_pos hdvd) hd_lt
      rw [← hord]
      exact addOrderOf_dvd_card
    have hc₀_eq : c₀ = p := by
      rw [hcard, ← pow_mul] at hdvd_card
      exact (Nat.prime_dvd_prime_iff_eq hc₀_prime hp).mp (hc₀_prime.dvd_of_dvd_pow hdvd_card)
    haveI : CharP F p := hc₀_eq ▸ hc₀
    have hadd_p : ∀ a b : F, (a + b) ^ p = a ^ p + b ^ p := by
      intro a b
      rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one,
        Nat.sub_self, pow_zero, mul_one]
      have hrest : ∑ i ∈ Finset.range p, a ^ i * b ^ (p - i) * ↑(p.choose i) = b ^ p := by
        rw [Finset.sum_eq_single 0]
        · rw [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
        · intro i hi hne
          have hlt : i < p := Finset.mem_range.mp hi
          have hdvd : p ∣ p.choose i := hp.dvd_choose_self hne hlt
          rw [(CharP.cast_eq_zero_iff F p (p.choose i)).mpr hdvd, mul_zero]
        · intro h0
          exfalso
          exact h0 (Finset.mem_range.mpr hp.pos)
      rw [hrest, add_comm]
    have hfrob_sum : ∀ (s : Finset (Fin n)) (g : Fin n → F),
        (∑ i ∈ s, g i) ^ p = ∑ i ∈ s, (g i) ^ p := by
      intro s g
      induction s using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty, zero_pow hp.ne_zero]
      | cons a s _ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, hadd_p, ih]
    have hsum_pow : ∀ (k : ℕ) (g : Fin n → F),
        (∑ i : Fin n, g i) ^ (p ^ k) = ∑ i : Fin n, (g i) ^ (p ^ k) := by
      intro k
      induction k with
      | zero =>
        intro g
        simp only [pow_zero, pow_one]
      | succ k ih =>
        intro g
        rw [pow_succ, pow_mul, ih, hfrob_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← pow_mul]
    have hconj_sum : ∀ (v c : Fin n → F),
        (∑ i : Fin n, v i * (c i) ^ (p ^ m)) ^ (p ^ m) =
        ∑ i : Fin n, c i * (v i) ^ (p ^ m) := by
      intro v c
      rw [hsum_pow m (fun i => v i * (c i) ^ (p ^ m))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, ← pow_mul, ← sq, ← hcard, FiniteField.pow_card (c i), mul_comm]
    have hinner_iff : ∀ (v c : Fin n → F),
        ∑ i : Fin n, v i * (c i) ^ (p ^ m) = 0 ↔
        ∑ i : Fin n, c i * (v i) ^ (p ^ m) = 0 := by
      intro v c
      have hq_ne : p ^ m ≠ 0 := (Nat.pow_pos hp.pos).ne'
      rw [← hconj_sum v c]
      exact (pow_eq_zero_iff hq_ne).symm
    unfold Audit.A3454.IsHermitianLCD Audit.A3454s19.isHermitianLCD
    rw [Submodule.eq_bot_iff]
    constructor
    · intro h v hv horth
      apply h v
      refine ⟨hv, ?_⟩
      intro c hc
      exact (hinner_iff v c).mpr (horth c hc)
    · intro h v hv
      obtain ⟨hvC, hvD⟩ := hv
      exact h v hvC (fun c hc => (hinner_iff v c).mp (hvD c hc))
  constructor
  · intro h19 F _ _ _ q n k hq hcard hk hkn hnq
    obtain ⟨p, m, hp, hm, hpm⟩ := (isPrimePow_nat_iff _).mp hq
    subst hpm
    have hq2 : 2 ≤ p ^ m := le_trans hp.two_le (Nat.le_self_pow hm.ne' p)
    have hk' : k ≤ p ^ m - 2 := by omega
    obtain ⟨⟨C, hCdim, hCmin, hClcd, _⟩, ⟨D, hDdim, hDmin, hDlcd, _⟩⟩ :=
      h19 p m hp hm F hcard n k hk' hkn hnq
    refine ⟨⟨C, hCdim, (hmin_iff C (n - k + 1)).mp hCmin,
        (hlcd_iff p m hp hm F hcard C).mp hClcd⟩,
      ⟨D, hDdim, (hmin_iff D (k + 1)).mp hDmin,
        (hlcd_iff p m hp hm F hcard D).mp hDlcd⟩⟩
  · intro h1 p m hp hm F _ _ _ hcard n k hk hkn hnq
    have hq : IsPrimePow (p ^ m) := (isPrimePow_nat_iff _).mpr ⟨p, m, hp, hm, rfl⟩
    have hq2 : 2 ≤ p ^ m := le_trans hp.two_le (Nat.le_self_pow hm.ne' p)
    have hk' : k + 2 ≤ p ^ m := by omega
    obtain ⟨⟨C, hCdim, hCmin, hClcd⟩, ⟨D, hDdim, hDmin, hDlcd⟩⟩ :=
      h1 F (p ^ m) n k hq hcard hk' hkn hnq
    have hCmin' : Audit.A3454.minDist C = n - k + 1 := (hmin_iff C (n - k + 1)).mpr hCmin
    have hDmin' : Audit.A3454.minDist D = k + 1 := (hmin_iff D (k + 1)).mpr hDmin
    refine ⟨⟨C, hCdim, hCmin', (hlcd_iff p m hp hm F hcard C).mpr hClcd, ?_⟩,
      ⟨D, hDdim, hDmin', (hlcd_iff p m hp hm F hcard D).mpr hDlcd, ?_⟩⟩
    · unfold Audit.A3454.IsMDS
      rw [hCdim, hCmin']
      omega
    · unfold Audit.A3454.IsMDS
      rw [hDdim, hDmin']
      omega

end Sub.S3454s19
