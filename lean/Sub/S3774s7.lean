import Mathlib
import Audit.A3774
import Audit.A3774s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3774s7

private lemma cOmega_eq_comega {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) (c : F) (i : ℕ) :
    Audit.A3774.cOmega (fun x : F => x ^ d) c i = Audit.A3774s7.comega F d c i := by
  unfold Audit.A3774.cOmega Audit.A3774s7.comega
  congr 1

private lemma mod_div_helpers (p n : ℕ) (hn : Even n) (hp8 : p % 8 = 3 ∨ p % 8 = 7) :
    8 ∣ ((p : ℤ) ^ n + 2 * (-p : ℤ) ^ (n / 2) + 5) ∧
    4 ∣ (3 * (p : ℤ) ^ n - 2 * (-p : ℤ) ^ (n / 2) - 5) := by
  rcases hn with ⟨k, rfl⟩
  have hk2 : (k + k) / 2 = k := by omega
  rw [hk2]
  have hp2 : (p : ℤ) ^ 2 % 8 = 1 := by
    rcases hp8 with h3 | h7
    · have : (p : ℤ) = 8 * (p / 8 : ℤ) + 3 := by omega
      rw [this]; ring_nf; omega
    · have : (p : ℤ) = 8 * (p / 8 : ℤ) + 7 := by omega
      rw [this]; ring_nf; omega
  have hp2_mod : (p : ℤ) ^ 2 ≡ 1 [ZMOD 8] := by
    rw [Int.ModEq, hp2]
    rfl
  have hqn : (p : ℤ) ^ (k + k) % 8 = 1 := by
    have : k + k = 2 * k := by omega
    rw [this, pow_mul]
    simpa [Int.ModEq] using hp2_mod.pow k
  have hneg_mod : (-p : ℤ) ≡ 1 [ZMOD 4] := by
    rw [Int.ModEq]
    omega
  have htn : (-p : ℤ) ^ k % 4 = 1 := by
    simpa [Int.ModEq] using hneg_mod.pow k
  constructor
  · rw [Int.dvd_iff_emod_eq_zero]
    have h1 : 2 * (-p : ℤ) ^ k % 8 = 2 := by omega
    omega
  · rw [Int.dvd_iff_emod_eq_zero]
    have hq4 : (p : ℤ) ^ (k + k) % 4 = 1 := by omega
    omega

private lemma two_ne_zero_of_card {F : Type} [Field F] [Fintype F]
    {p n : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hcard : Fintype.card F = p ^ n) :
    (2 : F) ≠ 0 := by
  intro h2
  have hcard0 : (Fintype.card F : F) = 0 := by
    simpa [nsmul_eq_mul] using card_nsmul_eq_zero (1 : F)
  rw [hcard] at hcard0
  have hodd : p ^ n % 2 = 1 := by
    have hp_odd : p % 2 = 1 := by
      have := hp.eq_two_or_odd
      omega
    rw [Nat.pow_mod, hp_odd, one_pow]
    simp
  have hdiv : (p ^ n : ℕ) = 2 * (p ^ n / 2) + 1 := by omega
  have h1 : ((p ^ n : ℕ) : F) = 1 := by
    rw [hdiv]
    push_cast
    rw [h2, zero_mul, zero_add]
  rw [hcard0] at h1
  exact zero_ne_one h1

private lemma pow_half_inj {F : Type} [Field F] [Fintype F]
    (p n : ℕ) (hp : Nat.Prime p) (hn : Even n) (hp8 : p % 8 = 3 ∨ p % 8 = 7)
    (hcard : Fintype.card F = p ^ n) :
    Function.Injective (fun x : F => x ^ ((p ^ n + 1) / 2)) := by
  have hp_odd : p ≠ 2 := by omega
  have h2_ne_zero : (2 : F) ≠ 0 := two_ne_zero_of_card hp hp_odd hcard
  have hd_pos : 0 < (p ^ n + 1) / 2 := by
    have : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
    omega
  have hq_mod4 : p ^ n % 4 = 1 := by
    rcases hn with ⟨k, rfl⟩
    have : k + k = 2 * k := by omega
    rw [this, pow_mul]
    have hp2 : p ^ 2 % 4 = 1 := by
      rcases hp8 with h3 | h7
      · have : p = 8 * (p / 8) + 3 := by omega
        rw [this]; ring_nf; omega
      · have : p = 8 * (p / 8) + 7 := by omega
        rw [this]; ring_nf; omega
    rw [Nat.pow_mod, hp2]
    norm_num
  have hd_odd : Odd ((p ^ n + 1) / 2) := by
    rw [Nat.odd_iff]
    omega
  have h2d : 2 * ((p ^ n + 1) / 2) = p ^ n + 1 := by omega
  intro x y hxy
  dsimp only at hxy
  by_cases hx : x = 0
  · subst hx
    rw [zero_pow hd_pos.ne'] at hxy
    exact (eq_zero_of_pow_eq_zero hxy.symm).symm
  · by_cases hy : y = 0
    · subst hy
      rw [zero_pow hd_pos.ne'] at hxy
      exact eq_zero_of_pow_eq_zero hxy
    · have hsq : x ^ (2 * ((p ^ n + 1) / 2)) = y ^ (2 * ((p ^ n + 1) / 2)) := by
        rw [pow_mul', pow_mul', hxy]
      rw [h2d, pow_succ, pow_succ] at hsq
      have hxF : x ^ p ^ n = x := by rw [← hcard]; exact FiniteField.pow_card x
      have hyF : y ^ p ^ n = y := by rw [← hcard]; exact FiniteField.pow_card y
      rw [hxF, hyF, ← sq, ← sq] at hsq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
      · rfl
      · exfalso
        rw [neg_pow, hd_odd.neg_one_pow, neg_one_mul] at hxy
        have hyd_ne : y ^ ((p ^ n + 1) / 2) ≠ 0 := pow_ne_zero _ hy
        have h2yd : 2 * y ^ ((p ^ n + 1) / 2) = 0 := by
          calc 2 * y ^ ((p ^ n + 1) / 2)
            _ = y ^ ((p ^ n + 1) / 2) + y ^ ((p ^ n + 1) / 2) := two_mul _
            _ = -(y ^ ((p ^ n + 1) / 2)) + y ^ ((p ^ n + 1) / 2) := by nth_rw 1 [← hxy]
            _ = 0 := neg_add_cancel _
        rcases mul_eq_zero.mp h2yd with h2 | h0
        · exact h2_ne_zero h2
        · exact hyd_ne h0

theorem solution : Audit.A3774.claim_7 ↔ Audit.A3774s7.claim_1 := by
  constructor
  · intro h p n F _ _ _ hp hn1 hp4 hcard hn hp8 c hc
    have h7 := h p n hp hn1 hp4 F hcard c hc hn hp8
    rcases h7 with ⟨h0, h1, h2, -, -⟩
    rw [cOmega_eq_comega] at h0 h1 h2
    refine ⟨?_, ?_, ?_⟩
    · have h0' : ((Audit.A3774s7.comega F ((p ^ n + 1) / 2) c 0 : ℤ) : ℚ) * 8 =
          (((p : ℤ) ^ n + 2 * (-p : ℤ) ^ (n / 2) + 5 : ℤ) : ℚ) := by
        push_cast
        rw [h0]
        ring
      have h0z : (Audit.A3774s7.comega F ((p ^ n + 1) / 2) c 0 : ℤ) * 8 =
          (p : ℤ) ^ n + 2 * (-p : ℤ) ^ (n / 2) + 5 := by exact_mod_cast h0'
      omega
    · have h1' : ((Audit.A3774s7.comega F ((p ^ n + 1) / 2) c 1 : ℤ) : ℚ) * 4 =
          ((3 * (p : ℤ) ^ n - 2 * (-p : ℤ) ^ (n / 2) - 5 : ℤ) : ℚ) := by
        push_cast
        rw [h1]
        ring
      have h1z : (Audit.A3774s7.comega F ((p ^ n + 1) / 2) c 1 : ℤ) * 4 =
          3 * (p : ℤ) ^ n - 2 * (-p : ℤ) ^ (n / 2) - 5 := by exact_mod_cast h1'
      omega
    · have h2' : ((Audit.A3774s7.comega F ((p ^ n + 1) / 2) c 2 : ℤ) : ℚ) * 8 =
          (((p : ℤ) ^ n + 2 * (-p : ℤ) ^ (n / 2) + 5 : ℤ) : ℚ) := by
        push_cast
        rw [h2]
        ring
      have h2z : (Audit.A3774s7.comega F ((p ^ n + 1) / 2) c 2 : ℤ) * 8 =
          (p : ℤ) ^ n + 2 * (-p : ℤ) ^ (n / 2) + 5 := by exact_mod_cast h2'
      omega
  · intro h p n hp hn1 hp4 F _ _ _ hcard c hc hn hp8
    have h1 := h p n F hp hn1 hp4 hcard hn hp8 c hc
    rcases h1 with ⟨hw0, hw1, hw2⟩
    have ⟨hdvd8, hdvd4⟩ := mod_div_helpers p n hn hp8
    have hq0 : (Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 0 : ℚ) =
        ((p : ℚ) ^ n + 2 * (-(p : ℚ)) ^ (n / 2) + 5) / 8 := by
      rw [cOmega_eq_comega]
      have hz : ((Audit.A3774s7.comega F ((p ^ n + 1) / 2) c 0 : ℤ) : ℚ) * 8 =
          (((p : ℤ) ^ n + 2 * (-p : ℤ) ^ (n / 2) + 5 : ℤ) : ℚ) := by
        have hzz : (Audit.A3774s7.comega F ((p ^ n + 1) / 2) c 0 : ℤ) * 8 =
            (p : ℤ) ^ n + 2 * (-p : ℤ) ^ (n / 2) + 5 := by
          rw [hw0, Int.ediv_mul_cancel hdvd8]
        exact_mod_cast hzz
      push_cast at hz
      linarith
    have hq1 : (Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 : ℚ) =
        (3 * (p : ℚ) ^ n - 2 * (-(p : ℚ)) ^ (n / 2) - 5) / 4 := by
      rw [cOmega_eq_comega]
      have hz : ((Audit.A3774s7.comega F ((p ^ n + 1) / 2) c 1 : ℤ) : ℚ) * 4 =
          ((3 * (p : ℤ) ^ n - 2 * (-p : ℤ) ^ (n / 2) - 5 : ℤ) : ℚ) := by
        have hzz : (Audit.A3774s7.comega F ((p ^ n + 1) / 2) c 1 : ℤ) * 4 =
            3 * (p : ℤ) ^ n - 2 * (-p : ℤ) ^ (n / 2) - 5 := by
          rw [hw1, Int.ediv_mul_cancel hdvd4]
        exact_mod_cast hzz
      push_cast at hz
      linarith
    have hq2 : (Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 : ℚ) =
        ((p : ℚ) ^ n + 2 * (-(p : ℚ)) ^ (n / 2) + 5) / 8 := by
      have h20 : Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 =
          Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 0 := by
        rw [cOmega_eq_comega, cOmega_eq_comega]
        omega
      rw [h20, hq0]
    have hsum : Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 0 +
        Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 +
        Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 = p ^ n := by
      have hq : ((Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 0 +
          Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 +
          Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 : ℕ) : ℚ) = (p : ℚ) ^ n := by
        push_cast
        rw [hq0, hq1, hq2]
        ring
      exact_mod_cast hq
    have hvanish : ∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ 2 →
        Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c i = 0 := by
      intro i hi0 hi1 hi2
      set f := fun b : F => Audit.A3774.cDDT (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 b
      let S (k : ℕ) := Finset.univ.filter (fun b : F => f b = k)
      have hdisj : (S 0 ∪ S 1 ∪ S 2 ∪ S i).card =
          (S 0).card + (S 1).card + (S 2).card + (S i).card := by
        have hd01 : Disjoint (S 0) (S 1) := by
          rw [Finset.disjoint_filter]; intro b _ h0 h1; omega
        have hd012 : Disjoint (S 0 ∪ S 1) (S 2) := by
          rw [Finset.disjoint_left]
          intro b hb h2
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S] at hb h2
          omega
        have hd012i : Disjoint (S 0 ∪ S 1 ∪ S 2) (S i) := by
          rw [Finset.disjoint_left]
          intro b hb hi
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S] at hb hi
          rcases hb with (hb | hb) | hb <;> omega
        rw [Finset.card_union_of_disjoint hd012i, Finset.card_union_of_disjoint hd012,
          Finset.card_union_of_disjoint hd01]
      have hle : (S 0 ∪ S 1 ∪ S 2 ∪ S i).card ≤ p ^ n := by
        rw [← hcard]
        exact Finset.card_le_univ _
      have hcards : (S 0).card + (S 1).card + (S 2).card = p ^ n := hsum
      change (S i).card = 0
      omega
    have hc_ne1 : c ≠ 1 := by
      intro h1
      rw [h1, one_pow] at hc
      have h2 : (2 : F) = 0 := by linear_combination hc
      exact two_ne_zero_of_card hp (by omega) hcard h2
    have huni : Audit.A3774.cDiffUniformity (fun x : F => x ^ ((p ^ n + 1) / 2)) c = 2 := by
      refine le_antisymm ?_ ?_
      · apply Finset.sup_le
        intro ⟨a, b⟩ _
        by_cases ha : a = 0
        · subst ha
          have hinj := pow_half_inj p n hp hn hp8 hcard
          have hle1 : Audit.A3774.cDDT (fun x : F => x ^ ((p ^ n + 1) / 2)) c 0 b ≤ 1 := by
            unfold Audit.A3774.cDDT
            rw [Finset.card_le_one]
            intro x hx y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_zero] at hx hy
            have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc_ne1.symm
            have hxy : (1 - c) * x ^ ((p ^ n + 1) / 2) = (1 - c) * y ^ ((p ^ n + 1) / 2) := by
              linear_combination hx - hy
            exact hinj (mul_left_cancel₀ h1c hxy)
          exact le_trans hle1 (by norm_num)
        · have had : a ^ ((p ^ n + 1) / 2) ≠ 0 := pow_ne_zero _ ha
          have hddt : Audit.A3774.cDDT (fun x : F => x ^ ((p ^ n + 1) / 2)) c a b =
              Audit.A3774.cDDT (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 (b / a ^ ((p ^ n + 1) / 2)) := by
            unfold Audit.A3774.cDDT
            refine Finset.card_bij (fun x _ => x / a) ?_ ?_ ?_
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              have hxa : x / a + 1 = (x + a) / a := by field_simp
              rw [hxa, div_pow, div_pow, ← mul_div_assoc, ← sub_div, hx]
            · intro x _ y _ hxy
              field_simp at hxy
              exact hxy
            · intro y hy
              refine ⟨y * a, ?_, by field_simp⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
              have hy1 : y * a + a = a * (y + 1) := by ring
              rw [hy1, mul_pow, mul_comm y a, mul_pow, mul_left_comm c, ← mul_sub, hy, mul_div_cancel₀ _ had]
          rw [hddt]
          by_contra hgt
          push_neg at hgt
          have hv := hvanish (Audit.A3774.cDDT (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1
            (b / a ^ ((p ^ n + 1) / 2))) (by omega) (by omega) (by omega)
          unfold Audit.A3774.cOmega at hv
          rw [Finset.card_eq_zero] at hv
          have hmem : b / a ^ ((p ^ n + 1) / 2) ∈ Finset.univ.filter (fun x : F =>
              Audit.A3774.cDDT (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 x =
              Audit.A3774.cDDT (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1
                (b / a ^ ((p ^ n + 1) / 2))) := by simp
          rw [hv] at hmem
          exact Finset.notMem_empty _ hmem
      · have hpos : 0 < Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 := by
          have hqpos : (0 : ℚ) < (Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 : ℚ) := by
            rw [hq2]
            rcases hn with ⟨k, rfl⟩
            have hk1 : 1 ≤ k := by omega
            have hk2 : (k + k) / 2 = k := by omega
            rw [hk2]
            have hp3 : (3 : ℚ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
            have hpk : (3 : ℚ) ≤ (p : ℚ) ^ k := by
              calc (3 : ℚ) ≤ p := hp3
                _ = (p : ℚ) ^ 1 := (pow_one _).symm
                _ ≤ (p : ℚ) ^ k := pow_le_pow_right₀ (by linarith) hk1
            have h1 : (p : ℚ) ^ (k + k) = ((p : ℚ) ^ k) ^ 2 := by
              have : k + k = k * 2 := by omega
              rw [this, pow_mul]
            have h2 : (-(p : ℚ)) ^ k ≥ -((p : ℚ) ^ k) := by
              rw [neg_pow]
              rcases Int.even_or_odd k with hk_even | hk_odd
              · rw [Even.neg_one_pow (by exact_mod_cast hk_even), one_mul]
                linarith
              · rw [Odd.neg_one_pow (by exact_mod_cast hk_odd), neg_one_mul]
            nlinarith
          exact_mod_cast hqpos
        unfold Audit.A3774.cOmega at hpos
        rw [Finset.card_pos] at hpos
        rcases hpos with ⟨b, hb⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have hmem : (1, b) ∈ Finset.univ.filter (fun p : F × F => c ≠ 1 ∨ p.1 ≠ 0) := by
          simp [hc_ne1]
        calc 2 = Audit.A3774.cDDT (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 b := hb.symm
          _ ≤ Audit.A3774.cDiffUniformity (fun x : F => x ^ ((p ^ n + 1) / 2)) c :=
              Finset.le_sup (f := fun q : F × F => Audit.A3774.cDDT (fun x : F => x ^ ((p ^ n + 1) / 2)) c q.1 q.2) hmem
    exact ⟨hq0, hq1, hq2, hvanish, huni⟩

end Sub.S3774s7
