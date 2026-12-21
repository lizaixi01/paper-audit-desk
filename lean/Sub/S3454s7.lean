import Mathlib
import Audit.A3454
import Audit.A3454s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3454s7

theorem solution : Audit.A3454.claim_7 ↔ Audit.A3454s7.claim_1 := by
  have hmin_iff : ∀ {F : Type} [Field F] [DecidableEq F] {n : ℕ}
      (C : Submodule F (Fin n → F)) (d : ℕ),
      Audit.A3454.minDist C = d ↔ Audit.A3454s7.hasMinDist C d := by
    intro F _ _ n C d
    have hwt_eq : ∀ c : Fin n → F, Audit.A3454.wt c = Audit.A3454s7.hammingWeight c := by
      intro c
      unfold Audit.A3454.wt Audit.A3454s7.hammingWeight
      congr 1
    unfold Audit.A3454.minDist Audit.A3454s7.hasMinDist
    by_cases hne : ∃ c ∈ C, c ≠ 0
    · have hCne : C ≠ ⊥ := by
        intro hbot
        obtain ⟨c, hc, hcnz⟩ := hne
        rw [hbot] at hc
        rw [Submodule.mem_bot] at hc; exact hcnz hc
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
        · contradiction
        · apply le_antisymm
          · exact Nat.sInf_le ⟨c, hc, hcnz, by rw [hwt_eq c]; exact hwt⟩
          · obtain ⟨c₁, hc₁, hc₁nz, hwt₁⟩ := Nat.sInf_mem hSne
            rw [← hwt₁, hwt_eq c₁]
            exact hlb c₁ hc₁ hc₁nz
    · have hCbot : C = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro c hc
        by_contra hcnz
        exact hne ⟨c, hc, hcnz⟩
      rw [if_neg hne]
      constructor
      · intro hd
        refine ⟨?_, Or.inl ⟨hCbot, hd.symm⟩⟩
        intro c hc hcnz
        have hfalse : False := hne ⟨c, hc, hcnz⟩
        contradiction
      · rintro ⟨_, ⟨_, hd⟩ | ⟨hCne, _⟩⟩
        · exact hd.symm
        · contradiction
  have hsys_eq : ∀ {F : Type} [Field F] {k r : ℕ} (P : Matrix (Fin k) (Fin r) F),
      Audit.A3454.sysMat P = Audit.A3454s7.stdGenMat P := by
    intro F _ k r P
    funext i j
    unfold Audit.A3454.sysMat Audit.A3454s7.stdGenMat
    simp only [Matrix.of_apply]
    refine Fin.addCases ?_ ?_ j
    · intro j₁
      simp only [Fin.addCases_left, Matrix.one_apply]
    · intro j₂
      simp only [Fin.addCases_right]
  have hfinrank : ∀ {F : Type} [Field F] {k r : ℕ} (P : Matrix (Fin k) (Fin r) F),
      Module.finrank F (Audit.A3454.codeOfMatrix (Audit.A3454.sysMat P)) = k := by
    intro F _ k r P
    have hli : LinearIndependent F (fun i : Fin k => Audit.A3454.sysMat P i) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hcol := congrFun hg (Fin.castAdd r i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Audit.A3454.sysMat, Fin.addCases_left, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at hcol
      exact hcol
    unfold Audit.A3454.codeOfMatrix
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hcard_pp : ∀ (F : Type) [Field F] [Fintype F],
      ∃ p m : ℕ, Nat.Prime p ∧ 0 < m ∧ Fintype.card F = p ^ m := by
    intro F _ _
    obtain ⟨p, hchar⟩ := CharP.exists F
    haveI : CharP F p := hchar
    have hcard0 : ((Fintype.card F : ℕ) : F) = 0 := by
      have hsum : Finset.sum Finset.univ (fun x : F => x + 1) =
          Finset.sum Finset.univ (fun x : F => x) :=
        Equiv.sum_comp (Equiv.addRight (1 : F)) (fun x : F => x)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_one] at hsum
      exact add_left_cancel (hsum.trans (add_zero _).symm)
    have hdvd : p ∣ Fintype.card F := (CharP.cast_eq_zero_iff F p (Fintype.card F)).mp hcard0
    have hcard_pos : 0 < Fintype.card F := Fintype.card_pos
    have hp_ne : p ≠ 0 := by
      intro h0
      rw [h0, zero_dvd_iff] at hdvd
      omega
    have hp : Nat.Prime p := (CharP.char_is_prime_or_zero F p).resolve_right hp_ne
    have honly : ∀ r : ℕ, Nat.Prime r → r ∣ Fintype.card F → r = p := by
      intro r hr hrF
      haveI : Fact r.Prime := ⟨hr⟩
      obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card r hrF
      have hx0 : x ≠ 0 := by
        intro h0
        rw [h0, addOrderOf_zero] at hx
        have := hr.two_le
        omega
      have hrx : (r : F) * x = 0 := by
        rw [← nsmul_eq_mul, ← hx]
        exact addOrderOf_nsmul_eq_zero x
      have hr0 : (r : F) = 0 := (mul_eq_zero.mp hrx).resolve_right hx0
      have hpr : p ∣ r := (CharP.cast_eq_zero_iff F p r).mp hr0
      exact ((hr.eq_one_or_self_of_dvd p hpr).resolve_left hp.ne_one).symm
    have hpow : ∀ n : ℕ, 0 < n → (∀ r : ℕ, Nat.Prime r → r ∣ n → r = p) →
        ∃ m : ℕ, n = p ^ m := by
      intro n
      refine Nat.strong_induction_on n ?_
      intro n ih hn hdiv
      by_cases h1 : n = 1
      · exact ⟨0, by rw [h1, pow_zero]⟩
      · obtain ⟨r, hr, hrn⟩ := Nat.exists_prime_and_dvd h1
        have hrp : r = p := hdiv r hr hrn
        rw [hrp] at hrn
        obtain ⟨k, hk⟩ := hrn
        have hk_pos : 0 < k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          rw [hk0, mul_zero] at hk
          omega
        have hk_lt : k < n := by
          rw [hk]
          have := hp.two_le
          nlinarith
        obtain ⟨m', hm'⟩ := ih k hk_lt hk_pos
          (fun s hs hsk => hdiv s hs (dvd_trans hsk ⟨p, by rw [hk, mul_comm]⟩))
        exact ⟨m' + 1, by rw [hk, hm', pow_succ, mul_comm]⟩
    obtain ⟨m, hm⟩ := hpow (Fintype.card F) hcard_pos honly
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, pow_zero] at hm
      have := Fintype.one_lt_card (α := F)
      omega
    exact ⟨p, m, hp, hm_pos, hm⟩
  have hmat_eq : ∀ {F : Type} [Field F] {k r : ℕ} (P : Matrix (Fin k) (Fin r) F),
      P * Matrix.transpose P = Audit.A3454s7.matMul P (Matrix.transpose P) := by
    intro F _ k r P
    funext i j
    simp only [Audit.A3454s7.matMul, Matrix.of_apply, Matrix.mul_apply]
  have hso_iff : ∀ {F : Type} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)),
      Audit.A3454.IsEuclideanSO C ↔ Audit.A3454s7.isEuclideanSelfOrthogonal C := by
    intro F _ n C
    constructor
    · intro hso c hc v hv
      exact hso hc v hv
    · intro hso b hb c hc
      exact hso b hb c hc
  constructor
  · intro h F _ _ _ k m d P C hC _ hmd
    obtain ⟨p, t, hp, ht, hcard⟩ := hcard_pp F
    have hCeq : C = Audit.A3454.codeOfMatrix (Audit.A3454.sysMat P) := by
      rw [hC, ← hsys_eq P]; rfl
    have hmd' : Audit.A3454.minDist (Audit.A3454.codeOfMatrix (Audit.A3454.sysMat P)) = d :=
      (hmin_iff _ d).mpr (by rwa [← hCeq])
    have hres := h p t hp ht F hcard k m d P hmd'
    rw [hCeq, ← hso_iff, ← hmat_eq]
    exact hres
  · intro h p m hp hm F _ _ _ hcard k r d P hmd
    have hCeq : Audit.A3454.codeOfMatrix (Audit.A3454.sysMat P) =
        Audit.A3454s7.rowSpace (Audit.A3454s7.stdGenMat P) := by
      rw [hsys_eq P]; rfl
    have hrank : Module.finrank F (Audit.A3454.codeOfMatrix (Audit.A3454.sysMat P)) = k :=
      hfinrank P
    have hmd' : Audit.A3454s7.hasMinDist (Audit.A3454.codeOfMatrix (Audit.A3454.sysMat P)) d :=
      (hmin_iff _ d).mp hmd
    have hres := h F k r d P (Audit.A3454.codeOfMatrix (Audit.A3454.sysMat P)) hCeq hrank hmd'
    rw [hso_iff, hmat_eq]
    exact hres

end Sub.S3454s7
