import Mathlib
import Audit.A3454
import Audit.A3454s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3454s18

theorem solution : Audit.A3454.claim_18 ↔ Audit.A3454s18.claim_1 := by
  have hcard_prime_pow : ∀ (F : Type) [Field F] [Fintype F],
      ∃ p t : ℕ, Nat.Prime p ∧ 0 < t ∧ Fintype.card F = p ^ t := by
    intro F _ _
    let p := ringChar F
    haveI : CharP F p := ringChar.charP F
    obtain ⟨t, hp, ht⟩ := FiniteField.card F p
    exact ⟨p, t.1, hp, t.2, by simpa only [Nat.card_eq_fintype_card] using! ht⟩
  have hq_prime_pow : ∀ (F : Type) [Field F] [Fintype F] (q : ℕ),
      Fintype.card F = q ^ 2 →
      ∃ p m : ℕ, Nat.Prime p ∧ 0 < m ∧ q = p ^ m := by
    intro F _ _ q hq
    obtain ⟨p, t, hp, _, hpt⟩ := hcard_prime_pow F
    have hq_eq : q ^ 2 = p ^ t := hq.symm.trans hpt
    have hq_dvd : q ∣ p ^ t := ⟨q, by rw [← hq_eq, sq]⟩
    obtain ⟨m, _, hqm⟩ := (Nat.dvd_prime_pow hp).mp hq_dvd
    have hm_pos : 0 < m := by
      cases m with
      | zero =>
        have h1 : 1 < Fintype.card F := Fintype.one_lt_card
        rw [hq, hqm] at h1
        simp only [pow_zero, one_pow] at h1
        omega
      | succ m' => exact Nat.succ_pos m'
    exact ⟨p, m, hp, hm_pos, hqm⟩
  have hlcd_iff : ∀ {F : Type} [Field F] {n q : ℕ} (C : Submodule F (Fin n → F)),
      Audit.A3454.IsHermitianLCD q C ↔ Audit.A3454s18.isHermitianLCD q C := by
    intro F _ n q C
    unfold Audit.A3454.IsHermitianLCD Audit.A3454s18.isHermitianLCD
    rw [Submodule.eq_bot_iff]
    constructor
    · intro h x hx hy
      exact h x (Submodule.mem_inf.mpr ⟨hx, hy⟩)
    · intro h x hx
      exact h x (Submodule.mem_inf.mp hx).1 (Submodule.mem_inf.mp hx).2
  have hso_iff : ∀ {F : Type} [Field F] {n q : ℕ} (C : Submodule F (Fin n → F)),
      Audit.A3454.IsHermitianSO q C ↔ Audit.A3454s18.isHermitianSO q C := by
    intro F _ n q C
    unfold Audit.A3454.IsHermitianSO Audit.A3454s18.isHermitianSO
    constructor
    · intro h x hx y hy
      exact h hx y hy
    · intro h x hx y hy
      exact h x hx y hy
  have hmd_iff : ∀ {F : Type} [Field F] [DecidableEq F] {n d : ℕ}
      (C : Submodule F (Fin n → F)),
      C ≠ ⊥ →
      (Audit.A3454.minDist C = d ↔ Audit.A3454s18.hasMinDist C d) := by
    intro F _ _ n d C hCne
    have hex : ∃ c ∈ C, c ≠ 0 := (Submodule.ne_bot_iff C).mp hCne
    have hS_ne : { w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ Audit.A3454.wt c = w }.Nonempty := by
      obtain ⟨c, hc, hne⟩ := hex
      exact ⟨Audit.A3454.wt c, c, hc, hne, rfl⟩
    have hmd_eq : Audit.A3454.minDist C =
        sInf { w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ Audit.A3454.wt c = w } := by
      unfold Audit.A3454.minDist
      exact if_pos hex
    rw [hmd_eq]
    unfold Audit.A3454s18.hasMinDist
    rw [and_iff_right (show C = ⊥ → d = n + 1 from fun h => (hCne h).elim)]
    constructor
    · intro hmd
      constructor
      · intro c hc hne
        refine ⟨Finset.univ.filter (fun i => c i ≠ 0), ?_, ?_⟩
        · have hmem : Audit.A3454.wt c ∈
              { w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ Audit.A3454.wt c = w } := ⟨c, hc, hne, rfl⟩
          have hle : d ≤ Audit.A3454.wt c := by
            rw [← hmd]
            exact Nat.sInf_le hmem
          have hceq : Audit.A3454.wt c = (Finset.univ.filter (fun i => c i ≠ 0)).card := by
            unfold Audit.A3454.wt
            exact congrArg Finset.card (Finset.ext fun i => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and])
          rw [← hceq]
          exact hle
        · intro i hi
          exact (Finset.mem_filter.mp hi).2
      · intro _
        have hmem : d ∈ { w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ Audit.A3454.wt c = w } := by
          rw [← hmd]
          exact Nat.sInf_mem hS_ne
        obtain ⟨c, hc, hne, hwt⟩ := hmem
        refine ⟨c, hc, hne, Finset.univ.filter (fun i => c i ≠ 0), ?_, ?_⟩
        · have hceq : (Finset.univ.filter (fun i => c i ≠ 0)).card = Audit.A3454.wt c := by
            unfold Audit.A3454.wt
            exact congrArg Finset.card (Finset.ext fun i => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and])
          rw [hceq, hwt]
        · intro i
          exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩,
            fun h => (Finset.mem_filter.mp h).2⟩
    · intro ⟨hge, hex_eq⟩
      apply le_antisymm
      · obtain ⟨c, hc, hne, S, hScard, hSiff⟩ := hex_eq hCne
        have hwt : Audit.A3454.wt c = d := by
          unfold Audit.A3454.wt
          have hfeq : Finset.univ.filter (fun i => c i ≠ 0) = S :=
            Finset.ext fun i => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hSiff i]
          rw [hfeq, hScard]
        exact Nat.sInf_le ⟨c, hc, hne, hwt⟩
      · obtain ⟨c, hc, hne, hwt⟩ := Nat.sInf_mem hS_ne
        obtain ⟨S, hSle, hSsub⟩ := hge c hc hne
        have hsub : S ⊆ Finset.univ.filter (fun i => c i ≠ 0) := fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hSsub i hi⟩
        have hcard_le : S.card ≤ Audit.A3454.wt c := by
          unfold Audit.A3454.wt
          exact Finset.card_le_card hsub
        rw [← hwt]
        exact le_trans hSle hcard_le
  have hsys_rank : ∀ {F : Type} [Field F] {k r : ℕ} (P : Matrix (Fin k) (Fin r) F),
      Module.finrank F (Audit.A3454.codeOfMatrix (Audit.A3454.sysMat P)) = k := by
    intro F _ k r P
    have hli : LinearIndependent F (fun i : Fin k => Audit.A3454.sysMat P i) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have h := congrFun hc (Fin.castAdd r j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Audit.A3454.sysMat, Fin.addCases_left, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
      exact h
    unfold Audit.A3454.codeOfMatrix
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hsys_ne : ∀ {F : Type} [Field F] {k r : ℕ} (hk : 0 < k) (P : Matrix (Fin k) (Fin r) F),
      Audit.A3454.codeOfMatrix (Audit.A3454.sysMat P) ≠ ⊥ := by
    intro F _ k r hk P hbot
    have hmem : Audit.A3454.sysMat P ⟨0, hk⟩ ∈
        Audit.A3454.codeOfMatrix (Audit.A3454.sysMat P) :=
      Submodule.subset_span ⟨⟨0, hk⟩, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h10 := congrFun hmem (Fin.castAdd r ⟨0, hk⟩)
    simp only [Audit.A3454.sysMat, Fin.addCases_left, Matrix.one_apply_eq, Pi.zero_apply] at h10
    exact one_ne_zero h10
  have hcode_equiv : ∀ {F : Type} [Field F] [DecidableEq F] (q : ℕ) {n k r : ℕ}
      (hkr : k + r = n) (P : Matrix (Fin k) (Fin r) F)
      (P' : Matrix (Fin k) (Fin (n - k)) F),
      (∀ i (j : Fin (n - k)), P' i j = P i ⟨j.val, by have := j.isLt; omega⟩) →
      (∀ d : ℕ, 0 < k →
        (Audit.A3454.minDist (Audit.A3454.codeOfMatrix (Audit.A3454.sysMat P)) = d ↔
         Audit.A3454s18.hasMinDist (Audit.A3454s18.rowCode (Audit.A3454s18.stdGen P')) d)) ∧
      (Audit.A3454.IsHermitianSO q (Audit.A3454.codeOfMatrix (Audit.A3454.sysMat P)) ↔
       Audit.A3454s18.isHermitianSO q (Audit.A3454s18.rowCode (Audit.A3454s18.stdGen P'))) ∧
      (Audit.A3454.IsHermitianLCD q (Audit.A3454.codeOfMatrix (Audit.A3454.sysMat P)) ↔
       Audit.A3454s18.isHermitianLCD q (Audit.A3454s18.rowCode (Audit.A3454s18.stdGen P'))) ∧
      Module.finrank F (Audit.A3454s18.rowCode (Audit.A3454s18.stdGen P')) = k := by
    intro F _ _ q n k r hkr P P' hP
    subst hkr
    have hsub_eq : Audit.A3454.codeOfMatrix (Audit.A3454.sysMat P) =
        Audit.A3454s18.rowCode (Audit.A3454s18.stdGen P') := by
      unfold Audit.A3454.codeOfMatrix Audit.A3454s18.rowCode
      congr 1
      refine congrArg Set.range (funext fun i => funext fun j => ?_)
      unfold Audit.A3454.sysMat Audit.A3454s18.stdGen
      simp only [Matrix.of_apply]
      by_cases hj : j.val < k
      · simp only [dif_pos hj]
        have hjeq : j = Fin.castAdd r ⟨j.val, hj⟩ := Fin.ext rfl
        conv_lhs => rw [hjeq]
        rw [Fin.addCases_left, Matrix.one_apply]
        by_cases hij : i.val = j.val
        · rw [if_pos hij, if_pos (Fin.ext hij)]
        · rw [if_neg hij, if_neg (fun h => hij (congrArg Fin.val h))]
      · simp only [dif_neg hj]
        have hjeq : j = Fin.natAdd k ⟨j.val - k, by have := j.isLt; omega⟩ :=
          Fin.ext (by simp only [Fin.val_natAdd]; omega)
        conv_lhs => rw [hjeq]
        rw [Fin.addCases_right]
        exact (hP i ⟨j.val - k, by have := j.isLt; omega⟩).symm
    rw [← hsub_eq]
    exact ⟨fun d hk => hmd_iff _ (hsys_ne hk P), hso_iff _, hlcd_iff _, hsys_rank P⟩
  constructor
  · intro h18 q n k d F _ _ hcard hkn P γ hord _ hmd hso α hα hα_ne
    by_cases hk0 : k = 0
    · subst hk0
      have hC1_bot : Audit.A3454s18.rowCode (Audit.A3454s18.stdGen (α • P)) = ⊥ := by
        unfold Audit.A3454s18.rowCode
        rw [Submodule.span_eq_bot]
        intro _ ⟨i, _⟩
        exact i.elim0
      refine ⟨?_, ?_, ?_⟩
      · rw [hC1_bot]; simp
      · rw [show α • P = P from Subsingleton.elim _ _]
        exact hmd
      · intro x hx _
        rw [hC1_bot, Submodule.mem_bot] at hx
        exact hx
    · have hk : 0 < k := Nat.pos_of_ne_zero hk0
      obtain ⟨p, m, hp, hm, hqm⟩ := hq_prime_pow F q hcard
      have hγ_ne : γ ≠ 0 := by
        intro h0
        have hq2 : 1 < q ^ 2 := by rw [← hcard]; exact Fintype.one_lt_card
        have hpos : 0 < orderOf γ := by rw [hord]; omega
        have hpow : γ ^ orderOf γ = 1 := pow_orderOf_eq_one γ
        rw [h0] at hpos hpow; rw [zero_pow hpos.ne'] at hpow
        exact zero_ne_one hpow
      letI : DecidableEq F := Classical.decEq F
      have hkr : k + (n - k) = n := by omega
      have hP : ∀ i (j : Fin (n - k)), P i j = P i ⟨j.val, by have := j.isLt; omega⟩ :=
        fun _ _ => rfl
      have hPα : ∀ i (j : Fin (n - k)), (α • P) i j = (α • P) i ⟨j.val, by have := j.isLt; omega⟩ :=
        fun _ _ => rfl
      have heqP := hcode_equiv q hkr P P hP
      have heqPα := hcode_equiv q hkr (α • P) (α • P) hPα
      have hmd_orig : Audit.A3454.minDist (Audit.A3454.codeOfMatrix (Audit.A3454.sysMat P)) = d :=
        (heqP.1 d hk).mpr hmd
      have hso_orig : Audit.A3454.IsHermitianSO q
          (Audit.A3454.codeOfMatrix (Audit.A3454.sysMat P)) :=
        heqP.2.1.mpr hso
      rw [hqm] at hcard hord hso_orig hα_ne
      obtain ⟨_, hmdα, hlcdα⟩ :=
        h18 p m hp hm F hcard k (n - k) d P hmd_orig hso_orig γ hγ_ne hord α hα hα_ne
      rw [← hqm] at hlcdα
      exact ⟨heqPα.2.2.2, (heqPα.1 d hk).mp hmdα, heqPα.2.2.1.mp hlcdα⟩
  · intro h1 p m _ _ F _ _ _ hcard k r d P hmd hso γ _ hord α hα hα_ne
    by_cases hk0 : k = 0
    · subst hk0
      have hbot_zero : ∀ (Q : Matrix (Fin 0) (Fin r) F),
          Audit.A3454.codeOfMatrix (Audit.A3454.sysMat Q) = ⊥ := fun Q => by
        unfold Audit.A3454.codeOfMatrix
        rw [Submodule.span_eq_bot]
        intro _ ⟨i, _⟩
        exact i.elim0
      refine ⟨?_, ?_, ?_⟩
      · rw [hbot_zero (α • P)]; simp
      · rw [hbot_zero (α • P), ← hbot_zero P]; exact hmd
      · unfold Audit.A3454.IsHermitianLCD
        rw [hbot_zero (α • P), bot_inf_eq]
    · have hk : 0 < k := Nat.pos_of_ne_zero hk0
      let n := k + r
      have hkr : k + r = n := rfl
      let P' : Matrix (Fin k) (Fin (n - k)) F := fun i j => P i ⟨j.val, by have := j.isLt; omega⟩
      have hP : ∀ i (j : Fin (n - k)), P' i j = P i ⟨j.val, by have := j.isLt; omega⟩ :=
        fun _ _ => rfl
      have hPα : ∀ i (j : Fin (n - k)), (α • P') i j = (α • P) i ⟨j.val, by have := j.isLt; omega⟩ :=
        fun _ _ => rfl
      have heqP := hcode_equiv (p ^ m) hkr P P' hP
      have heqPα := hcode_equiv (p ^ m) hkr (α • P) (α • P') hPα
      have hkn : k ≤ n := Nat.le_add_right k r
      obtain ⟨_, hmdα', hlcdα'⟩ :=
        h1 (p ^ m) n k d F hcard hkn P' γ hord heqP.2.2.2 ((heqP.1 d hk).mp hmd)
          (heqP.2.1.mp hso) α hα hα_ne
      exact ⟨hsys_rank (α • P), (heqPα.1 d hk).mpr hmdα', heqPα.2.2.1.mpr hlcdα'⟩

end Sub.S3454s18
