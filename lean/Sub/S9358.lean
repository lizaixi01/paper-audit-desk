import Mathlib
import Audit.A3774

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9358

open Audit.A3774 Finset

theorem prove_claim_1 : Audit.A3774.claim_1 := by
  intro p n hp hp2 hn F _ _ _ hcard
  set q := p ^ n with hqdef
  have hpodd : Odd p := (Nat.Prime.odd_of_ne_two hp hp2)
  have hqodd : Odd q := hpodd.pow
  have hqpos : 0 < q := by rw [hqdef]; exact Nat.pow_pos hp.pos
  have hq1 : 1 < q := by
    have : 2 < p := by
      have h2 := hp.two_le
      omega
    calc 1 < p := by omega
      _ ≤ p ^ n := Nat.le_self_pow (by omega : n ≠ 0) p
  set f : F → F := fun x => x ^ ((q + 1) / 2) with hfdef
  set eps : F → F := fun x => x ^ ((q - 1) / 2) with hepsdef
  have hexp : (q + 1) / 2 = (q - 1) / 2 + 1 := by
    obtain ⟨k, hk⟩ := hqodd
    omega
  have hfeps : ∀ x : F, f x = eps x * x := by
    intro x
    simp only [hfdef, hepsdef, hexp, pow_succ, mul_comm]
  have heps_sq : ∀ x : F, x ≠ 0 → eps x = 1 ∨ eps x = -1 := by
    intro x hx
    have h1 : (eps x) ^ 2 = 1 := by
      simp only [hepsdef, ← pow_mul]
      have h2 : (q - 1) / 2 * 2 = q - 1 := by
        obtain ⟨k, hk⟩ := hqodd
        omega
      rw [h2, ← hcard]
      exact FiniteField.pow_card_sub_one_eq_one x hx
    exact sq_eq_one_iff.mp h1
  have heps_one_iff : ∀ x : F, x ≠ 0 → (eps x = 1 ↔ IsSquare x) := by
    intro x hx
    have hexp2 : Fintype.card F / 2 = (q - 1) / 2 := by
      rw [hcard]
      obtain ⟨k, hk⟩ := hqodd
      omega
    have hchar : ringChar F ≠ 2 := by
      intro h2
      have hdvd : ringChar F ∣ Fintype.card F :=
        (CharP.cast_eq_zero_iff F (ringChar F) (Fintype.card F)).mp
          (Nat.cast_card_eq_zero F)
      rw [h2, hcard] at hdvd
      have h2p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow hdvd
      obtain ⟨k, hk⟩ := hpodd
      omega
    simp only [hepsdef]
    rw [← hexp2]
    exact (FiniteField.isSquare_iff hchar hx).symm
  have hexppos : 0 < (q + 1) / 2 := by omega
  have hf_zero : ∀ x : F, f x = 0 ↔ x = 0 := by
    intro x
    constructor
    · intro h
      simp only [hfdef] at h
      exact (pow_eq_zero_iff (by omega : (q + 1) / 2 ≠ 0)).mp h
    · intro h
      rw [h]
      simp only [hfdef]
      exact zero_pow hexppos.ne'
  have hneg_one_ne_zero : (-1 : F) ≠ 0 := fun h => one_ne_zero (neg_eq_zero.mp h)
  constructor
  · intro hchi
    have hsq_neg : IsSquare (-1 : F) :=
      (quadraticChar_one_iff_isSquare hneg_one_ne_zero).mp hchi
    have heps_neg : eps (-1) = 1 := (heps_one_iff (-1) hneg_one_ne_zero).mpr hsq_neg
    have hfinv : ∀ x : F, f (f x) = x := by
      intro x
      by_cases hx : x = 0
      · rw [hx]
        have hf0 : f 0 = 0 := (hf_zero 0).mpr rfl
        rw [hf0, hf0]
      · have hfx_ne : f x ≠ 0 := fun h => hx ((hf_zero x).mp h)
        have heps_mul : ∀ a b : F, eps (a * b) = eps a * eps b := by
          intro a b
          simp [hepsdef, mul_pow]
        have heps_fx : eps (f x) = eps x := by
          rw [hfeps x, heps_mul]
          rcases heps_sq x hx with h | h <;> rw [h]
          · simp [hepsdef]
          · rw [heps_neg]
            simp
        rw [hfeps (f x), heps_fx, hfeps x]
        rcases heps_sq x hx with h | h <;> rw [h] <;> simp [mul_assoc]
    have hddt : ∀ a b : F, cDDT f 0 a b = 1 := by
      intro a b
      unfold cDDT
      have hset : Finset.univ.filter (fun x : F => f (x + a) - 0 * f x = b)
          = {f b - a} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_mul,
          sub_zero, Finset.mem_singleton]
        constructor
        · intro h
          have := congrArg f h
          rw [hfinv] at this
          rw [← this]
          abel
        · intro h
          rw [h]
          have : f b - a + a = f b := by abel
          rw [this, hfinv]
      rw [hset]
      simp
    unfold cDiffUniformity
    apply le_antisymm
    · apply Finset.sup_le
      intro pair _
      rw [hddt pair.1 pair.2]
    · have hmem : (0, 0) ∈ Finset.univ.filter
          (fun pair : F × F => (0 : F) ≠ 1 ∨ pair.1 ≠ 0) := by
        simp
      have := Finset.le_sup (f := fun pair : F × F => cDDT f 0 pair.1 pair.2) hmem
      simpa [hddt] using this
  · intro hchi
    have hnsq_neg : ¬ IsSquare (-1 : F) :=
      quadraticChar_neg_one_iff_not_isSquare.mp hchi
    have hneg_ne_one : (-1 : F) ≠ 1 := by
      intro h
      apply hnsq_neg
      rw [h]
      exact ⟨1, by simp⟩
    have heps_neg : eps (-1) = -1 := by
      rcases heps_sq (-1) hneg_one_ne_zero with h | h
      · exfalso
        exact hnsq_neg ((heps_one_iff (-1) hneg_one_ne_zero).mp h)
      · exact h
    have hf_neg : ∀ x : F, f (-x) = f x := by
      intro x
      have heps_negx : eps (-x) = eps (-1) * eps x := by
        simp only [hepsdef, ← neg_one_mul x, mul_pow]
      rw [hfeps (-x), heps_negx, heps_neg, hfeps x]
      ring
    have hf_square : ∀ x : F, x ≠ 0 → IsSquare (f x) := by
      intro x hx
      rw [hfeps x]
      rcases heps_sq x hx with h | h
      · rw [h, one_mul]
        exact (heps_one_iff x hx).mp h
      · rw [h]
        have hnsq_x : ¬ IsSquare x := by
          intro hs
          have := (heps_one_iff x hx).mpr hs
          rw [h] at this
          exact hneg_ne_one this
        have hchi_x : quadraticChar F x = -1 :=
          quadraticChar_neg_one_iff_not_isSquare.mpr hnsq_x
        have hchi_negx : quadraticChar F (-x) = 1 := by
          have hmul := map_mul (quadraticChar F) (-1) x
          rw [hchi, hchi_x] at hmul
          simpa using hmul
        have hsq : IsSquare (-x) :=
          (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr hx)).mp hchi_negx
        simpa using hsq
    have hddt : ∀ b : F, cDDT f 0 1 b =
        if b = 0 then 1 else if IsSquare b then 2 else 0 := by
      intro b
      have hshift : cDDT f 0 1 b =
          (Finset.univ.filter (fun y : F => f y = b)).card := by
        unfold cDDT
        apply Finset.card_bij (fun x _ => x + 1)
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          simpa using hx
        · intro x _ y _ hxy
          simpa using hxy
        · intro y hy
          refine ⟨y - 1, ?_, by abel⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          have : y - 1 + 1 = y := by abel
          rw [this]
          simpa using hy
      rw [hshift]
      by_cases hb : b = 0
      · subst hb
        simp only [if_pos rfl]
        have hset : Finset.univ.filter (fun y : F => f y = 0) = {0} := by
          ext y
          simp [hf_zero]
        rw [hset]
        simp
      · simp only [if_neg hb]
        by_cases hsq : IsSquare b
        · simp only [if_pos hsq]
          have hfb : f b = b := by
            rw [hfeps b, (heps_one_iff b hb).mpr hsq, one_mul]
          have hset : Finset.univ.filter (fun y : F => f y = b) = {b, -b} := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hy
              have hy_ne : y ≠ 0 := by
                intro h0
                rw [h0, (hf_zero 0).mpr rfl] at hy
                exact hb hy.symm
              rw [hfeps y] at hy
              rcases heps_sq y hy_ne with h | h <;> rw [h] at hy
              · left
                simpa using hy
              · right
                have : -y = b := by simpa using hy
                rw [← this]
                simp
            · rintro (rfl | rfl)
              · exact hfb
              · rw [hf_neg, hfb]
          rw [hset, Finset.card_pair]
          intro h
          apply hneg_ne_one
          have h2 : (1 : F) * b = (-1) * b := by
            rw [one_mul, neg_one_mul]
            exact h
          exact (mul_right_cancel₀ hb h2).symm
        · simp only [if_neg hsq]
          have hset : Finset.univ.filter (fun y : F => f y = b) = ∅ := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false]
            intro hy
            by_cases hy0 : y = 0
            · rw [hy0, (hf_zero 0).mpr rfl] at hy
              exact hb hy.symm
            · exact hsq (hy ▸ hf_square y hy0)
          rw [hset]
          simp
    -- counting
    have hDval : ∀ b, cDDT f 0 1 b = 0 ∨ cDDT f 0 1 b = 1 ∨ cDDT f 0 1 b = 2 := by
      intro b
      rw [hddt b]
      by_cases hb : b = 0
      · simp [hb]
      · by_cases hs : IsSquare b <;> simp [hb, hs]
    have hc1 : cOmega f 0 1 = 1 := by
      unfold cOmega
      have hset : Finset.univ.filter (fun b : F => cDDT f 0 1 b = 1) = {0} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        rw [hddt b]
        by_cases hb : b = 0
        · simp [hb]
        · by_cases hs : IsSquare b <;> simp [hb, hs]
      rw [hset]
      simp
    have hsumD : ∑ b : F, cDDT f 0 1 b = q := by
      have h1 : ∑ b : F, cDDT f 0 1 b = ∑ b : F,
          (Finset.univ.filter (fun x : F => f (x + 1) = b)).card := by
        apply Finset.sum_congr rfl
        intro b _
        unfold cDDT
        congr 1
        ext x
        simp
      rw [h1]
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun x : F => f (x + 1)) (s := (Finset.univ : Finset F))
        (t := (Finset.univ : Finset F)) (by intro x _; simp)
      rw [← hfib]
      simp [hcard, hqdef]
    have hgroup_card : (cOmega f 0 0) + (cOmega f 0 1) + (cOmega f 0 2) = q := by
      have h := Finset.card_eq_sum_card_fiberwise (f := fun b => cDDT f 0 1 b)
        (t := ({0, 1, 2} : Finset ℕ)) (s := (Finset.univ : Finset F))
        (by intro b _; rcases hDval b with h | h | h <;> simp [h])
      simp only [Finset.sum_insert (by norm_num : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
        Finset.sum_insert (by norm_num : (1 : ℕ) ∉ ({2} : Finset ℕ)),
        Finset.sum_singleton] at h
      unfold cOmega
      have hcard_univ : (Finset.univ : Finset F).card = q := by simp [hcard]
      omega
    have hgroup_sum : (cOmega f 0 1) + 2 * (cOmega f 0 2) = q := by
      have h := Finset.sum_fiberwise_of_maps_to (g := fun b => cDDT f 0 1 b)
        (t := ({0, 1, 2} : Finset ℕ)) (s := Finset.univ)
        (f := fun b => cDDT f 0 1 b)
        (by intro b _; rcases hDval b with h | h | h <;> simp [h])
      rw [hsumD] at h
      simp only [Finset.sum_insert (by norm_num : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
        Finset.sum_insert (by norm_num : (1 : ℕ) ∉ ({2} : Finset ℕ)),
        Finset.sum_singleton] at h
      have hfib : ∀ i : ℕ, ∑ b ∈ Finset.univ.filter (fun b => cDDT f 0 1 b = i), cDDT f 0 1 b
          = i * (cOmega f 0 i) := by
        intro i
        trans ∑ _b ∈ Finset.univ.filter (fun b => cDDT f 0 1 b = i), i
        · apply Finset.sum_congr rfl
          intro b hb
          exact (Finset.mem_filter.mp hb).2
        · rw [Finset.sum_const, smul_eq_mul, mul_comm]
          rfl
      rw [hfib 0, hfib 1, hfib 2] at h
      omega
    have hc02 : cOmega f 0 0 = cOmega f 0 2 := by omega
    have hc2 : 2 * (cOmega f 0 2) = q - 1 := by omega
    refine ⟨?_, ?_, hc1, ?_, ?_⟩
    · -- uniformity = 2
      unfold cDiffUniformity
      apply le_antisymm
      · apply Finset.sup_le
        intro pair _
        -- cDDT f 0 a b ≤ 2 for all a, by shifting
        have hshift : cDDT f 0 pair.1 pair.2 = cDDT f 0 1 pair.2 := by
          unfold cDDT
          apply Finset.card_bij (fun x _ => x + pair.1 - 1)
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            have : x + pair.1 - 1 + 1 = x + pair.1 := by abel
            rw [this]
            simpa using hx
          · intro x _ y _ hxy
            have := congrArg (· + 1 - pair.1) hxy
            simpa [add_assoc] using this
          · intro y hy
            refine ⟨y + 1 - pair.1, ?_, by abel⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            have : y + 1 - pair.1 + pair.1 = y + 1 := by abel
            rw [this]
            simpa using hy
        rw [hshift]
        rcases hDval pair.2 with h | h | h <;> omega
      · -- attained at a = 1, b = 1 (nonzero square)
        have hmem : (1, 1) ∈ Finset.univ.filter
            (fun pair : F × F => (0 : F) ≠ 1 ∨ pair.1 ≠ 0) := by
          simp
        have hle := Finset.le_sup
          (f := fun pair : F × F => cDDT f 0 pair.1 pair.2) hmem
        have hval : cDDT f 0 1 1 = 2 := by
          rw [hddt 1]
          simp
        simpa [hval] using hle
    · -- cOmega 0
      have hq' : (q : ℚ) = (p : ℚ) ^ n := by simp [hqdef]
      have : (cOmega f 0 0 : ℚ) = ((q : ℚ) - 1) / 2 := by
        have h2 : 2 * (cOmega f 0 0) = q - 1 := by omega
        have hq1' : 1 ≤ q := by omega
        have hcast : (2 : ℚ) * (cOmega f 0 0 : ℚ) = (q : ℚ) - 1 := by
          have := congrArg (fun m : ℕ => (m : ℚ)) h2
          simp only [Nat.cast_mul, Nat.cast_ofNat] at this
          rw [Nat.cast_sub hq1'] at this
          simpa using this
        linarith
      rw [this, hq']
    · -- cOmega 2
      have hq' : (q : ℚ) = (p : ℚ) ^ n := by simp [hqdef]
      have : (cOmega f 0 2 : ℚ) = ((q : ℚ) - 1) / 2 := by
        have hq1' : 1 ≤ q := by omega
        have hcast : (2 : ℚ) * (cOmega f 0 2 : ℚ) = (q : ℚ) - 1 := by
          have := congrArg (fun m : ℕ => (m : ℚ)) hc2
          simp only [Nat.cast_mul, Nat.cast_ofNat] at this
          rw [Nat.cast_sub hq1'] at this
          simpa using this
        linarith
      rw [this, hq']
    · intro i hi0 hi1 hi2
      unfold cOmega
      have hset : Finset.univ.filter (fun b : F => cDDT f 0 1 b = i) = ∅ := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        intro hb
        have := hDval b
        rcases this with h | h | h <;> omega
      rw [hset]
      simp

end Sub.S9358
