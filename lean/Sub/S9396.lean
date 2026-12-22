import Mathlib
import Audit.A3722

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9396

open Audit.A3722

theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  classical
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  letI : Fintype (GaloisField 2 8) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField 2 8) := Classical.decEq _
  obtain ⟨u, hu⟩ : ∃ u : (GaloisField 2 8)ˣ, orderOf u = 255 := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 2 8)ˣ)
    refine ⟨g, ?_⟩
    have hcard : Nat.card (GaloisField 2 8)ˣ = 255 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units]
      have h256 : Fintype.card (GaloisField 2 8) = 256 := by
        rw [← Nat.card_eq_fintype_card, GaloisField.card 2 8 (by norm_num)]
        norm_num
      rw [h256]
    have hord := orderOf_eq_card_of_forall_mem_zpowers hg
    rwa [hcard] at hord
  set ξ : GaloisField 2 8 := ((u ^ 15 : (GaloisField 2 8)ˣ) : GaloisField 2 8) with hξdef
  have hξ : IsPrimitiveRoot ξ 17 := by
    rw [hξdef]
    have h1 : ((u ^ 15 : (GaloisField 2 8)ˣ) : GaloisField 2 8) ^ 17 = 1 := by
      have hunit : (u ^ 15) ^ 17 = 1 := by
        rw [← pow_mul]
        have h255 : u ^ 255 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
        convert h255 using 2
      have hval := congrArg Units.val hunit
      simpa using hval
    refine ⟨h1, fun l hl => ?_⟩
    have h2 : (u ^ 15) ^ l = 1 := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one]
      exact hl
    have hdvd : orderOf u ∣ 15 * l := by
      rw [orderOf_dvd_iff_pow_eq_one, pow_mul]
      exact h2
    rw [hu] at hdvd
    omega
  have hspec := h (ZMod 2) (GaloisField 2 8) ξ 2 4 3 (by simp) (by norm_num)
    (by norm_num) (by simpa using hξ) (by norm_num) (by norm_num)
  have hk0 : (Module.finrank (ZMod 2) (bchCode (ZMod 2) ξ 2 17 4 0) : ℤ) = 0 := by
    have h2 := hspec.2.2.1
    norm_num at h2
    have hbot : bchCode (ZMod 2) ξ 2 17 4 0 = ⊥ := h2
    rw [hbot]
    simp
  -- The code contains the kernel of two evaluation maps, so its dimension is large.
  set φ : (Fin 17 → ZMod 2) →ₗ[ZMod 2] ZMod 2 × GaloisField 2 8 :=
  { toFun := fun c => (∑ l, c l,
      ∑ l, algebraMap (ZMod 2) (GaloisField 2 8) (c l) * ξ ^ (l : ℕ))
    map_add' := fun c d => by
      ext <;> simp [Finset.sum_add_distrib, add_mul]
    map_smul' := fun a c => by
      ext <;> simp [Finset.mul_sum, Algebra.smul_def, mul_assoc] }
  have hkerle : LinearMap.ker φ ≤ bchCode (ZMod 2) ξ 2 17 4 0 := by
    intro c hc i hi
    have hc0 : φ c = 0 := hc
    have hsum : ∑ l, c l = 0 := congrArg Prod.fst hc0
    have h1 : ∑ l, algebraMap (ZMod 2) (GaloisField 2 8) (c l) * ξ ^ (l : ℕ) = 0 :=
      congrArg Prod.snd hc0
    have hdouble : ∀ t : ℕ,
        ∑ l, algebraMap (ZMod 2) (GaloisField 2 8) (c l) * (ξ ^ (2 * t)) ^ (l : ℕ)
          = (∑ l, algebraMap (ZMod 2) (GaloisField 2 8) (c l) * (ξ ^ t) ^ (l : ℕ)) ^ 2 := by
      intro t
      rw [sum_pow_char 2]
      apply Finset.sum_congr rfl
      intro l _
      have hsq : (algebraMap (ZMod 2) (GaloisField 2 8) (c l)) ^ 2
          = algebraMap (ZMod 2) (GaloisField 2 8) (c l) := by
        rw [← map_pow]
        congr 1
        have hall : ∀ x : ZMod 2, x ^ 2 = x := by intro x; fin_cases x <;> rfl
        exact hall (c l)
      have hpow2 : (ξ ^ (2 * t)) ^ (l : ℕ) = ((ξ ^ t) ^ (l : ℕ)) ^ 2 := by
        rw [← pow_mul, ← pow_mul, ← pow_mul]
        congr 1
        ring
      rw [mul_pow, hsq, hpow2]
    have hpow : ∀ k : ℕ,
        ∑ l, algebraMap (ZMod 2) (GaloisField 2 8) (c l) * (ξ ^ (2 ^ k)) ^ (l : ℕ) = 0 := by
      intro k
      induction k with
      | zero =>
        simpa using h1
      | succ k ih =>
        have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        rw [h2k, hdouble, ih]
        norm_num
    have hsub : bchDefiningSet 2 17 4 0 ⊆ {0, 1, 2, 4, 8, 9, 13, 15, 16} := by decide
    have hi' := hsub hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
    rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [pow_zero, one_pow, mul_one]
      rw [← map_sum, hsum, map_zero]
    · simpa using h1
    · have := hpow 1
      norm_num at this
      exact this
    · have := hpow 2
      norm_num at this
      exact this
    · have := hpow 3
      norm_num at this
      exact this
    · have h17 : ξ ^ 17 = 1 := hξ.pow_eq_one
      have hξ9 : ξ ^ 9 = ξ ^ (2 ^ 7) := by
        have h3 : ξ ^ (2 ^ 7) = ξ ^ 9 * (ξ ^ 17) ^ 7 := by
          rw [← pow_mul, ← pow_add]
          congr 1
        rw [h17] at h3
        simpa using h3.symm
      rw [hξ9]
      exact hpow 7
    · have h17 : ξ ^ 17 = 1 := hξ.pow_eq_one
      have hξ13 : ξ ^ 13 = ξ ^ (2 ^ 6) := by
        have h3 : ξ ^ (2 ^ 6) = ξ ^ 13 * (ξ ^ 17) ^ 3 := by
          rw [← pow_mul, ← pow_add]
          congr 1
        rw [h17] at h3
        simpa using h3.symm
      rw [hξ13]
      exact hpow 6
    · have h17 : ξ ^ 17 = 1 := hξ.pow_eq_one
      have hξ15 : ξ ^ 15 = ξ ^ (2 ^ 5) := by
        have h3 : ξ ^ (2 ^ 5) = ξ ^ 15 * ξ ^ 17 := by
          rw [← pow_add]
          norm_num
        rw [h17, mul_one] at h3
        exact h3.symm
      rw [hξ15]
      exact hpow 5
    · have hξ16 : ξ ^ 16 = ξ ^ (2 ^ 4) := by
        norm_num
      rw [hξ16]
      exact hpow 4
  have hdimker : 8 ≤ Module.finrank (ZMod 2) (LinearMap.ker φ) := by
    have hrank := LinearMap.finrank_range_add_finrank_ker φ
    have hrange : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ 9 := by
      calc Module.finrank (ZMod 2) (LinearMap.range φ)
          ≤ Module.finrank (ZMod 2) (ZMod 2 × GaloisField 2 8) :=
            Submodule.finrank_le _
        _ = 9 := by
            rw [Module.finrank_prod, Module.finrank_self, GaloisField.finrank 2 (by norm_num)]
    have hdom : Module.finrank (ZMod 2) (Fin 17 → ZMod 2) = 17 := by simp
    omega
  have hdim : 8 ≤ Module.finrank (ZMod 2) (bchCode (ZMod 2) ξ 2 17 4 0) :=
    le_trans hdimker (Submodule.finrank_mono hkerle)
  omega

end Sub.S9396
