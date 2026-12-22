import Mathlib
import Audit.A3722

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9397

open Audit.A3722

theorem refute_claim_5 : ¬ claim_5 := by
  intro h
  classical
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  letI : Fintype (GaloisField 2 6) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField 2 6) := Classical.decEq _
  obtain ⟨u, hu⟩ : ∃ u : (GaloisField 2 6)ˣ, orderOf u = 63 := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 2 6)ˣ)
    refine ⟨g, ?_⟩
    have hcard : Nat.card (GaloisField 2 6)ˣ = 63 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units]
      have h64 : Fintype.card (GaloisField 2 6) = 64 := by
        rw [← Nat.card_eq_fintype_card, GaloisField.card 2 6 (by norm_num)]
        norm_num
      rw [h64]
    have := orderOf_eq_card_of_forall_mem_zpowers hg
    rwa [hcard] at this
  set ξ : GaloisField 2 6 := ((u ^ 7 : (GaloisField 2 6)ˣ) : GaloisField 2 6) with hξdef
  have hξ : IsPrimitiveRoot ξ 9 := by
    rw [hξdef]
    have h1 : ((u ^ 7 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ 9 = 1 := by
      have : (u ^ 7) ^ 9 = 1 := by
        rw [← pow_mul]
        have : u ^ 63 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
        convert this using 2
      have hval := congrArg Units.val this
      simpa using hval
    refine ⟨h1, fun l hl => ?_⟩
    have h2 : (u ^ 7) ^ l = 1 := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one]
      exact hl
    have hdvd : orderOf u ∣ 7 * l := by
      rw [orderOf_dvd_iff_pow_eq_one]
      rw [← pow_mul] at h2
      exact h2
    rw [hu] at hdvd
    omega
  have hspec := h (ZMod 2) (GaloisField 2 6) ξ 2 3 4 (by simp) (by norm_num)
    (by norm_num) (by simpa using hξ) (by norm_num) (by norm_num)
  have hk : (Module.finrank (ZMod 2) (bchCode (ZMod 2) ξ 2 9 4 1) : ℤ) = 3 := by
    have h2 := hspec.2 (by norm_num)
    norm_num at h2
    exact h2
  have hle : Module.finrank (ZMod 2) (bchCode (ZMod 2) ξ 2 9 4 1) ≤ 1 := by
    rw [finrank_le_one_iff]
    have hones : (fun _ : Fin 9 => (1 : ZMod 2)) ∈ bchCode (ZMod 2) ξ 2 9 4 1 := by
      intro i hi
      have hsub : bchDefiningSet 2 9 4 1 ⊆ Finset.Icc 1 8 := by decide
      have hi' : i ∈ Finset.Icc 1 8 := hsub hi
      simp only [Finset.mem_Icc] at hi'
      have hsum : ∑ j : Fin 9, algebraMap (ZMod 2) (GaloisField 2 6) 1 * (ξ ^ i) ^ (j : ℕ)
          = ∑ j ∈ Finset.range 9, (ξ ^ i) ^ j := by
        rw [Finset.sum_range]
        apply Finset.sum_congr rfl
        intro j _
        simp
      rw [hsum]
      have hne : ξ ^ i ≠ 1 := by
        intro hcon
        have := (hξ.pow_eq_one_iff_dvd i).mp hcon
        omega
      have hpow : (ξ ^ i) ^ 9 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow]
      have hgeom := geom_sum_mul_neg (ξ ^ i) 9
      rw [hpow] at hgeom
      have : (∑ j ∈ Finset.range 9, (ξ ^ i) ^ j) * (1 - ξ ^ i) = 0 := by
        rw [hgeom]; simp
      rcases mul_eq_zero.mp this with h0 | h0
      · exact h0
      · exfalso; apply hne; exact (eq_of_sub_eq_zero h0).symm
    refine ⟨⟨fun _ => 1, hones⟩, fun w => ?_⟩
    obtain ⟨c, hc⟩ := w
    refine ⟨c 0, ?_⟩
    apply Subtype.ext
    funext j
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_one]
    -- all entries of c are equal, by discrete Fourier inversion
    have hS : ∀ i : ℕ, 1 ≤ i → i ≤ 8 →
        ∑ l : Fin 9, algebraMap (ZMod 2) (GaloisField 2 6) (c l) * (ξ ^ i) ^ (l : ℕ) = 0 := by
      intro i hi1 hi8
      apply hc
      have hmem : ∀ i ∈ Finset.Icc 1 8, i ∈ bchDefiningSet 2 9 4 1 := by decide
      exact hmem i (by simp only [Finset.mem_Icc]; omega)
    have hfourier : ∀ j : Fin 9,
        algebraMap (ZMod 2) (GaloisField 2 6) (c j)
          = ∑ l : Fin 9, algebraMap (ZMod 2) (GaloisField 2 6) (c l) := by
      intro j
      have key : ∑ i ∈ Finset.range 9, (ξ ^ i) ^ (9 - (j : ℕ)) *
          (∑ l : Fin 9, algebraMap (ZMod 2) (GaloisField 2 6) (c l) * (ξ ^ i) ^ (l : ℕ))
          = ∑ l : Fin 9, algebraMap (ZMod 2) (GaloisField 2 6) (c l) := by
        have hterm : ∀ i ∈ Finset.range 9, (ξ ^ i) ^ (9 - (j : ℕ)) *
            (∑ l : Fin 9, algebraMap (ZMod 2) (GaloisField 2 6) (c l) * (ξ ^ i) ^ (l : ℕ))
            = if i = 0 then ∑ l : Fin 9, algebraMap (ZMod 2) (GaloisField 2 6) (c l) else 0 := by
          intro i hi
          rw [Finset.mem_range] at hi
          by_cases hi0 : i = 0
          · subst hi0; simp
          · rw [if_neg hi0, hS i (by omega) (by omega), mul_zero]
        rw [Finset.sum_congr rfl hterm]
        simp
      have key2 : ∑ i ∈ Finset.range 9, (ξ ^ i) ^ (9 - (j : ℕ)) *
          (∑ l : Fin 9, algebraMap (ZMod 2) (GaloisField 2 6) (c l) * (ξ ^ i) ^ (l : ℕ))
          = algebraMap (ZMod 2) (GaloisField 2 6) (c j) := by
        have hinner : ∀ e : ℕ, 1 ≤ e → e ≤ 17 →
            ∑ i ∈ Finset.range 9, (ξ ^ e) ^ i = if e = 9 then 1 else 0 := by
          intro e he1 he17
          by_cases he9 : e = 9
          · subst he9
            rw [if_pos rfl, hξ.pow_eq_one]
            simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
            have h9 : ((9 : ℕ) : GaloisField 2 6) = ((1 : ℕ) : GaloisField 2 6) := by
              rw [CharP.natCast_eq_natCast (GaloisField 2 6) 2]
              decide
            simpa using h9
          · rw [if_neg he9]
            have hne : ξ ^ e ≠ 1 := by
              intro hcon
              have hdvd := (hξ.pow_eq_one_iff_dvd e).mp hcon
              omega
            have hpow : (ξ ^ e) ^ 9 = 1 := by
              rw [← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow]
            have hgeom := geom_sum_mul_neg (ξ ^ e) 9
            rw [hpow] at hgeom
            have hz : (∑ i ∈ Finset.range 9, (ξ ^ e) ^ i) * (1 - ξ ^ e) = 0 := by
              rw [hgeom]; simp
            rcases mul_eq_zero.mp hz with h0 | h0
            · exact h0
            · exfalso; apply hne; exact (eq_of_sub_eq_zero h0).symm
        calc ∑ i ∈ Finset.range 9, (ξ ^ i) ^ (9 - (j : ℕ)) *
              (∑ l : Fin 9, algebraMap (ZMod 2) (GaloisField 2 6) (c l) * (ξ ^ i) ^ (l : ℕ))
            = ∑ i ∈ Finset.range 9, ∑ l : Fin 9,
              algebraMap (ZMod 2) (GaloisField 2 6) (c l) * (ξ ^ ((l : ℕ) + 9 - (j : ℕ))) ^ i := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro l _
              have hj9 : (j : ℕ) ≤ 8 := by omega
              calc (ξ ^ i) ^ (9 - (j : ℕ)) *
                    (algebraMap (ZMod 2) (GaloisField 2 6) (c l) * (ξ ^ i) ^ (l : ℕ))
                  = algebraMap (ZMod 2) (GaloisField 2 6) (c l) *
                    ((ξ ^ i) ^ (9 - (j : ℕ)) * (ξ ^ i) ^ (l : ℕ)) := by ring
                _ = algebraMap (ZMod 2) (GaloisField 2 6) (c l) *
                    (ξ ^ ((l : ℕ) + 9 - (j : ℕ))) ^ i := by
                    congr 1
                    rw [← pow_add, ← pow_mul, ← pow_mul]
                    congr 1
                    have hexp : 9 - (j : ℕ) + (l : ℕ) = (l : ℕ) + 9 - (j : ℕ) := by omega
                    rw [hexp]
                    ring
          _ = ∑ l : Fin 9, algebraMap (ZMod 2) (GaloisField 2 6) (c l) *
              (∑ i ∈ Finset.range 9, (ξ ^ ((l : ℕ) + 9 - (j : ℕ))) ^ i) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro l _
              rw [Finset.mul_sum]
          _ = algebraMap (ZMod 2) (GaloisField 2 6) (c j) := by
              rw [Finset.sum_eq_single j]
              · have hj9 : (j : ℕ) ≤ 8 := by omega
                have he : (j : ℕ) + 9 - (j : ℕ) = 9 := by omega
                rw [he, hinner 9 (by norm_num) (by norm_num), if_pos rfl, mul_one]
              · intro l _ hlj
                have hl9 : (l : ℕ) ≤ 8 := by omega
                have hj9 : (j : ℕ) ≤ 8 := by omega
                have hne : (l : ℕ) + 9 - (j : ℕ) ≠ 9 := by
                  intro hcon
                  apply hlj
                  apply Fin.ext
                  omega
                rw [hinner _ (by omega) (by omega), if_neg hne, mul_zero]
              · simp
      rw [← key, key2]
    have h0 := hfourier 0
    have hj := hfourier j
    have heq : algebraMap (ZMod 2) (GaloisField 2 6) (c 0)
        = algebraMap (ZMod 2) (GaloisField 2 6) (c j) := by rw [h0, hj]
    have hinj : Function.Injective (algebraMap (ZMod 2) (GaloisField 2 6)) :=
      RingHom.injective _
    exact hinj heq
  omega

end Sub.S9397
