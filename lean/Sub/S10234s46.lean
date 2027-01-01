import Mathlib
import Audit.A10234
import Audit.A10234s46

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10234s46

open scoped BigOperators

theorem solution : Audit.A10234.claim_46 ↔ Audit.A10234s46.claim_1 := by
  constructor
  · intro h p q hp hq
    obtain ⟨K, N, hK, hN, hbound⟩ := h p q hp hq
    constructor
    · refine ⟨K, N, hK, ?_⟩
      intro n hn
      have hplan := (hbound n hn).1
      have hdirect_plan :
          Audit.A10234s46.directComputationTimeForStatistic p q n ≤
            ((Audit.A10234.plan n p q).map Audit.A10234.Pass.time).sum := by
        simp [Audit.A10234s46.directComputationTimeForStatistic,
          Audit.A10234.plan, Audit.A10234.planOne, Audit.A10234.Pass.time]
        ring_nf
        nlinarith [hp, hq]
      simpa [pow_two] using le_trans hdirect_plan hplan
    · refine ⟨K, N, hK, ?_⟩
      intro n hn
      have hplan := (hbound n hn).2.1
      have hdirect_plan :
          Audit.A10234s46.directComputationSpaceForStatistic p q n ≤
            ((Audit.A10234.plan n p q).map Audit.A10234.Pass.space).sum := by
        simp [Audit.A10234s46.directComputationSpaceForStatistic,
          Audit.A10234.plan, Audit.A10234.planOne, Audit.A10234.Pass.space]
        ring_nf
        nlinarith
      simpa [pow_two] using le_trans hdirect_plan hplan
  · intro h p q hp hq
    obtain ⟨⟨Ct, Nt, hCt, hT⟩, ⟨Cs, Ns, hCs, hS⟩⟩ := h p q hp hq
    refine ⟨10 * (Ct + Cs), max (max Nt Ns) 1, ?_, ?_, ?_⟩
    · omega
    · exact lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    · intro n hn
      have hnNt : Nt ≤ n :=
        le_trans (le_max_left Nt Ns)
          (le_trans (le_max_left (max Nt Ns) 1) hn)
      have hnNs : Ns ≤ n :=
        le_trans (le_max_right Nt Ns)
          (le_trans (le_max_left (max Nt Ns) 1) hn)
      have hn1 : 1 ≤ n :=
        le_trans (le_max_right (max Nt Ns) 1) hn
      have hn2 : n ≤ n * n := by
        simpa using Nat.mul_le_mul_left n hn1
      have hTdirect := hT n hnNt
      have hSdirect := hS n hnNs
      have hTplan_le :
          ((Audit.A10234.plan n p q).map Audit.A10234.Pass.time).sum ≤
            10 * Audit.A10234s46.directComputationTimeForStatistic p q n := by
        simp [Audit.A10234.plan, Audit.A10234.planOne, Audit.A10234.Pass.time,
          Audit.A10234s46.directComputationTimeForStatistic]
        ring_nf
        nlinarith [hp, hq, hn1, hn2]
      have hSplan_le :
          ((Audit.A10234.plan n p q).map Audit.A10234.Pass.space).sum ≤
            10 * Audit.A10234s46.directComputationSpaceForStatistic p q n := by
        simp [Audit.A10234.plan, Audit.A10234.planOne, Audit.A10234.Pass.space,
          Audit.A10234s46.directComputationSpaceForStatistic]
        ring_nf
        nlinarith [hp, hq, hn1, hn2]
      have hTbound_nn :
          ((Audit.A10234.plan n p q).map Audit.A10234.Pass.time).sum ≤
            (10 * (Ct + Cs)) * (n * n) := by
        calc
          ((Audit.A10234.plan n p q).map Audit.A10234.Pass.time).sum
              ≤ 10 * Audit.A10234s46.directComputationTimeForStatistic p q n := hTplan_le
          _ ≤ 10 * (Ct * (n * n)) := Nat.mul_le_mul_left 10 hTdirect
          _ ≤ 10 * ((Ct + Cs) * (n * n)) := by
                exact Nat.mul_le_mul_left 10
                  (Nat.mul_le_mul_right (n * n) (by omega : Ct ≤ Ct + Cs))
          _ = (10 * (Ct + Cs)) * (n * n) := by ring
      have hSbound_nn :
          ((Audit.A10234.plan n p q).map Audit.A10234.Pass.space).sum ≤
            (10 * (Ct + Cs)) * (n * n) := by
        calc
          ((Audit.A10234.plan n p q).map Audit.A10234.Pass.space).sum
              ≤ 10 * Audit.A10234s46.directComputationSpaceForStatistic p q n := hSplan_le
          _ ≤ 10 * (Cs * (n * n)) := Nat.mul_le_mul_left 10 hSdirect
          _ ≤ 10 * ((Ct + Cs) * (n * n)) := by
                exact Nat.mul_le_mul_left 10
                  (Nat.mul_le_mul_right (n * n) (by omega : Cs ≤ Ct + Cs))
          _ = (10 * (Ct + Cs)) * (n * n) := by ring
      have hTbound :
          ((Audit.A10234.plan n p q).map Audit.A10234.Pass.time).sum ≤
            (10 * (Ct + Cs)) * n ^ 2 := by
        simpa [pow_two] using hTbound_nn
      have hSbound :
          ((Audit.A10234.plan n p q).map Audit.A10234.Pass.space).sum ≤
            (10 * (Ct + Cs)) * n ^ 2 := by
        simpa [pow_two] using hSbound_nn
      have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn1
      have hnR : (n : ℝ) ≠ 0 := by
        exact_mod_cast (ne_of_gt hnpos)
      have hmean : ∀ t : Fin n → Fin n → ℝ,
          Audit.A10234.mean2 t =
            (∑ i, ∑ j, t i j) / (n : ℝ) ^ 2 := by
        intro t
        unfold Audit.A10234.mean2 Audit.A10234.avg
        rw [← Finset.sum_div]
        rw [div_div, pow_two]
      refine ⟨hTbound, hSbound, ?_⟩
      intro X Y
      let S : ℝ :=
        ∑ i, ∑ j,
          Audit.A10234.dc (Audit.A10234.distTab X) i j *
            Audit.A10234.dc (Audit.A10234.distTab Y) i j
      have hemp :
          Audit.A10234.emp (Audit.A10234.distTab X) (Audit.A10234.distTab Y)
            = S / (n : ℝ) ^ 2 := by
        unfold Audit.A10234.emp Audit.A10234.rawProd
        exact hmean
          (fun i j =>
            Audit.A10234.dc (Audit.A10234.distTab X) i j *
              Audit.A10234.dc (Audit.A10234.distTab Y) i j)
      have hdense : Audit.A10234.dense X Y = S / (n : ℝ) := by
        unfold Audit.A10234.dense
        dsimp [Audit.A10234.rowsDC, Audit.A10234.dc,
          Audit.A10234.mean2, Audit.A10234.avg]
        rfl
      rw [hdense, hemp]
      field_simp [hnR] <;> ring

end Sub.S10234s46
