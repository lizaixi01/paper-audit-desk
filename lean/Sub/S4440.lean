import Mathlib
import Audit.A4346
import Audit.A4346s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4440

open Finset

theorem solution : Audit.A4346.claim_1 ↔ Audit.A4346s1.claim_1 := by
  constructor
  · intro h n hn F hUC hcard
    by_cases hproper : F ⊂ Finset.univ
    · exact h n hn F hproper hUC hcard
    · have hEq : F = Finset.univ := by
        by_contra hne
        exact hproper (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ F, hne⟩)
      subst hEq
      let i : Fin n := ⟨0, by omega⟩
      refine ⟨i, ?_⟩
      have hfilter : ((Finset.univ : Finset (Finset (Fin n))).filter (fun A => i ∈ A)) =
          (Finset.univ.erase i).powerset.image (fun B => insert i B) := by
        ext A
        simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
        constructor
        · intro hA
          refine ⟨A.erase i, ?_, insert_erase hA⟩
          intro j hj
          exact mem_erase.mpr ⟨(mem_erase.mp hj).1, mem_univ j⟩
        · rintro ⟨B, hB, rfl⟩
          exact mem_insert_self i B
      have hinj : Set.InjOn (fun B : Finset (Fin n) => insert i B)
          ↑((Finset.univ.erase i).powerset) := by
        intro B hB C hC hBC
        have hB' := Finset.mem_powerset.mp hB
        have hC' := Finset.mem_powerset.mp hC
        have hiB : i ∉ B := by
          intro hi
          exact (mem_erase.mp (hB' hi)).1 rfl
        have hiC : i ∉ C := by
          intro hi
          exact (mem_erase.mp (hC' hi)).1 rfl
        have := congrArg (fun S : Finset (Fin n) => S.erase i) hBC
        simpa [Finset.erase_insert hiB, Finset.erase_insert hiC] using this
      have hcount : ((Finset.univ : Finset (Finset (Fin n))).filter (fun A => i ∈ A)).card = 2^(n-1) := by
        rw [hfilter, Finset.card_image_of_injOn hinj, Finset.card_powerset, Finset.card_erase_of_mem (mem_univ _)]
        simp
      rw [Audit.A4346s1.paDegree, hcount]
      have hpow : (2 : ℕ) ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 from (Nat.sub_add_cancel hn).symm]
        rw [pow_succ, mul_comm]
      simp only [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
      exact le_of_eq hpow
  · intro h2 n hn F hproper hUC hcard
    exact h2 n hn F hUC hcard

end Sub.S4440
