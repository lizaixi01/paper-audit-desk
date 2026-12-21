import Mathlib
import Audit.A2498
import Audit.A2498s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2498s10

theorem solution : Audit.A2498.claim_10 ↔ Audit.A2498s10.claim_1 := by
  have hpoint :
      ∀ (F : Type) [Field F] [Fintype F] (n : ℕ) (a b : Fin n → F)
        (d1 d2 : DecidablePred (fun c : F => c ≠ 0)),
        (Audit.A2498.vecCovers b a ↔
          (∑ c ∈ @Finset.filter F (fun c : F => c ≠ 0) d1 Finset.univ,
            Audit.A2498.vecWt (a + c • b)) + Audit.A2498.vecWt b =
            (Fintype.card F - 1) * Audit.A2498.vecWt a) ↔
        (Audit.A2498s10.vecSupport b ⊆ Audit.A2498s10.vecSupport a ↔
          (∑ c ∈ @Finset.filter F (fun c : F => c ≠ 0) d2 Finset.univ,
            (Audit.A2498s10.hammingWt (a + c • b) : ℤ)) =
            ((Fintype.card F : ℤ) - 1) * (Audit.A2498s10.hammingWt a : ℤ) -
              (Audit.A2498s10.hammingWt b : ℤ)) := by
    intro F _ _ n a b d1 d2
    have hcov : Audit.A2498.vecCovers b a ↔
        Audit.A2498s10.vecSupport b ⊆ Audit.A2498s10.vecSupport a := by
      constructor
      · intro hc i hi
        simp only [Audit.A2498s10.vecSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hc i hi
      · intro hs i hi
        have hmem : i ∈ Audit.A2498s10.vecSupport a := by
          apply hs
          simp only [Audit.A2498s10.vecSupport, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hi
        simp only [Audit.A2498s10.vecSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem
    have hwt : ∀ v : Fin n → F, Audit.A2498.vecWt v = Audit.A2498s10.hammingWt v := by
      intro v
      exact congrArg Finset.card (Finset.ext fun i => by
        simp only [Audit.A2498s10.vecSupport, Finset.mem_filter, Finset.mem_univ, true_and])
    have hfilt : ∀ (d : DecidablePred (fun c : F => c ≠ 0)),
        @Finset.filter F (fun c : F => c ≠ 0) d Finset.univ =
          @Finset.filter F (fun c : F => c ≠ 0) (fun c => Classical.propDecidable (c ≠ 0)) Finset.univ := by
      intro d
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum :
        ∑ c ∈ @Finset.filter F (fun c : F => c ≠ 0) d1 Finset.univ,
          Audit.A2498.vecWt (a + c • b) =
        ∑ c ∈ @Finset.filter F (fun c : F => c ≠ 0) d2 Finset.univ,
          Audit.A2498s10.hammingWt (a + c • b) := by
      rw [hfilt d1, hfilt d2]
      exact Finset.sum_congr rfl fun c _ => hwt (a + c • b)
    have hcard : 1 ≤ Fintype.card F := @Fintype.card_pos F _ ⟨0⟩
    have hsub : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 := by
      have h1 : Fintype.card F - 1 + 1 = Fintype.card F := Nat.sub_add_cancel hcard
      have h2 := congrArg (Nat.cast : ℕ → ℤ) h1
      rw [Nat.cast_add, Nat.cast_one] at h2
      rw [← h2, add_sub_cancel_right]
    have hinj : ∀ x y : ℕ, (x : ℤ) = (y : ℤ) → x = y := fun _ _ hxy => Int.ofNat.inj hxy
    have heq_iff :
        ((∑ c ∈ @Finset.filter F (fun c : F => c ≠ 0) d1 Finset.univ,
          Audit.A2498.vecWt (a + c • b)) + Audit.A2498.vecWt b =
          (Fintype.card F - 1) * Audit.A2498.vecWt a) ↔
        ((∑ c ∈ @Finset.filter F (fun c : F => c ≠ 0) d2 Finset.univ,
          (Audit.A2498s10.hammingWt (a + c • b) : ℤ)) =
          ((Fintype.card F : ℤ) - 1) * (Audit.A2498s10.hammingWt a : ℤ) -
            (Audit.A2498s10.hammingWt b : ℤ)) := by
      rw [hsum, hwt a, hwt b]
      constructor
      · intro heq
        have heqz := congrArg (Nat.cast : ℕ → ℤ) heq
        rw [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, hsub] at heqz
        rw [← heqz, add_sub_cancel_right]
      · intro heqz
        apply hinj
        rw [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, hsub, heqz, sub_add_cancel]
    exact ⟨fun hp => hcov.symm.trans (hp.trans heq_iff),
           fun hq => hcov.trans (hq.trans heq_iff.symm)⟩
  constructor
  · intro h F _ _ n a b
    exact (hpoint F n a b _ _).mp (h F n a b)
  · intro h F _ _ n a b
    exact (hpoint F n a b _ _).mpr (h F n a b)

end Sub.S2498s10
