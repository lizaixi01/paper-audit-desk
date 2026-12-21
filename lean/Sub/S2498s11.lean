import Mathlib
import Audit.A2498
import Audit.A2498s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2498s11

theorem solution : Audit.A2498.claim_11 ↔ Audit.A2498s11.claim_1 := by
  have hpoint :
      ∀ (F : Type) [Field F] [Fintype F] (n : ℕ) (C : Submodule F (Fin n → F))
        (d1 d2 : DecidablePred (fun c : F => c ≠ 0)),
        (Audit.A2498.isMinimalCode C ↔
          ∀ a ∈ C, ∀ b ∈ C, LinearIndependent F ![a, b] →
            (∑ c ∈ @Finset.filter F (fun c : F => c ≠ 0) d1 Finset.univ,
              Audit.A2498.vecWt (a + c • b)) + Audit.A2498.vecWt b ≠
              (Fintype.card F - 1) * Audit.A2498.vecWt a) ↔
        (Audit.A2498s11.isMinimalCode C ↔
          ∀ a ∈ C, ∀ b ∈ C, (∀ c₁ c₂ : F, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0) →
            (∑ c ∈ @Finset.filter F (fun c : F => c ≠ 0) d2 Finset.univ,
              (Audit.A2498s11.hammingWt (a + c • b) : ℤ)) ≠
              ((Fintype.card F : ℤ) - 1) * (Audit.A2498s11.hammingWt a : ℤ) -
                (Audit.A2498s11.hammingWt b : ℤ)) := by
    intro F _ _ n C d1 d2
    have hmin : Audit.A2498.isMinimalCode C ↔ Audit.A2498s11.isMinimalCode C := by
      constructor
      · intro hm u hu v hv hs
        apply hm u hu v hv
        intro i hi
        have hmem : i ∈ Audit.A2498s11.vecSupport u := by
          apply hs
          simp only [Audit.A2498s11.vecSupport, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hi
        simp only [Audit.A2498s11.vecSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem
      · intro hm u hu v hv hc
        apply hm u hu v hv
        intro i hi
        simp only [Audit.A2498s11.vecSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hc i hi
    have hwt : ∀ v : Fin n → F, Audit.A2498.vecWt v = Audit.A2498s11.hammingWt v := by
      intro v
      exact congrArg Finset.card (Finset.ext fun i => by
        simp only [Audit.A2498s11.vecSupport, Finset.mem_filter, Finset.mem_univ, true_and])
    have hfilt : ∀ (d : DecidablePred (fun c : F => c ≠ 0)),
        @Finset.filter F (fun c : F => c ≠ 0) d Finset.univ =
          @Finset.filter F (fun c : F => c ≠ 0) (fun c => Classical.propDecidable (c ≠ 0)) Finset.univ := by
      intro d
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hcard : 1 ≤ Fintype.card F := @Fintype.card_pos F _ ⟨0⟩
    have hsub : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 := by
      have h1 : Fintype.card F - 1 + 1 = Fintype.card F := Nat.sub_add_cancel hcard
      have h2 := congrArg (Nat.cast : ℕ → ℤ) h1
      rw [Nat.cast_add, Nat.cast_one] at h2
      rw [← h2, add_sub_cancel_right]
    have hinj : ∀ x y : ℕ, (x : ℤ) = (y : ℤ) → x = y := fun _ _ hxy => Int.ofNat.inj hxy
    have hne_iff : ∀ a b : Fin n → F,
        ((∑ c ∈ @Finset.filter F (fun c : F => c ≠ 0) d1 Finset.univ,
          Audit.A2498.vecWt (a + c • b)) + Audit.A2498.vecWt b ≠
          (Fintype.card F - 1) * Audit.A2498.vecWt a) ↔
        ((∑ c ∈ @Finset.filter F (fun c : F => c ≠ 0) d2 Finset.univ,
          (Audit.A2498s11.hammingWt (a + c • b) : ℤ)) ≠
          ((Fintype.card F : ℤ) - 1) * (Audit.A2498s11.hammingWt a : ℤ) -
            (Audit.A2498s11.hammingWt b : ℤ)) := by
      intro a b
      have hsum :
          ∑ c ∈ @Finset.filter F (fun c : F => c ≠ 0) d1 Finset.univ,
            Audit.A2498.vecWt (a + c • b) =
          ∑ c ∈ @Finset.filter F (fun c : F => c ≠ 0) d2 Finset.univ,
            Audit.A2498s11.hammingWt (a + c • b) := by
        rw [hfilt d1, hfilt d2]
        exact Finset.sum_congr rfl fun c _ => hwt (a + c • b)
      apply not_congr
      rw [hsum, hwt a, hwt b]
      constructor
      · intro heq
        have heqz := congrArg (Nat.cast : ℕ → ℤ) heq
        rw [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, hsub] at heqz
        rw [← heqz, add_sub_cancel_right]
      · intro heqz
        apply hinj
        rw [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, hsub, heqz, sub_add_cancel]
    have hli : ∀ a b : Fin n → F,
        LinearIndependent F ![a, b] ↔
          ∀ c₁ c₂ : F, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0 := by
      intro a b
      rw [Fintype.linearIndependent_iff]
      constructor
      · intro hl c₁ c₂ hc
        have hsum0 : ∑ i : Fin 2, (![c₁, c₂] i) • (![a, b] i) = 0 := by
          rw [Fin.sum_univ_two]
          exact hc
        have hz := hl ![c₁, c₂] hsum0
        exact ⟨hz 0, hz 1⟩
      · intro hl g hg i
        rw [Fin.sum_univ_two] at hg
        obtain ⟨h0, h1⟩ := hl (g 0) (g 1) hg
        fin_cases i
        · exact h0
        · exact h1
    have hrhs :
        (∀ a ∈ C, ∀ b ∈ C, LinearIndependent F ![a, b] →
          (∑ c ∈ @Finset.filter F (fun c : F => c ≠ 0) d1 Finset.univ,
            Audit.A2498.vecWt (a + c • b)) + Audit.A2498.vecWt b ≠
            (Fintype.card F - 1) * Audit.A2498.vecWt a) ↔
        (∀ a ∈ C, ∀ b ∈ C, (∀ c₁ c₂ : F, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0) →
          (∑ c ∈ @Finset.filter F (fun c : F => c ≠ 0) d2 Finset.univ,
            (Audit.A2498s11.hammingWt (a + c • b) : ℤ)) ≠
            ((Fintype.card F : ℤ) - 1) * (Audit.A2498s11.hammingWt a : ℤ) -
              (Audit.A2498s11.hammingWt b : ℤ)) := by
      constructor
      · intro h a ha b hb hl
        exact (hne_iff a b).mp (h a ha b hb ((hli a b).mpr hl))
      · intro h a ha b hb hl
        exact (hne_iff a b).mpr (h a ha b hb ((hli a b).mp hl))
    exact ⟨fun hp => hmin.symm.trans (hp.trans hrhs),
           fun hq => hmin.trans (hq.trans hrhs.symm)⟩
  constructor
  · intro h F _ _ n C
    exact (hpoint F n C _ _).mp (h F n C)
  · intro h F _ _ n C
    exact (hpoint F n C _ _).mpr (h F n C)

end Sub.S2498s11
