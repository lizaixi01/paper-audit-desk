import Mathlib
import Audit.A1845
import Audit.A1845s3

set_option autoImplicit false

namespace Sub.S1845s3

theorem solution : Audit.A1845.claim_3 ↔ Audit.A1845s3.claim_1 := by
  have hsum12 : ((List.range 12).map
      (Audit.A1845.eccentricityAt 12 Audit.A1845.lollipopTwelveEight)).sum = 54 := by
    decide
  have hsum2 : ((List.range 2).map
      (Audit.A1845.eccentricityAt 2 [(0, 1)])).sum = 2 := by
    decide
  have hmean12 : Audit.A1845.meanEccentricity 12
      Audit.A1845.lollipopTwelveEight = 9 / 2 := by
    unfold Audit.A1845.meanEccentricity
    rw [hsum12]
    norm_num
  have hmean2 : Audit.A1845.meanEccentricity 2 [(0, 1)] = 1 := by
    unfold Audit.A1845.meanEccentricity
    rw [hsum2]
    norm_num
  have hnot1 : ¬ Audit.A1845.claim_3 := by
    intro hclaim
    unfold Audit.A1845.claim_3 at hclaim
    have harg : (12 - 8 - 2 : ℕ) = 2 := rfl
    rw [harg, hmean12, hmean2] at hclaim
    norm_num at hclaim
  have hnot2 : ¬ Audit.A1845s3.claim_1 := by
    have hadj : ∀ v u : ℕ, v < 4 → u < 4 → v ≠ u →
        Audit.A1845s3.lollipopAdj 4 4 v u := by
      intro v u hv hu hne
      exact ⟨hv, hu, hne, Or.inl ⟨hv, hu⟩⟩
    have hg0 : ∀ v : ℕ,
        Audit.A1845s3.gdist (Audit.A1845s3.lollipopAdj 4 4) 4 v v = 0 := by
      intro v
      classical
      have hex : ∃ t, t ≤ 4 ∧
          Audit.A1845s3.reachStep (Audit.A1845s3.lollipopAdj 4 4) t v v :=
        ⟨0, by norm_num, rfl⟩
      unfold Audit.A1845s3.gdist
      rw [dif_pos hex, Nat.find_eq_iff]
      refine ⟨⟨by norm_num, rfl⟩, ?_⟩
      intro k hk _
      omega
    have hg1 : ∀ v u : ℕ, v < 4 → u < 4 → v ≠ u →
        Audit.A1845s3.gdist (Audit.A1845s3.lollipopAdj 4 4) 4 v u = 1 := by
      intro v u hv hu hne
      classical
      have hex : ∃ t, t ≤ 4 ∧
          Audit.A1845s3.reachStep (Audit.A1845s3.lollipopAdj 4 4) t v u :=
        ⟨1, by norm_num, ⟨u, hadj v u hv hu hne, rfl⟩⟩
      unfold Audit.A1845s3.gdist
      rw [dif_pos hex, Nat.find_eq_iff]
      refine ⟨⟨by norm_num, ⟨u, hadj v u hv hu hne, rfl⟩⟩, ?_⟩
      intro k hk hp
      have hk0 : k = 0 := by omega
      subst hk0
      obtain ⟨-, hreach⟩ := hp
      apply hne
      exact hreach
    have heccVert : ∀ v : ℕ, v < 4 →
        Audit.A1845s3.eccVert (Audit.A1845s3.lollipopAdj 4 4) 4 v = 1 := by
      intro v hv
      unfold Audit.A1845s3.eccVert
      apply le_antisymm
      · apply Finset.sup_le
        intro u hu
        have hu4 : u < 4 := Finset.mem_range.mp hu
        by_cases hvu : v = u
        · rw [hvu, hg0 u]
          norm_num
        · rw [hg1 v u hv hu4 hvu]
      · by_cases hv0 : v = 0
        · subst hv0
          have hmem : (1 : ℕ) ∈ Finset.range 4 := by simp
          calc (1 : ℕ) =
                Audit.A1845s3.gdist (Audit.A1845s3.lollipopAdj 4 4) 4 0 1 :=
              (hg1 0 1 (by norm_num) (by norm_num) (by norm_num)).symm
            _ ≤ (Finset.range 4).sup
                (fun u => Audit.A1845s3.gdist
                  (Audit.A1845s3.lollipopAdj 4 4) 4 0 u) :=
              Finset.le_sup hmem
        · have hmem : (0 : ℕ) ∈ Finset.range 4 := by simp
          calc (1 : ℕ) =
                Audit.A1845s3.gdist (Audit.A1845s3.lollipopAdj 4 4) 4 v 0 :=
              (hg1 v 0 hv (by norm_num) hv0).symm
            _ ≤ (Finset.range 4).sup
                (fun u => Audit.A1845s3.gdist
                  (Audit.A1845s3.lollipopAdj 4 4) 4 v u) :=
              Finset.le_sup hmem
    have hecc : Audit.A1845s3.eccLollipop 4 4 = 1 := by
      unfold Audit.A1845s3.eccLollipop
      unfold Audit.A1845s3.avgEcc
      have hsum : (Finset.range 4).sum
          (fun v => ((Audit.A1845s3.eccVert
            (Audit.A1845s3.lollipopAdj 4 4) 4 v : ℚ))) = 4 := by
        have hcong : (Finset.range 4).sum
            (fun v => ((Audit.A1845s3.eccVert
              (Audit.A1845s3.lollipopAdj 4 4) 4 v : ℚ))) =
            (Finset.range 4).sum (fun _ => (1 : ℚ)) := by
          apply Finset.sum_congr rfl
          intro v hv
          have hv4 : v < 4 := Finset.mem_range.mp hv
          rw [heccVert v hv4]
          norm_num
        rw [hcong]
        simp
      rw [hsum]
      norm_num
    have homega : 4 ≤ Audit.A1845s3.omegaNat
        (Audit.A1845s3.lollipopAdj 4 4) 4 := by
      unfold Audit.A1845s3.omegaNat
      refine le_trans ?_ (Finset.le_sup (b := Finset.range 4) ?_)
      · simp
      · simp only [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.Subset.refl _, ?_⟩
        intro a ha b hb hab
        have ha4 : a < 4 := Finset.mem_range.mp ha
        have hb4 : b < 4 := Finset.mem_range.mp hb
        exact hadj a b ha4 hb4 hab
    have homegaQ : (4 : ℚ) ≤ Audit.A1845s3.omegaLollipop 4 4 := by
      unfold Audit.A1845s3.omegaLollipop
      exact_mod_cast homega
    intro hclaim
    have hspec := hclaim 4 4 (by norm_num) (by norm_num) (by norm_num)
    have hpath : Audit.A1845s3.eccPathInt
        (((4 : ℕ) : ℤ) - ((4 : ℕ) : ℤ) - 2) = 0 := by
      unfold Audit.A1845s3.eccPathInt
      rw [if_neg (by norm_num)]
    rw [hecc, hpath] at hspec
    norm_num at hspec
    linarith
  exact iff_of_false hnot1 hnot2

end Sub.S1845s3
