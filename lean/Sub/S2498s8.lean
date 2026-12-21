import Mathlib
import Audit.A2498
import Audit.A2498s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2498s8

theorem solution : Audit.A2498.claim_8 ↔ Audit.A2498s8.claim_1 := by
  unfold Audit.A2498.claim_8 Audit.A2498s8.claim_1
  refine forall_congr' fun F => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun n => forall_congr' fun a => forall_congr' fun b => ?_
  have h1 : Audit.A2498.vecCovers b a ↔ Audit.A2498s8.vecSupport b ⊆ Audit.A2498s8.vecSupport a := by
    unfold Audit.A2498.vecCovers Audit.A2498s8.vecSupport
    simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  have hinter : ∀ u v : Fin n → F, Audit.A2498.vecInter u v = Audit.A2498s8.vecInter u v := by
    intro u v
    unfold Audit.A2498.vecInter Audit.A2498s8.vecInter
    funext i
    by_cases h : u i = v i ∧ u i ≠ 0
    · simp only [if_pos h]
    · simp only [if_neg h]
  have hwt : ∀ v : Fin n → F, Audit.A2498.vecWt v = Audit.A2498s8.hammingWt v := by
    intro v
    unfold Audit.A2498.vecWt Audit.A2498s8.hammingWt Audit.A2498s8.vecSupport
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hsum_vec : ∀ (d1 d2 : DecidablePred (fun c : F => c ≠ 0)) (g : F → (Fin n → F)),
      (∑ c ∈ @Finset.filter F (fun c => c ≠ 0) d1 Finset.univ, g c) =
      ∑ c ∈ @Finset.filter F (fun c => c ≠ 0) d2 Finset.univ, g c := by
    intro d1 d2 g
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hsum_nat : ∀ (d1 d2 : DecidablePred (fun c : F => c ≠ 0)) (g : F → ℕ),
      (∑ c ∈ @Finset.filter F (fun c => c ≠ 0) d1 Finset.univ, g c) =
      ∑ c ∈ @Finset.filter F (fun c => c ≠ 0) d2 Finset.univ, g c := by
    intro d1 d2 g
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 : ∀ (d1 d2 : DecidablePred (fun c : F => c ≠ 0)),
      ((∑ c ∈ @Finset.filter F (fun c => c ≠ 0) d1 Finset.univ,
          Audit.A2498.vecInter (c • a) b) = b) ↔
      ((∑ c ∈ @Finset.filter F (fun c => c ≠ 0) d2 Finset.univ,
          Audit.A2498s8.vecInter (c • a) b) = b) := by
    intro d1 d2
    simp only [hinter]
    exact ⟨fun h => (hsum_vec d2 d1 _).trans h, fun h => (hsum_vec d1 d2 _).trans h⟩
  have h3 : ∀ (d1 d2 : DecidablePred (fun c : F => c ≠ 0)),
      ((∑ c ∈ @Finset.filter F (fun c => c ≠ 0) d1 Finset.univ,
          Audit.A2498.vecWt (Audit.A2498.vecInter (c • a) b)) = Audit.A2498.vecWt b) ↔
      ((∑ c ∈ @Finset.filter F (fun c => c ≠ 0) d2 Finset.univ,
          Audit.A2498s8.hammingWt (Audit.A2498s8.vecInter (c • a) b)) = Audit.A2498s8.hammingWt b) := by
    intro d1 d2
    simp only [hwt, hinter]
    exact ⟨fun h => (hsum_nat d2 d1 _).trans h, fun h => (hsum_nat d1 d2 _).trans h⟩
  refine and_congr (iff_congr h1 ?_) (iff_congr ?_ ?_)
  · exact h2 _ _
  · exact h2 _ _
  · exact h3 _ _

end Sub.S2498s8
