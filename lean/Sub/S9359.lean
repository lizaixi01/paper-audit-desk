import Mathlib
import Audit.A7572

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9359

open Audit.A7572

theorem prove_claim_14 : Audit.A7572.claim_14 := by
  intro n m l hl A b c r best hrank
  obtain ⟨hr, _, hbest⟩ := hrank
  have hsol_mono : ∀ {F G : Finset (Fin m)}, F ⊆ G →
      solutions A b G ⊆ solutions A b F := by
    intro F G hFG z hz i hi
    exact hz i (hFG hi)
  have hviol_empty_of_best_empty : ∀ {G : Finset (Fin m)},
      best G = ∅ → violators A b best G = ∅ := by
    intro G hG
    unfold violators
    rw [hG]
    simp
  constructor
  · intro G
    rw [Finset.disjoint_left]
    intro i hiG hiV
    obtain ⟨x, hxbest, hxviol⟩ := by
      simpa [violators] using hiV
    rcases hbest G with ⟨_, hsub, _⟩ | ⟨hempty, _⟩
    · have hx := hsub hxbest i hiG
      linarith
    · rw [hempty] at hxbest
      exact Finset.notMem_empty x hxbest
  · intro F G hFG hdisj
    rcases hbest F with ⟨hcardF, hsubF, hinitF⟩ | ⟨hemptyF, hnotexF⟩
    · -- best F is contained in solutions G, using disjointness
      have hbestF_solG : (best F : Set (ZPoint n)) ⊆ solutions A b G := by
        intro x hx i hiG
        by_contra hcon
        push_neg at hcon
        have hiV : i ∈ violators A b best F := by
          simp only [violators, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨x, hx, hcon⟩
        exact Finset.disjoint_left.mp hdisj hiG hiV
      rcases hbest G with ⟨hcardG, hsubG, hinitG⟩ | ⟨hemptyG, hnotexG⟩
      · have hsub_best : best G ⊆ best F := by
          intro y hyG
          by_contra hyF
          have hy_solF : y ∈ solutions A b F :=
            hsol_mono hFG (hsubG hyG)
          have hFGsub : best F ⊆ best G := by
            intro x hxF
            by_contra hxG
            have hrxy : r x y := hinitF x hxF y hy_solF hyF
            have hryx : r y x := hinitG y hyG x (hbestF_solG hxF) hxG
            haveI := hr
            have hxy : x = y := Std.Antisymm.antisymm x y hrxy hryx
            exact hyF (hxy ▸ hxF)
          have heq : best F = best G :=
            Finset.eq_of_subset_of_card_le hFGsub (by omega)
          exact hyF (heq ▸ hyG)
        have heq : best G = best F :=
          Finset.eq_of_subset_of_card_le hsub_best (by omega)
        unfold violators
        rw [heq]
      · exfalso
        apply hnotexG
        refine ⟨best F, ?_, hbestF_solG⟩
        rw [hcardF]
        omega
    · have hviolF : violators A b best F = ∅ :=
        hviol_empty_of_best_empty hemptyF
      rcases hbest G with ⟨hcardG, hsubG, _⟩ | ⟨hemptyG, _⟩
      · exfalso
        apply hnotexF
        refine ⟨best G, ?_, ?_⟩
        · rw [hcardG]
          omega
        · exact fun z hz => hsol_mono hFG (hsubG hz)
      · rw [hviol_empty_of_best_empty hemptyG, hviolF]

end Sub.S9359
