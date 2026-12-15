import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2974s3

def claim_1 : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
    ∀ (F : Finset (Finset (Fin m))),
      Finset.biUnion F id = Finset.univ →
      (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
      ∀ (i j : Fin m), j ≠ i →
        let G := F.image (fun A => A.erase i)
        let Gj := G.filter (fun A => j ∈ A)
        let Gnotj := G.filter (fun A => j ∉ A)
        let Fj := F.filter (fun A => j ∈ A)
        let x := ((F.filter (fun A => i ∉ A ∧ j ∈ A)) ∩
          (F.filter (fun B => i ∈ B ∧ j ∈ B)).image (fun B => B.erase i)).card
        let y := ((F.filter (fun A => i ∉ A ∧ j ∉ A)) ∩
          (F.filter (fun B => i ∈ B ∧ j ∉ B)).image (fun B => B.erase i)).card
        (0 ≤ x ∧ x ≤ Gj.card) ∧ (0 ≤ y ∧ y ≤ Gnotj.card) ∧
        (Fj.card : ℝ) / (F.card : ℝ) =
          ((Gj.card : ℝ) + (x : ℝ)) /
            ((Gj.card : ℝ) + (Gnotj.card : ℝ) + (x : ℝ) + (y : ℝ))

end Audit.A2974s3
