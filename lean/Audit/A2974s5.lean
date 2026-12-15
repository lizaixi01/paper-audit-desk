import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2974s5

def claim_1 : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
  ∀ (F : Finset (Finset (Fin m))),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ k : Fin m, ∃ A ∈ F, k ∈ A) →
  ∀ (i j : Fin m), j ≠ i →
  ∀ (c : ℝ), c ∈ Set.Ioc (0 : ℝ) 1 →
    let G : Finset (Finset (Fin m)) := F.image (fun A => A.erase i)
    let Gj : Finset (Finset (Fin m)) := G.filter (fun A => j ∈ A)
    let Gnj : Finset (Finset (Fin m)) := G.filter (fun A => j ∉ A)
    let Fj : Finset (Finset (Fin m)) := F.filter (fun A => j ∈ A)
    let x : ℕ := (F.filter (fun A => i ∉ A ∧ j ∈ A) ∩
      (F.filter (fun B => i ∈ B ∧ j ∈ B)).image (fun B => B.erase i)).card
    let y : ℕ := (F.filter (fun A => i ∉ A ∧ j ∉ A) ∩
      (F.filter (fun B => i ∈ B ∧ j ∉ B)).image (fun B => B.erase i)).card
    (Gj.card : ℝ) / (G.card : ℝ) = c → x = 0 → y = Gnj.card →
      (Fj.card : ℝ) / (F.card : ℝ) = 1 / (1 + 2 * (1 - c) / c)

end Audit.A2974s5
