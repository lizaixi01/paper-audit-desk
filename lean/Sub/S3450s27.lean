import Mathlib
import Audit.A3450
import Audit.A3450s27

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3450s27

open Audit.A3450 Finset

private theorem mean {α : Type} (T : Finset α) (f : α → ℝ) :
    Audit.A3450s27.avg T f = avg T f := by
  unfold Audit.A3450s27.avg avg
  rw [div_eq_mul_inv, mul_comm]

private theorem prodIdx {k : ℕ} (a b : Fin k) :
    (univ.filter fun i : Fin k => i ≠ a ∧ i ≠ b) = (univ.erase a).erase b := by
  ext i
  simp [and_comm]

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}

private theorem weights (S : Finset (Fin (n + 2) → X)) (m μ : Fin (n + 2) → X → ℝ)
    (he : ∀ i : Fin (n + 2), i ≠ 0 → i ≠ (Fin.last (n+1)) → μ i = m i) (x y : X) :
    W_fn S (by omega) μ x y = Audit.A3450s27.Wval S 0 (Fin.last (n+1)) m x y := by
  unfold W_fn Audit.A3450s27.Wval
  rw [mean, prodIdx]
  unfold avg
  congr 1
  apply sum_congr rfl
  intro s _
  apply prod_congr rfl
  intro i hi
  rw [he i (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1]

private theorem convolution (S : Finset (Fin (n + 2) → X)) (m μ : Fin (n + 2) → X → ℝ)
    (he : ∀ i : Fin (n + 2), i ≠ 0 → i ≠ (Fin.last (n+1)) → μ i = m i) (v : X → ℝ) (x : X) :
    conv S (0 : Fin (n + 2)) (fun i => if i = (Fin.last (n+1)) then v else μ i) x =
      Audit.A3450s27.conv S 0 (fun i z => if i = (Fin.last (n+1)) then v z else m i z) x := by
  unfold conv Audit.A3450s27.conv
  rw [mean, filter_ne']
  unfold avg
  congr 1
  apply sum_congr rfl
  intro s _
  apply prod_congr rfl
  intro i hi
  by_cases h : i = (Fin.last (n+1))
  · simp [h]
  · simp only [if_neg h, he i (mem_erase.mp hi).1 h]

private theorem expected (S : Finset (Fin (n + 2) → X)) (m μ : Fin (n + 2) → X → ℝ)
    (he : ∀ i : Fin (n + 2), i ≠ 0 → i ≠ (Fin.last (n+1)) → μ i = m i) (p : ℝ) (x : X) :
    binomExpect p (fun U : Finset X =>
      conv S 0 (fun i => if i = (Fin.last (n+1)) then assocMeas p U else μ i) x -
      cappedConv S 0 (fun i => if i = (Fin.last (n+1)) then assocMeas p U else μ i) x) =
    Audit.A3450s27.bernExpect p (fun U : Finset X =>
      let hU := fun (i : Fin (n + 2)) z => if i = (Fin.last (n+1)) then Audit.A3450s27.assocMeasure p U z else m i z
      Audit.A3450s27.conv S 0 hU x - Audit.A3450s27.capConv S 0 hU x) := by
  unfold binomExpect Audit.A3450s27.bernExpect
  apply sum_congr rfl
  intro U _
  unfold cappedConv Audit.A3450s27.capConv
  simp only [convolution S m μ he]
  rfl

theorem solution : Audit.A3450.claim_27 ↔ Audit.A3450s27.claim_1 := by
  constructor
  · intro h X _ _ n S hS hs p α hp hp' ha ha' m hm hw hc x
    obtain ⟨σ,hσ,hs⟩ := hs
    let μ : Fin (n+2) → X → ℝ := fun i =>
      if i = 0 ∨ i = Fin.last (n+1) then 0 else m i
    have he : ∀ i, i ≠ 0 → i ≠ Fin.last (n+1) → μ i = m i :=
      fun i h1 h2 => if_neg (not_or.mpr ⟨h1,h2⟩)
    rw [← expected S m μ he]
    refine h X (n+2) (by omega) S hS σ hσ hs p α hp hp' ha ha' μ ?_ ?_ ?_ x
    · intro i z
      by_cases hi : i = 0 ∨ i = Fin.last (n+1)
      · simp [μ,hi]
      · rw [he i (not_or.mp hi).1 (not_or.mp hi).2]
        exact hm i z (not_or.mp hi).1 (not_or.mp hi).2
    · intro u v
      rw [weights S m μ he]
      exact hw u v
    · intro u
      exact (convolution S m μ he (fun _ => 1) u).le.trans (hc u)
  · intro h X _ _ k hk S hS σ hσ hs p α hp hp' ha ha' μ hm hw hc x
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have he : ∀ i, i ≠ 0 → i ≠ Fin.last (n+1) → μ i = μ i := fun _ _ _ => rfl
    apply (expected S μ μ he p x).le.trans
    refine h X n S hS ⟨σ,hσ,hs⟩ p α hp hp' ha ha' μ (fun i z _ _ => hm i z) ?_ ?_ x
    · intro u v
      rw [← weights S μ μ he]
      exact hw u v
    · intro u
      exact (convolution S μ μ he (fun _ => 1) u).symm.le.trans (hc u)

end Sub.S3450s27
