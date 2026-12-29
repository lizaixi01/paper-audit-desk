import Mathlib
import Audit.A2929
import Audit.A2929s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2929s1

open Finset Audit.A2929s1
universe u

private def lineBound : Prop :=
  ∀ (g : ℝ → ℝ) (C b : ℝ), ConvexOn ℝ Set.univ g → (∀ t, 0 ≤ g t) →
    g 0 ≤ C → 0 ≤ b → b ≤ 1 → g (1-b) ≤ g 1 + C*b

private theorem fromFirst (h : Audit.A2929.claim_1.{u}) : lineBound := by
  intro g C b hc hn he hb hb'
  let L := ULift.{u} ℝ
  let U : L →ₗ[ℝ] ℝ := ULift.moduleEquiv.toLinearMap
  let loss : ℕ → L → ℝ := fun i => if i = 0 then g ∘ U else g ∘ (-U)
  let w : ℕ → ℝ := fun i => if i = 0 then b else 0
  have cv : ∀ i, ConvexOn ℝ Set.univ (loss i) := by
    intro i
    unfold loss
    split
    · exact hc.comp_linearMap U
    · exact hc.comp_linearMap (-U)
  have nonneg : ∀ i x, 0 ≤ loss i x := by
    intro i x
    unfold loss
    split <;> exact hn _
  have wle : ∀ i, 0 ≤ w i ∧ w i ≤ 1 := by
    intro i
    unfold w
    split <;> simp [hb,hb']
  have expert : ∀ i, loss i 0 ≤ C := by
    intro i
    unfold loss
    split <;> simpa using he
  have hmin : ∀ x, (∑ i ∈ range 2, loss i 0) ≤ (∑ i ∈ range 2, loss i x) := by
    intro x
    have v := hc.2 (Set.mem_univ (U x)) (Set.mem_univ (-(U x)))
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    rw [smul_neg,add_neg_cancel] at v
    norm_num [loss,sum_range_succ] 
    simp only [smul_eq_mul] at v
    linarith
  have eqn := h L 2 (by decide) loss cv nonneg C 0 (fun _ => (⟨1⟩ : L)) w wle
    expert 0 hmin
  have up : U (⟨1⟩ : L) = 1 := rfl
  norm_num [loss,w,sum_range_succ,up] at eqn
  linarith

private theorem fromSecond (h : Audit.A2929s1.claim_1) : lineBound := by
  intro g C b hc hn he hb hb'
  have eqn := h ℝ Set.univ (fun _ => g) (fun _ => b) 0 (fun _ => 1) 1 C
    (by decide) (fun _ _ => ⟨hb,hb'⟩) (fun _ _ => hn) (fun _ _ => hc)
    (fun _ _ => he) (fun _ _ => Set.mem_univ _)
  norm_num [daggerPolicy,averageRegret,betaBar] at eqn
  linarith

private theorem points (h : lineBound) {P : Type*} [AddCommGroup P] [Module ℝ P]
    (loss : P → ℝ) (x y : P) (C b : ℝ) (hc : ConvexOn ℝ Set.univ loss)
    (hn : ∀ q, 0 ≤ loss q) (he : loss x ≤ C) (hw : 0 ≤ b ∧ b ≤ 1) :
    loss (b • x + (1-b) • y) ≤ loss y + C*b := by
  let L : ℝ →ᵃ[ℝ] P := AffineMap.lineMap x y
  have v := h (loss ∘ L) C b (hc.comp_affineMap L) (fun _ => hn _)
    (by simpa [L]) hw.1 hw.2
  simpa [L,AffineMap.lineMap_apply_module] using v

private theorem avg {I : Type*} (s : Finset I) (a d b : I → ℝ) (C z m : ℝ)
    (hm : 0 ≤ m) (h : ∀ i ∈ s, a i ≤ d i + C * b i) :
    m * (∑ i ∈ s, a i) - z ≤ m * (∑ i ∈ s, d i) - z + C * (m * ∑ i ∈ s, b i) := by
  have v := mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) hm
  rw [sum_add_distrib, ← Finset.mul_sum] at v
  linarith

theorem solution : Audit.A2929.claim_1 ↔ Audit.A2929s1.claim_1 := by
  constructor
  · intro h P _ _ S loss β e p N C hN hw hn hc he _
    unfold averageRegret betaBar daggerPolicy
    apply avg _ _ _ _ _ _ _ (by positivity)
    intro i hi
    have hv := (mem_Icc.mp hi).1
    exact points (fromFirst h) _ _ _ _ _ (hc i hv) (hn i hv) (he i hv) (hw i hv)
  · intro h P _ _ N hN loss hc hn C e p β hw he m _ ps g B
    unfold ps g B
    apply avg _ _ _ _ _ _ _ (by positivity)
    intro i _
    exact points (fromSecond h) _ _ _ _ _ (hc i) (hn i) (he i) (hw i)

end Sub.S2929s1
