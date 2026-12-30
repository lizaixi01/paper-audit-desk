import Mathlib
import Audit.A10265
import Audit.A10265s70

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s70

open Audit.A10265 Audit.A10265s70 Filter Matrix Finset

private theorem layer1 {N : ℕ} (g : ℝ) (W : ℕ → Design N N) (φ : ℝ → ℝ) (v : Col N) :
    layerActivity g W φ v 1 = v := by
  rw [layerActivity]
  rfl

private theorem update {N : ℕ} (g : ℝ) (W : ℕ → Design N N) (φ : ℝ → ℝ) (v : Col N) (l : ℕ)
    (hl : 1 ≤ l) : layerActivity g W φ v (l+1) = neuron (W l) g φ (layerActivity g W φ v l) := by
  cases l with
  | zero => omega
  | succ k =>
    rw [layerActivity, layerActivity]
    funext i
    simp only [neuron,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,
      Function.comp_apply,mul_sum,mul_assoc]

private theorem pop_eq {n : ℕ} (x : Col n) : pop x = (1 / (n : ℝ)) * (∑ i, (x i)^2) := by
  unfold pop mag
  ring

private theorem realize {n : ℕ} (hn : 0 < n) (v : Col n) :
    ∃ ψ : ℝ → ℝ, (∃ a b : ℝ, Tendsto ψ atTop (nhds a) ∧ Tendsto ψ atBot (nhds b)) ∧
      (∀ t, ψ (-t) = -ψ t) ∧ ψ ∘ v = v := by
  obtain ⟨j,_,h⟩ := exists_max_image Finset.univ (fun i => |v i|) ⟨⟨0,hn⟩,mem_univ _⟩
  let R := |v j|
  let ψ : ℝ → ℝ := fun t => if |t| ≤ R then t else 0
  refine ⟨ψ,⟨0,0,?_,?_⟩,?_,?_⟩
  · apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (nhds 0)).congr'
    filter_upwards [eventually_ge_atTop (R+1)] with x hx
    simp [ψ,show ¬ |x| ≤ R by linarith [le_abs_self x]]
  · apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atBot (nhds 0)).congr'
    filter_upwards [eventually_le_atBot (-R-1)] with x hx
    simp [ψ,show ¬ |x| ≤ R by linarith [neg_le_abs x]]
  · intro t
    simp only [ψ,abs_neg]
    split <;> simp
  · funext i
    exact if_pos (h i (mem_univ _))

theorem solution : Audit.A10265.claim_70 ↔ Audit.A10265s70.claim_1 := by
  constructor
  · intro h N hn g φ _ _ x W hw
    dsimp only
    intro l hl
    refine ⟨rfl,?_⟩
    have ho : ort (W l) := ⟨hw l hl,mul_eq_one_comm.mp (hw l hl)⟩
    have hh := h N (W l) g φ (layerActivity g W φ x l) hn ho
    rw [update _ _ _ _ _ hl,← pop_eq,hh]
    ring
  · intro h n W g φ x hn ho
    obtain ⟨ψ,hlim,hodd,he⟩ := realize hn (φ ∘ x)
    have w := (h n hn g ψ hlim hodd (φ ∘ x) (fun _ => W) (fun _ _ => ho.1) 1 le_rfl).2
    rw [update _ _ _ _ 1 le_rfl,layer1,←pop_eq] at w
    have same : neuron W g ψ (φ ∘ x) = neuron W g φ x := by unfold neuron; rw [he]
    rw [same] at w
    have eq (i : Fin n) : ψ ((φ ∘ x) i) = φ (x i) := congrFun he i
    simp only [eq] at w
    rw [w]
    ring

end Sub.S10265s70
