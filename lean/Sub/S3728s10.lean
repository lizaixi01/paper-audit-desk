import Mathlib
import Audit.A3728
import Audit.A3728s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3728s10

open Audit.A3728 Audit.A3728s10

set_option maxHeartbeats 1000000 in
theorem solution : Audit.A3728.claim_10 ↔ Audit.A3728s10.claim_1 := by
  have ratio (m v : ℝ) :
      (if m = v^2 then some (1 : ℝ) else if v ≠ 0 then some (Real.sqrt (m / v^2)) else none) = some 1 ↔
      (if m = v^2 then (1 : ℝ) else if v^2 = 0 then 0 else Real.sqrt (m / v^2)) = 1 := by
    by_cases h : m = v ^ 2
    · simp [h]
    by_cases hv : v = 0
    · subst v
      simp [h] at *
    · simp [h, hv]
  have bridge {N d : ℕ} (p : FedWeights (Fin N)) (f : ClientVector d → ℝ) (w : ClientVector d) :
      fedBValue p (fun _ => gradient f w) = some 1 ↔
        localDissimilarity p.weight (fun _ => f) w = 1 := by
    have ef : fedObjective p.weight (fun _ => f) = f := by
      funext x
      exact fedExpectConst p (f x)
    unfold fedBValue localDissimilarity
    rw [ef, fedMeanConst]
    exact ratio (fedSquare p (fun _ => gradient f w)) ‖gradient f w‖
  constructor
  · intro h n d p F hp hs hu w
    obtain ⟨f,hf⟩ := hu
    have he : F = fun _ => f := funext hf
    rw [he]
    let a : FedWeights (Fin n) := ⟨p,hp,hs⟩
    exact (bridge a f w).mp (h n d a (gradient f w))
  · intro h n d p c
    let f : ClientVector d → ℝ := InnerProductSpace.toDual ℝ (ClientVector d) c
    have hg : HasGradientAt f c 0 := (InnerProductSpace.toDual ℝ (ClientVector d) c).hasFDerivAt
    have hx := (bridge p f 0).mpr (h n d p.weight (fun _ => f) p.nonnegative p.total ⟨f,fun _ => rfl⟩ 0)
    rw [hg.gradient] at hx
    exact hx

end Sub.S3728s10
