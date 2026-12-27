import Mathlib
import Audit.A3465
import Audit.A3465s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3465s3

open Audit.A3465 Audit.A3465s3

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem count_eq (X Y : Finset V) : edgeCount G X Y = pairEdges G X Y := by
  unfold edgeCount pairEdges
  apply congrArg Finset.card
  ext p
  simp

theorem density_eq (X Y : Finset V) : edgeDensity G X Y = pairDensity G X Y := by
  unfold edgeDensity pairDensity
  rw [count_eq]

theorem degree_eq (u : V) (Y : Finset V) : neighborCount G u Y = degIn G u Y := by
  unfold neighborCount degIn
  apply congrArg Finset.card
  ext y
  simp

theorem reg_eq (ε : ℝ) (U W : Finset V) :
    epsilonRegular G ε U W ↔ isEpsRegular G ε U W := by
  simp only [epsilonRegular, isEpsRegular, density_eq]
  constructor
  · rintro ⟨he, hu, hw, h⟩
    exact ⟨he, hu, hw, fun X hx Y hy => h X Y hx hy⟩
  · rintro ⟨he, hu, hw, h⟩
    exact ⟨he, hu, hw, fun X Y hx hy => h X hx Y hy⟩

theorem solution : Audit.A3465.claim_3 ↔ Audit.A3465s3.claim_1 := by
  classical
  constructor
  · intro h V f d G a ε U W Y
    simp only [reg_eq, density_eq, degree_eq]
    exact h V G ε U W Y
  · intro h V f d G ε U W Y
    simpa only [reg_eq, density_eq, degree_eq] using h V G ε U W Y

end Sub.S3465s3
