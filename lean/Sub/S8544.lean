import Audit.A1992

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8544

theorem solution : Audit.A1992.claim_1 := by
  intro n M h hm
  have sq : ∀ x : ZMod 2, x * x = x := by decide
  funext i
  have hd := congrArg (fun A : Matrix (Fin n) (Fin n) (ZMod 2) => A i i) hm
  simp only [Matrix.mul_apply, Matrix.zero_apply] at hd
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
  refine Eq.trans (Finset.sum_congr rfl ?_) hd
  intro j _
  rw [h j i, sq]

end Sub.S8544
