import Audit.A4301
import Audit.A4301s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5554

open Audit.A4301 Audit.A4301s2
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [inst : DecidableRel G.Adj]

theorem edgeLift (w : ℕ → ℕ → ℝ) :
    mEdge G w = ∑ e ∈ G.edgeFinset, w (mPolyEdgeDegrees G e).1 (mPolyEdgeDegrees G e).2 := by
  have H : inst = fun a b => Classical.propDecidable (G.Adj a b) := Subsingleton.elim _ _
  cases H
  unfold mEdge
  apply Finset.sum_congr rfl
  intro e _
  let p := Quot.out e
  have he : s(p.1,p.2) = e := Quot.out_eq e
  conv_lhs => rw [← he]
  rfl

theorem edgeFun (w : ℝ → ℝ → ℝ) :
    degreeIndexFun G w = mEdge G (fun i j => w i j) := by
  rw [edgeLift]
  unfold degreeIndexFun mPolyEdgeDegrees
  congr
  exact Subsingleton.elim _ _

theorem edgePoly : mPolyFun G = mPoly G := by
  funext x y
  rw [mPoly,edgeLift]
  unfold mPolyFun mPolyEdgeDegrees
  congr
  exact Subsingleton.elim _ _

theorem opX (n : ℤ) : mPolyDxInt n = signedOp eulerX mellinX n := by
  funext f
  unfold mPolyDxInt signedOp
  split <;> rfl

theorem opY (n : ℤ) : mPolyDyInt n = signedOp eulerY mellinY n := by
  funext f
  unfold mPolyDyInt signedOp
  split <;> rfl

theorem solSupport (t : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℝ) :
    ∃ b : (ℤ × ℤ) →₀ ℝ, b.support ⊆ t ∧ (∀ i ∈ t, b i = a i) := by
  let b := Finsupp.onFinset t (fun z => if z ∈ t then a z else 0)
    (fun i hi => by by_contra h; simp [h] at hi)
  refine ⟨b,?_,?_⟩
  · intro i hi
    by_contra n
    exact (Finsupp.mem_support_iff.mp hi) (by simp [b,n])
  · intro i hi
    simp [b,hi]

theorem sumLift (t : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℝ) (b : (ℤ × ℤ) →₀ ℝ)
    (h : b.support ⊆ t) (k : ∀ i ∈ t, b i = a i) (w : ℤ × ℤ → ℝ) :
    (∑ i ∈ b.support, b i * w i) = ∑ i ∈ t, a i * w i := by
  calc _ = ∑ i ∈ t, b i * w i :=
          Finset.sum_subset h fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi,zero_mul]
       _ = _ := Finset.sum_congr rfl fun i hi => by rw [k i hi]

theorem solution : Audit.A4301.claim_2 ↔ Audit.A4301s2.claim_1 := by
  constructor
  · intro h V _ G _ t a
    obtain ⟨b,u,v⟩ := solSupport t a
    have z := h V G b
    rw [edgeFun,edgePoly] at z
    unfold evalIntFinsupp applyIntOps at z
    simp only [opX,opY,mul_assoc,sumLift t a b u v] at z
    simpa only [mul_assoc] using z
  · intro h V _ _ G b
    rw [edgeFun,edgePoly]
    unfold evalIntFinsupp applyIntOps
    simp only [opX,opY]
    exact h G b.support b

end Sub.S5554
