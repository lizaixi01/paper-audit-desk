import Audit.A10903
import Audit.A10903s12
import Mathlib.Data.Fin.Tuple.Sort

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11220

open Audit.A10903 Matrix Real
open scoped BigOperators Matrix
variable {m n r : ℕ}

noncomputable def relabel12 (e : Equiv.Perm (Fin r)) (U : RMat m r) : RMat m r :=
  Matrix.of fun i j => U i (e j)

theorem gram12 (e : Equiv.Perm (Fin r)) (U : RMat m r) (hu : frame U) :
    frame (relabel12 e U) := by
  unfold frame at hu ⊢
  ext i j
  have q := congrArg (fun B : RMat r r => B (e i) (e j)) hu
  simpa [relabel12,Matrix.mul_apply,Matrix.one_apply] using q

theorem outer12 (e : Equiv.Perm (Fin r)) (U : RMat m r) :
    relabel12 e U * (relabel12 e U)ᵀ = U * Uᵀ := by
  ext i j
  simpa only [relabel12,Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply] using
    (Equiv.sum_comp e (fun k => U i k * U j k))

theorem prod12 (e : Equiv.Perm (Fin r)) (U : RMat m r) (s : GridV r) (V : RMat n r) :
    makeM (relabel12 e U) (s ∘ e) (relabel12 e V) = makeM U s V := by
  ext i j
  rw [makeM,makeM,Matrix.mul_apply,Matrix.mul_apply]
  simpa only [Matrix.mul_diagonal,Function.comp_apply,
    Matrix.transpose_apply,relabel12,Matrix.of_apply] using
    (Equiv.sum_comp e (fun k => (U i k * s k) * V j k))

theorem solution : Audit.A10903.claim_12 ↔ Audit.A10903s12.claim_1 := by
  constructor
  · intro H m n r hr rn nm U X V Y s S b hu hx hv hy hb hs
    let e := Tuple.sortDesc s
    have fac : sourceFactors (relabel12 e U) (s ∘ e) (relabel12 e V) :=
      ⟨⟨⟨hr.trans_le rn,nm⟩,hr,rn⟩,gram12 e U hu,gram12 e V hv,
        Tuple.antitone_sortDesc s,fun j => hb.trans_le (hs (e j))⟩
    have ans := H m n r _ X _ Y _ S b fac hx hy hb (fun j => hs (e j))
    dsimp only [dProj] at ans
    rw [prod12,outer12,outer12] at ans
    exact ans
  · intro H m n r U X V Y s S b fac hx hy hb hs
    obtain ⟨⟨⟨_,nm⟩,hr,rn⟩,hu,hv,_,_⟩ := fac
    exact H m n r hr rn nm U X V Y s S b hu hx hv hy hb hs

end Sub.S11220
