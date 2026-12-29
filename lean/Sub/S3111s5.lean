import Mathlib
import Audit.A3111
import Audit.A3111s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3111s5

open Audit.A3111 Audit.A3111s5 Matrix
universe u
variable {m n : ℕ}

private def err {R : Type*} [CommRing R] (A B : Matrix (Fin m) (Fin n) R) : R :=
  (A * B.transpose).det - ∑ I : Picks n m, (columnMinor A I).det * (columnMinor B I).det

private theorem castErr {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A B : Matrix (Fin m) (Fin n) R) :
    f (err A B) = err (A.map f) (B.map f) := by
  unfold err
  rw [map_sub,RingHom.map_det,RingHom.mapMatrix_apply, Matrix.map_mul, map_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,RingHom.map_det,RingHom.map_det,RingHom.mapMatrix_apply,RingHom.mapMatrix_apply]
    rfl

private abbrev Var (m n : ℕ) := Bool × Fin m × Fin n

private noncomputable def generic (m n : ℕ) (a : Bool) :
    Matrix (Fin m) (Fin n) (MvPolynomial (Var m n) ℤ) :=
  Matrix.of fun i j => MvPolynomial.X (a,i,j)

private theorem universal (h : Audit.A3111.claim_5) (hle : m ≤ n) :
    err (generic m n false) (generic m n true) = 0 := by
  let ι : ℤ →+* ℝ := Int.castRingHom ℝ
  apply MvPolynomial.map_injective ι (by exact Int.cast_injective)
  apply MvPolynomial.funext
  intro x
  rw [map_zero,map_zero]
  change ((MvPolynomial.eval x).comp (MvPolynomial.map ι)) _ = _
  rw [castErr,err,sub_eq_zero]
  exact h n m hle _ _

theorem solution : Audit.A3111.claim_5 ↔ Audit.A3111s5.claim_1.{u} := by
  constructor
  · intro h R _ m n a A B
    let x : Var m n → R := fun v => if v.1 then B v.2.1 v.2.2 else A v.2.1 v.2.2
    let f := MvPolynomial.eval₂Hom (Int.castRingHom R) x
    have a1 : (generic m n false).map f = A := by
      ext i j
      simp [generic, f, MvPolynomial.eval₂Hom_X', x]
    have a2 : (generic m n true).map f = B := by
      ext i j
      simp [generic, f, MvPolynomial.eval₂Hom_X', x]
    have r := congrArg f (universal h a)
    rw [castErr,a1,a2,map_zero,err,sub_eq_zero] at r
    exact r
  · intro h n m a A B
    let e : ℝ ≃+* ULift.{u} ℝ := ULift.ringEquiv.symm
    have p : err (A.map e.toRingHom) (B.map e.toRingHom) = 0 := sub_eq_zero.mpr (h a _ _)
    rw [← castErr] at p
    have q : err A B = 0 := e.injective (p.trans (map_zero e.toRingHom).symm)
    exact sub_eq_zero.mp q

end Sub.S3111s5
