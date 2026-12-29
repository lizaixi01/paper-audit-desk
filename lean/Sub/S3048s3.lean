import Mathlib
import Audit.A3048
import Audit.A3048s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3048s3

open scoped ComplexOrder
open Audit.A3048 Audit.A3048s3

private theorem factor {n : ℕ} {B : Type} (idx : Fin n → Fin n → B)
    (a : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j x y, idx i j = idx x y → a i j = a x y) :
    ∃ t : B → ℂ, ∀ i j, a i j = t (idx i j) := by
  classical
  have pick (b : B) : ∃ z : ℂ, ∀ i j, idx i j = b → a i j = z := by
    by_cases e : ∃ i j, idx i j = b
    · obtain ⟨i,j,rfl⟩ := e
      exact ⟨a i j,fun x y eq => h x y i j eq⟩
    · exact ⟨0,fun i j eq => (e ⟨i,j,eq⟩).elim⟩
  choose t ht using pick
  exact ⟨t,fun i j => ht _ i j rfl⟩

private theorem toe {n : ℕ} (a : Matrix (Fin n) (Fin n) ℂ) :
    IsToeplitz a ↔ IsToeplitzMatrix a := by
  constructor
  · intro h
    exact factor (fun i j => (j.val : ℤ) - i.val) a (fun i j x y e => h i j x y (by omega))
  · rintro ⟨t,e⟩ i j x y h
    rw [e,e,show (j.val : ℤ)-i.val = (y.val : ℤ)-x.val by omega]

private theorem circ {m : ℕ} (C : Matrix (Fin m) (Fin m) ℂ) :
    IsCirculant C ↔ IsCirculantMatrix C := by
  constructor
  · intro h
    obtain ⟨t,e⟩ := factor (fun i j => (((i.val : ℤ)-j.val : ℤ) : ZMod m)) C h
    refine ⟨fun k => t ((-k : ℤ) : ZMod m),?_,?_⟩
    · intro k
      simp [ZMod.natCast_self]
    · intro i j
      simpa only [neg_sub] using e i j
  · rintro ⟨t,p,e⟩ i j x y h
    have hp : Function.Periodic t (m : ℤ) := p
    obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp h)
    have key : (j.val : ℤ)-i.val = ((y.val : ℤ)-x.val) + z • (m : ℤ) := by
      rw [zsmul_eq_mul,Int.cast_id,mul_comm]
      omega
    rw [e,e,key,hp.zsmul]

theorem solution : Audit.A3048.claim_3 ↔ Audit.A3048s3.claim_1 := by
  constructor
  · intro h n m hn hm T p
    obtain ⟨C,q,a⟩ := (h n m hn hm).1 T ((toe T).mpr p)
    exact ⟨C,(circ C).mp q,a.symm⟩
  · intro h n m hn hm
    refine ⟨?_,?_,?_⟩
    · intro T p
      obtain ⟨C,q,a⟩ := h n m hn hm T ((toe T).mp p)
      exact ⟨C,(circ C).mpr q,a.symm⟩
    · intro C p i j x y e
      apply p
      simp only [Fin.coe_castLE,e]
    · intro k X _ hx
      exact hx.submatrix _

end Sub.S3048s3
