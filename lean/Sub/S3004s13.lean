import Mathlib
import Audit.A3004
import Audit.A3004s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3004s13

open Audit.A3004 Audit.A3004s13

private abbrev All := (k : ℕ) → ℕ → (Fin k → ℕ) → ℤ
private abbrev Pos := (k : ℕ) → 1 ≤ k → ℕ → (Fin k → ℕ) → ℤ

private def cut (x : All) : Pos := fun k _ => x k
private def extend (x : Pos) : All := fun k => if h : 1 ≤ k then x k h else fun _ _ => 0

private theorem back (x : Pos) : cut (extend x) = x := by
  funext k hk
  simp only [cut,extend,dif_pos hk]

private theorem domain {k n : ℕ} {a : Fin k → ℕ} :
    InMagogBar k n a ↔ inMagogDomain k n a := by
  constructor
  · rintro ⟨p,q,r,t⟩
    exact ⟨p,q,r,fun i hi => t ⟨i,Nat.lt_of_succ_lt hi⟩ hi⟩
  · rintro ⟨p,q,r,t⟩
    exact ⟨p,q,r,fun i hi => t i.val hi⟩

private theorem rules (x : All) :
    MagogRecSystem (cut x) ↔ satisfiesXConditions x := by
  constructor
  · rintro ⟨r,z,u,v,e,b⟩
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro k n a hk kn ha mon pos
      exact r k hk n a kn (ha hk) pos (fun i hi => mon i.val hi)
    · intro k n a m i hi eq
      exact z k m.1 n a (domain.mpr m) ⟨⟨i,Nat.lt_of_succ_lt hi⟩,hi,eq⟩
    · intro k n a hk m
      exact u k hk n a (domain.mpr m)
    · intro k n a hk m
      exact v k hk n a (domain.mpr m)
    · intro k a hk m
      exact e k hk a (domain.mpr m)
    · intro a m
      simpa only [cut,show (⟨0,Nat.one_pos⟩ : Fin 1) = 0 from rfl,eq_comm] using b a (domain.mpr m)
  · rintro ⟨r,z,u,v,e,b⟩
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro k hk n a kn ha pos mon
      exact r k n a hk kn (fun _ => ha)
        (fun i hi => mon ⟨i,Nat.lt_of_succ_lt hi⟩ hi) pos
    · rintro k hk n a m ⟨i,hi,eq⟩
      exact z k n a (domain.mp m) i.val hi eq
    · intro k hk n a m
      exact u k n a hk (domain.mp m)
    · intro k hk n a m
      exact v k n a hk (domain.mp m)
    · intro k hk a m
      exact e k a hk (domain.mp m)
    · intro a m
      simpa only [cut,show (⟨0,Nat.one_pos⟩ : Fin 1) = 0 from rfl,eq_comm] using b a (domain.mp m)

theorem solution : Audit.A3004.claim_13 ↔ Audit.A3004s13.claim_1 := by
  constructor
  · rintro ⟨x,h,u⟩
    refine ⟨extend x,(rules _).mp (by rw [back];exact h),?_⟩
    intro y hy k n a m
    have p := u (cut y) ((rules y).mpr hy) k m.1 n a (domain.mpr m)
    simpa only [cut,extend,dif_pos m.1] using p
  · rintro ⟨x,h,u⟩
    refine ⟨cut x,(rules x).mpr h,?_⟩
    intro y hy k hk n a m
    have p := u (extend y) ((rules _).mp (by rw [back];exact hy)) k n a (domain.mp m)
    simpa only [cut,extend,dif_pos hk] using p

end Sub.S3004s13
