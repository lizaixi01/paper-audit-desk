import Mathlib
import Audit.A3521
import Audit.A3521s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3521s10

open Audit.A3521 Audit.A3521s10

lemma transport (n : ℕ) (x y z : binaryVec n) (a b c : Fin n → Bool)
    (ha : ∀ i, (a i).toNat = (x i).val)
    (hb : ∀ i, (b i).toNat = (y i).val)
    (hc : ∀ i, (c i).toNat = (z i).val) :
    (Tbool a b c ≠ 0 ↔ ∀ i, (a i).toNat + (b i).toNat + (c i).toNat ≠ 2) ↔
    (T n x y z ≠ 0 ↔ ¬ ∃ i, (x i).val + (y i).val + (z i).val = 2) := by
  have commute : Tbool a b c = T n x y z := by
    unfold Tbool T
    apply Finset.prod_congr rfl
    intro i _
    rw [ha, hb, hc]
    ring
  simp only [commute, not_exists, ne_eq, ha, hb, hc]

theorem solution : Audit.A3521.claim_10 ↔ Audit.A3521s10.claim_1 := by
  constructor
  · intro H n x y z
    let toB (f : binaryVec n) : Fin n → Bool := fun i => decide ((f i).val = 1)
    have ok (f : binaryVec n) (i : Fin n) : (toB f i).toNat = (f i).val := by
      have h := (f i).isLt
      by_cases t : (f i).val = 1
      · simp [toB, t]
      · have s : (f i).val = 0 := by omega
        simp [toB, s]
    exact (transport n x y z _ _ _ (ok x) (ok y) (ok z)).mp (H n _ _ _)
  · intro H n a b c
    let toF (f : Fin n → Bool) : binaryVec n :=
      fun i => ⟨(f i).toNat, by cases f i <;> decide⟩
    exact (transport n (toF a) (toF b) (toF c) a b c (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl)).mpr (H n _ _ _)

end Sub.S3521s10
