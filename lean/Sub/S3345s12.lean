import Mathlib
import Audit.A3345
import Audit.A3345s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3345s12

open Audit.A3345 Audit.A3345s12

theorem solution : Audit.A3345.claim_12 ↔ Audit.A3345s12.claim_1 := by
  have key (n : ℕ) : Nat.card (jacSquareReps n) = fourSquareCount n := by
    let S := Finset.univ.filter (fun v : Fin 4 → Fin (2*n+1) =>
      (∑ i : Fin 4, (shiftedInt n (v i)) ^ 2) = (n : ℤ))
    let f : (↥S) → jacSquareReps n := fun v =>
      ⟨fun i => shiftedInt n (v.val i), (Finset.mem_filter.mp v.property).2⟩
    have inj : Function.Injective f := by
      intro x y h
      apply Subtype.ext
      funext i
      have e : shiftedInt n (x.val i) = shiftedInt n (y.val i) :=
        congrArg (fun z : jacSquareReps n => z.val i) h
      apply Fin.ext
      unfold shiftedInt at e
      omega
    have sur : Function.Surjective f := by
      intro x
      have hb (i : Fin 4) : -(n : ℤ) ≤ x.val i ∧ x.val i ≤ (n : ℤ) := by
        have hi : x.val i ^ 2 ≤ (n : ℤ) := calc
          _ ≤ ∑ j, x.val j ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (x.val j)) (Finset.mem_univ i)
          _ = _ := x.property
        have hp : (x.val i).natAbs ^ 2 ≤ n := by
          exact_mod_cast (by simpa only [Int.natAbs_sq] using hi :
            ((x.val i).natAbs : ℤ) ^ 2 ≤ (n : ℤ))
        have := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hp
        omega
      let v : Fin 4 → Fin (2*n+1) :=
        fun i => ⟨(x.val i + n).toNat, by have := hb i; omega⟩
      have e (i : Fin 4) : shiftedInt n (v i) = x.val i := by
        have := hb i
        simp only [shiftedInt, v]
        omega
      have hv : v ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [e]
        exact x.property
      exact ⟨⟨v,hv⟩, Subtype.ext (funext e)⟩
    calc
      _ = Nat.card (↥S) := Nat.card_congr (Equiv.ofBijective f ⟨inj, sur⟩).symm
      _ = _ := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]; rfl
  unfold Audit.A3345.claim_12 Audit.A3345s12.claim_1
  simp only [key]

end Sub.S3345s12
