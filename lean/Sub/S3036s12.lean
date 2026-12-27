import Mathlib
import Audit.A3036
import Audit.A3036s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3036s12

open Audit.A3036s12

theorem countReal (N E k : ℕ) :
    (paperVertexCount N E k : ℝ) = N + (((3 : ℝ)^k - 1)/2) * E := by
  obtain ⟨t, ht⟩ := (show Odd ((3 : ℕ)^k) from (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow)
  have hr : (3 : ℝ)^k = 2 * (t : ℝ) + 1 := by exact_mod_cast ht
  rw [paperVertexCount, ht, show (2*t+1-1)/2=t by omega, hr]
  push_cast
  ring

theorem nextReal (k : ℕ) :
    ((((3 : ℤ)^k + 1)/2 : ℤ) : ℝ) = ((3 : ℝ)^k + 1)/2 := by
  obtain ⟨t, ht⟩ := (show Odd ((3 : ℕ)^k) from (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow)
  have hi : (3 : ℤ)^k = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
  have hr : (3 : ℝ)^k = 2 * (t : ℝ) + 1 := by exact_mod_cast ht
  rw [hi, show (2*(t:ℤ)+1+1)/2=t+1 by omega, hr]
  push_cast
  ring

theorem translate (N E k : ℕ) :
    ((paperVertexCount N E (k+1) : ℤ) - 2 * (paperVertexCount N E k : ℤ) =
      (((3 : ℤ)^k+1)/2) * (E : ℤ) - (N : ℤ)) ↔
    2 * ((N:ℝ) + (((3:ℝ)^k-1)/2)*E) + ((((3:ℝ)^k+1)/2)*E-N) =
      (N:ℝ) + (((3:ℝ)^(k+1)-1)/2)*E := by
  have inj : Function.Injective (fun z : ℤ => (z : ℝ)) := Int.cast_injective
  rw [← inj.eq_iff]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
    countReal, nextReal]
  constructor <;> intro h <;> linarith only [h]

theorem solution : Audit.A3036.claim_12 ↔ Audit.A3036s12.claim_1 := by
  classical
  constructor
  · intro h V f G _ n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact (translate (Fintype.card V) (Nat.card {e : Sym2 V // e ∈ G.edgeSet}) k).mpr
      (h _ _ k)
  · intro h N E k
    let G : SimpleGraph (Fin 2) := ⊤
    let S := {e : Sym2 (Fin 2) // e ∈ G.edgeSet}
    haveI : Nonempty S := ⟨⟨s(0,1), (SimpleGraph.top_adj _ _).mpr (by decide)⟩⟩
    have hE : 0 < Nat.card S := Nat.card_pos
    have nz : (Nat.card S : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
    have inst := (translate (Fintype.card (Fin 2)) (Nat.card S) k).mp
      (h (Fin 2) G SimpleGraph.connected_top (k+1) (by omega))
    apply mul_right_cancel₀ nz
    linear_combination E * inst

end Sub.S3036s12
