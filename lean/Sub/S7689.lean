import Mathlib
import Audit.A1758

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7689

open Audit.A1758

theorem split_sum (f : ℕ → List ℝ) (s : List ℕ) :
    (s.flatMap f).sum = (s.map (fun i => (f i).sum)).sum := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [ih]

theorem prove_claim_1 : Audit.A1758.claim_1 := by
  intro x bound previous digit older pos _ _ valid
  rw [refinedEuler,ite_eq_left valid,boundedWords,List.map_flatMap,split_sum]
  congr 1
  apply List.map_congr_left
  intro h mem
  have ok := List.mem_range.mp mem
  have eq : h < (digit*previous) ⌈/⌉ bound ↔ h*bound < digit*previous := by
    rw [lt_iff_not_ge,ceilDiv_le_iff_le_mul pos,not_le,mul_comm bound]
  rw [refinedEuler,ite_eq_left ok,List.map_map,← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro u _
  change (if h * bound < digit * previous then x else 1) * ascentWeight x ((h,previous)::u) =
    (if h < (digit * previous) ⌈/⌉ bound then x else 1) * ascentWeight x ((h,previous)::u)
  by_cases pos : h * bound < digit * previous
  · rw [ite_eq_left pos,ite_eq_left (eq.mpr pos)]
  rw [ite_eq_right pos,ite_eq_right (mt eq.mp pos)]

theorem prove_claim_2 : Audit.A1758.claim_2 := by
  intro x bound pos
  constructor
  · simp [refinedEuler,boundedWords,ascentWeight,pos]
  intro i hi hb
  simp [refinedEuler,boundedWords,ascentWeight,hi,hb]

end Sub.S7689
