import Mathlib
import Audit.A10219
import Audit.A10219s44

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s44

open Audit.A10219s44

theorem solution : Audit.A10219.claim_44 ↔ Audit.A10219s44.claim_1 := by
  constructor
  · intro h44
    intro n K hn hK f y hlabel W hlow hWfeas
    refine (And.intro h44 ?_).2
    have hFG : ∀ X : Matrix (Fin n) (Fin K) ℝ,
        multiclassFeasible f y X ↔ observationFeasible f y X := by
      intro X
      constructor
      · intro hF i j hij
        rcases hij with ⟨v, hv⟩
        exact ⟨v, hv, hF i j v hv⟩
      · intro hG i j v hv
        obtain ⟨v', hv', hdot⟩ := hG i j ⟨v, hv⟩
        have hvv : v' = v := Option.some.inj (hv'.symm.trans hv)
        rw [hvv] at hdot
        exact hdot
    have hleast : ∀ X : Matrix (Fin n) (Fin K) ℝ,
        IsLeastRank (multiclassFeasible f y) X ↔
          IsLeastRank (observationFeasible f y) X := by
      intro X
      unfold IsLeastRank
      constructor
      · intro hX
        refine ⟨(hFG X).mp hX.1, ?_⟩
        intro Y hY
        exact hX.2 Y ((hFG Y).mpr hY)
      · intro hX
        refine ⟨(hFG X).mpr hX.1, ?_⟩
        intro Y hY
        exact hX.2 Y ((hFG Y).mp hY)
    classical
    let p : ℕ → Prop := fun r =>
      ∃ X : Matrix (Fin n) (Fin K) ℝ,
        multiclassFeasible f y X ∧ Matrix.rank X = r
    have hp : ∃ r, p r := ⟨Matrix.rank W, W, hWfeas, rfl⟩
    let r := Nat.find hp
    have hspec : p r := Nat.find_spec hp
    obtain ⟨X, hXfeas, hXrank⟩ := hspec
    have hXleast : IsLeastRank (multiclassFeasible f y) X := by
      refine ⟨hXfeas, ?_⟩
      intro Y hY
      rw [hXrank]
      exact Nat.find_min' hp ⟨Y, hY, rfl⟩
    have hrW : r ≤ Matrix.rank W :=
      Nat.find_min' hp ⟨W, hWfeas, rfl⟩
    have hXle : Matrix.rank X ≤ Matrix.rank W := by
      rw [hXrank]
      exact hrW
    exact ⟨hleast, ⟨X, hXleast, hXle⟩⟩
  · intro h1
    intro n d k f W y S hlabel
    refine (And.intro h1 ?_).2
    have hinner : ∀ (i : Fin n) (j : Fin k) (a : Fin d),
        (∑ b : Fin k, f i a * W a b * (if b = j then (1 : ℝ) else 0)) =
          f i a * W a j := by
      intro i j a
      rw [Finset.sum_eq_single j]
      · simp
      · intro b hb hbj
        simp [hbj]
      · intro hj
        simp_all
    have houter : ∀ (i : Fin n) (j : Fin k),
        (∑ a : Fin d, ∑ b : Fin k,
          f i a * W a b * (if b = j then (1 : ℝ) else 0)) =
          ∑ a : Fin d, W a j * f i a := by
      intro i j
      apply Finset.sum_congr rfl
      intro a ha
      rw [hinner i j a, mul_comm]
    constructor
    · intro hA i j hij
      rw [houter i j]
      exact hA i j hij
    · intro hB i j hij
      have hbij := hB i j hij
      rw [houter i j] at hbij
      exact hbij

end Sub.S10219s44
