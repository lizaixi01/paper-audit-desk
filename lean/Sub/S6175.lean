import Audit.A4037
import Audit.A4037s65
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6175

theorem charTwo65 (K : Type) [Field K] [Fintype K] (hc : Fintype.card K = 4) :
    (2 : K) = 0 := by
  have h := FiniteField.cast_card_eq_zero K
  rw [hc, show (4 : ℕ) = 2 * 2 from rfl, Nat.cast_mul, Nat.cast_two] at h
  exact mul_self_eq_zero.mp h

theorem existsFour65 :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K), Fintype.card K = 4 ∧
      ∃ w : K, w ^ 2 = w + 1 := by
  classical
  have root : ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = 4 →
      ∃ w : K, w ^ 2 = w + 1 := by
    intro K _ _ hc
    have hu : 1 < Fintype.card Kˣ := by
      rw [Fintype.card_units, hc]
      decide
    obtain ⟨u, hu1⟩ := Fintype.exists_ne_of_one_lt_card hu 1
    let w : K := u
    have hw : w ≠ 1 := fun h => hu1 (Units.ext h)
    have hcub := FiniteField.pow_card_sub_one_eq_one w u.ne_zero
    rw [hc] at hcub
    change w ^ 3 = 1 at hcub
    have hz : (w - 1) * (w ^ 2 + w + 1) = 0 := by
      calc
        _ = w ^ 3 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hcub
    have hq := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hw)
    refine ⟨w, ?_⟩
    calc
      w ^ 2 = (w ^ 2 + w + 1) + (w + 1) - 2 * (w + 1) := by ring
      _ = w + 1 := by rw [hq, charTwo65 K hc, zero_mul, sub_zero, zero_add]
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    decide
  exact ⟨GaloisField 2 2, inferInstance, inferInstance, hc, root _ hc⟩

open Audit.A4037 Audit.A4037s65

-- Identify the four concrete symbols with the basis (1, w).
def decode65 {K : Type} [Field K] (w : K) (u : GcFour) : K :=
  if u = 0 then 0 else if u = gcOne then 1 else if u = gcOmega then w else w^2

def eval65 {K : Type} [Field K] (w x : K) : K :=
  w * tr65 (w * x) + w^2 * tr65 (w * x)

theorem bridge65 (K : Type) [Field K] [Fintype K] (hc : Fintype.card K = 4)
    (w : K) (hw : w^2 = w + 1) :
    Audit.A4037.claim_65 ↔ ∀ x : K, eval65 w x = x := by
  have h2 := charTwo65 K hc
  have hsum : w + w^2 = 1 := by linear_combination hw + w * h2
  have hcube : w * w^2 = 1 := by linear_combination (w + 1) * hw + w * h2
  have h0 : w ≠ 0 := by intro e; rw [e, zero_mul] at hcube; exact zero_ne_one hcube
  have h1 : w ≠ 1 := by intro e; rw [e, one_pow] at hw; exact one_ne_zero (by linear_combination -hw : (1 : K) = 0)
  have h20 : w^2 ≠ 0 := pow_ne_zero _ h0
  have h21 : w^2 ≠ 1 := by intro e; apply h0; linear_combination e - hw
  have h2w : w^2 ≠ w := by intro e; apply one_ne_zero (α := K); linear_combination e - hw
  have letters : ∀ u : GcFour, u = 0 ∨ u = gcOne ∨ u = gcOmega ∨ u = gcOmega2 := by decide
  have e0 : decode65 w 0 = 0 := rfl
  have e1 : decode65 w gcOne = 1 := rfl
  have ew : decode65 w gcOmega = w := rfl
  have eb : decode65 w gcOmega2 = w^2 := rfl
  have bij : Function.Bijective (decode65 w) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by rw [hc]; decide⟩
    intro u v
    rcases letters u with rfl|rfl|rfl|rfl <;> rcases letters v with rfl|rfl|rfl|rfl <;>
      simp only [e0, e1, ew, eb] <;> first
      | exact id
      | intro e
        first
        | exact (h0 e).elim
        | exact (h0 e.symm).elim
        | exact (h1 e).elim
        | exact (h1 e.symm).elim
        | exact (h20 e).elim
        | exact (h20 e.symm).elim
        | exact (h21 e).elim
        | exact (h21 e.symm).elim
        | exact (h2w e).elim
        | exact (h2w e.symm).elim
        | exact (zero_ne_one e).elim
        | exact (one_ne_zero e).elim
  have trace1 : tr65 (1 : K) = 0 := by simp only [tr65, one_pow, one_add_one_eq_two, h2]
  have traceW : tr65 w = 1 := hsum
  have traceB : tr65 (w^2) = 1 := by
    unfold tr65
    rw [show (w^2)^2 = w by linear_combination w * hcube]
    exact (add_comm _ _).trans hsum
  -- The printed map commutes with decoding on each of the four inputs.
  have transport (u : GcFour) :
      decode65 w (gcPrintedTraceInverse u) = eval65 w (decode65 w u) := by
    unfold eval65
    rcases letters u with rfl|rfl|rfl|rfl
    · rw [show gcPrintedTraceInverse 0 = 0 by decide, e0]
      simp [tr65]
    · rw [show gcPrintedTraceInverse gcOne = gcOne by decide, e1, mul_one, traceW, mul_one, mul_one, hsum]
    · rw [show gcPrintedTraceInverse gcOmega = gcOne by decide, e1, ew, ← pow_two, traceB, mul_one, mul_one, hsum]
    · rw [show gcPrintedTraceInverse gcOmega2 = 0 by decide, e0, eb, hcube, trace1, mul_zero, mul_zero, add_zero]
  constructor
  · intro h x
    obtain ⟨u,rfl⟩ := bij.2 x
    exact (transport u).symm.trans (congrArg (decode65 w) (h u))
  · intro h u
    exact bij.1 ((transport u).trans (h _))

theorem solution : Audit.A4037.claim_65 ↔ Audit.A4037s65.claim_1 := by
  constructor
  · intro h K _ _ hc w hw
    exact (bridge65 K hc w hw).mp h
  · intro h
    obtain ⟨K, fK, tK, hc, w, hw⟩ := existsFour65
    exact (bridge65 K hc w hw).mpr (h K hc w hw)

end Sub.S6175
