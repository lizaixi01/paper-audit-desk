import Mathlib
import Audit.A4037
import Audit.A4037s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4037s1

private theorem weight_agrees {n : ℕ} (e : Audit.A4037.GqError n) :
    Audit.A4037.gqWeight e = Audit.A4037s1.q1Weight e := by
  unfold Audit.A4037.gqWeight Audit.A4037s1.q1Weight
  apply congrArg Finset.card
  ext i
  rw [Finset.mem_filter] <;> rfl

private theorem distance_agrees {n : ℕ} (S : Submodule (ZMod 2) (Audit.A4037.GqError n))
    (d : ℕ) (hd : 0 < d) :
    Audit.A4037.gqStabilizerDistance S d ↔
      (∀ e, Audit.A4037s1.q1Dual S e → e ∉ S → d ≤ Audit.A4037s1.q1Weight e) := by
  unfold Audit.A4037.gqStabilizerDistance
  have hdOne : (d - 1) + 1 = d := Nat.sub_add_cancel hd
  constructor
  · intro h e he hn
    rw [← weight_agrees e, ← hdOne]
    exact Nat.succ_le_of_lt (Nat.lt_of_not_le (h e he hn))
  · intro h e he hn
    have hl := h e he hn
    rw [← weight_agrees e, ← hdOne] at hl
    exact Nat.not_le_of_lt (Nat.lt_of_succ_le hl)

private theorem pauli_agrees {n k : ℕ}
    (V : Matrix (Audit.A4037.GqBinary n) (Fin (2 ^ k)) ℂ)
    (e : Audit.A4037.GqError n) (x : Audit.A4037.GqBinary n) (j : Fin (2 ^ k)) :
    Audit.A4037.gqPauli e (fun y => V y j) x = Audit.A4037s1.q1Amplitude V e x j := by
  unfold Audit.A4037.gqPauli Audit.A4037.gqPhase Audit.A4037s1.q1Amplitude
  by_cases h : Audit.A4037.gqDot e.2 (x + e.1) = 0
  · rw [ite_eq_left h, one_mul]
    exact (if_pos (show Audit.A4037s1.q1Dot e.2 (x + e.1) = 0 from h)).symm
  · rw [ite_eq_right h, neg_one_mul]
    exact (if_neg (show Audit.A4037s1.q1Dot e.2 (x + e.1) ≠ 0 from h)).symm

private theorem inner_agrees {n k : ℕ}
    (V : Matrix (Audit.A4037.GqBinary n) (Fin (2 ^ k)) ℂ)
    (a b : Fin 4) (e f : Audit.A4037.GqError n) (i j : Fin (2 ^ k)) :
    Audit.A4037.gqInner (Audit.A4037.gqPauliPhase a e (fun x => V x i))
        (Audit.A4037.gqPauliPhase b f (fun x => V x j)) =
      (star (Complex.I ^ a.val) * Complex.I ^ b.val) *
        ∑ x, star (Audit.A4037s1.q1Amplitude V e x i) * Audit.A4037s1.q1Amplitude V f x j := by
  unfold Audit.A4037.gqInner Audit.A4037.gqPauliPhase
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [pauli_agrees V e x i, pauli_agrees V f x j, star_mul,
    mul_comm (star (Audit.A4037s1.q1Amplitude V e x i)) (star (Complex.I ^ a.val)),
    mul_mul_mul_comm]

private theorem correction_agrees (n k t : ℕ) :
    (∃ B : Fin (2^k) → Audit.A4037.GqVector n,
      Audit.A4037.gqOrthBasis B ∧ Audit.A4037.gqCorrects B (Audit.A4037.gqErrorsLe n t)) ↔
      Audit.A4037s1.q1Corrects n k t := by
  unfold Audit.A4037s1.q1Corrects
  constructor
  · rintro ⟨B,hOrth,hCorrect⟩
    let V : Matrix (Audit.A4037.GqBinary n) (Fin (2^k)) ℂ := Matrix.of fun x j => B j x
    refine ⟨V,hOrth,?_⟩
    intro e f he hf
    have he' : (0,e) ∈ Audit.A4037.gqErrorsLe n t := by
      change Audit.A4037.gqWeight e ≤ t
      rw [weight_agrees]
      exact he
    have hf' : (0,f) ∈ Audit.A4037.gqErrorsLe n t := by
      change Audit.A4037.gqWeight f ≤ t
      rw [weight_agrees]
      exact hf
    obtain ⟨c,hc⟩ := hCorrect (0,e) he' (0,f) hf'
    refine ⟨c,fun i j => ?_⟩
    have h := hc i j
    change Audit.A4037.gqInner (Audit.A4037.gqPauliPhase 0 e (fun x => V x i))
      (Audit.A4037.gqPauliPhase 0 f (fun x => V x j)) = _ at h
    rw [inner_agrees, show (0 : Fin 4).val = 0 from rfl, pow_zero, star_one, one_mul, one_mul] at h
    exact h
  · rintro ⟨V,hOrth,hCorrect⟩
    refine ⟨fun j x => V x j,hOrth,?_⟩
    rintro ⟨a,e⟩ he ⟨b,f⟩ hf
    change Audit.A4037.gqWeight e ≤ t at he
    change Audit.A4037.gqWeight f ≤ t at hf
    obtain ⟨c,hc⟩ := hCorrect e f (weight_agrees e ▸ he) (weight_agrees f ▸ hf)
    refine ⟨(star (Complex.I ^ a.val) * Complex.I ^ b.val) * c, fun i j => ?_⟩
    change Audit.A4037.gqInner (Audit.A4037.gqPauliPhase a e (fun x => V x i))
      (Audit.A4037.gqPauliPhase b f (fun x => V x j)) = _
    rw [inner_agrees, hc i j]
    by_cases hij : i = j
    · rw [ite_eq_left hij, ite_eq_left hij]
    · rw [ite_eq_right hij, ite_eq_right hij, mul_zero]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4037.claim_1 ↔ Audit.A4037s1.claim_1 := by
  unfold Audit.A4037.claim_1 Audit.A4037.qcoreThm1 Audit.A4037s1.claim_1
  constructor
  · intro first n k d S hd hdim hIso hDist
    have hk : k ≤ n := hdim ▸ Nat.le_add_left k (Module.finrank (ZMod 2) S)
    have hRank := (Nat.eq_sub_of_add_eq hdim)
    exact (correction_agrees n k _).mp (first n k d S hk hd hRank hIso ((distance_agrees S d hd).mpr hDist))
  · intro second n k d S hk hd hdim hIso hDist
    have hRank : Module.finrank (ZMod 2) S + k = n := hdim.symm ▸ Nat.sub_add_cancel hk
    exact (correction_agrees n k _).mpr (second n k d S hd hRank hIso ((distance_agrees S d hd).mp hDist))

end Sub.S4037s1
