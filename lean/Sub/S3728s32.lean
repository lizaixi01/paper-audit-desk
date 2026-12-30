import Mathlib
import Audit.A3728
import Audit.A3728s32

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3728s32

open Audit.A3728 Audit.A3728s32

set_option maxHeartbeats 2400000 in
theorem solution : Audit.A3728.claim_32 ↔ Audit.A3728s32.claim_1 := by
  classical
  constructor
  · intro h N K d hN hK hKN p F q L0 wloc hp hpt hq hqt hL0 hu
    let r : FedWeights (KSubset N K) := ⟨q, hq, hqt⟩
    let f := globalObj N d p F
    let b := weightedAvg N d p wloc
    let x := subsetAvg N K d wloc
    let y := fun S => if 0 < q S then x S else b
    let G := ∑ S, L0 S
    have hb (S : KSubset N K) : L0 S ≤ G + 0 * (‖b-b‖ + ‖y S-b‖) := by
      rw [zero_mul, add_zero]
      exact Finset.single_le_sum (f := L0) (fun i _ => hL0 i) (Finset.mem_univ S)
    have hy (S : KSubset N K) : f (y S) ≤ f b + L0 S * ‖y S-b‖ := by
      by_cases hs : 0 < q S
      · rw [show y S = x S from if_pos hs]
        exact hu S hs
      · rw [show y S = b from if_neg hs]
        simp
    have he (g : KSubset N K → ClientVector d → ℝ) :
        fedExpect r (fun S => g S (y S)) = setExpect N K q (fun S => g S (x S)) := by
      unfold fedExpect setExpect
      apply Finset.sum_congr rfl
      intro S _
      change q S * g S (y S) = q S * g S (x S)
      by_cases hs : 0 < q S
      · rw [show y S = x S from if_pos hs]
      · rw [le_antisymm (le_of_not_gt hs) (hq S), zero_mul, zero_mul]
    have hr := (h _ d r f b b y 0 G L0 le_rfl hb hy).1
    rw [he (fun _ z => f z), he (fun S z => L0 S * ‖z-b‖)] at hr
    exact hr
  · intro h J fi d q F bar w sample L G L0 hL hbound hu
    constructor
    · let C := ∑ j, |L0 j|
      let T := fun z => F z + C * ‖z-bar‖
      let N := Fintype.card (Option J)
      let e : Option J ≃ Fin N := Fintype.equivFin (Option J)
      let s : Option J → KSubset N 1 := fun j => ⟨{e j}, by simp⟩
      have sb : Function.Bijective s := by
        constructor
        · intro i j hij
          have he := congrArg Subtype.val hij
          apply e.injective
          simpa only [s, Finset.singleton_inj] using he
        · intro S
          obtain ⟨k, hk⟩ := Finset.card_eq_one.mp S.property
          refine ⟨e.symm k, Subtype.ext ?_⟩
          change {e (e.symm k)} = S.val
          rw [e.apply_symm_apply, hk]
      let E := Equiv.ofBijective s sb
      let X : Option J → ClientVector d := fun j => j.elim bar sample
      let Q : Option J → ℝ := fun j => j.elim 0 q.weight
      let A : Option J → ℝ := fun j => j.elim 0 (fun i => L0 i + C)
      let p : Fin N → ℝ := fun k => if k = e none then 1 else 0
      let U := fun k => X (e.symm k)
      let r := fun S => Q (E.symm S)
      let a := fun S => A (E.symm S)
      let H : Fin N → ClientVector d → ℝ := fun _ => T
      have hn : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (e none).isLt
      have hp (k : Fin N) : 0 ≤ p k := by unfold p; split <;> norm_num
      have hpt : ∑ k, p k = 1 := by simp [p]
      have hbar : weightedAvg N d p U = bar := by
        simp [weightedAvg, p, U, X, ite_smul]
      have hf (z : ClientVector d) : globalObj N d p H z = T z := by
        simp [globalObj, p, H, ite_mul]
      have hx (j : Option J) : subsetAvg N 1 d U (E j) = X j := by
        change subsetAvg N 1 d U (s j) = X j
        simp [subsetAvg, s, U]
      have hr (j : Option J) : r (E j) = Q j := by simp [r]
      have ha (j : Option J) : a (E j) = A j := by simp [a]
      have hr0 (S : KSubset N 1) : 0 ≤ r S := by
        obtain ⟨j, rfl⟩ := E.surjective S
        rw [hr]
        cases j with
        | none => exact le_rfl
        | some i => exact q.nonnegative i
      have hrt : ∑ S, r S = 1 := by
        rw [← E.sum_comp r, Fintype.sum_option]
        simp [hr, Q, q.total]
      have ha0 (S : KSubset N 1) : 0 ≤ a S := by
        obtain ⟨j, rfl⟩ := E.surjective S
        rw [ha]
        cases j with
        | none => exact le_rfl
        | some i =>
          change 0 ≤ L0 i + C
          have hC : |L0 i| ≤ C :=
            Finset.single_le_sum (f := fun j => |L0 j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
          linarith only [hC, neg_le_abs (L0 i)]
      have hlocal (S : KSubset N 1) : 0 < r S →
          globalObj N d p H (subsetAvg N 1 d U S) ≤
            globalObj N d p H (weightedAvg N d p U) +
              a S * ‖subsetAvg N 1 d U S - weightedAvg N d p U‖ := by
        intro _
        obtain ⟨j, rfl⟩ := E.surjective S
        rw [hf, hf, hbar, hx, ha]
        cases j with
        | none => simp [X]
        | some i =>
          change T (sample i) ≤ T bar + (L0 i + C) * ‖sample i-bar‖
          simp only [T, sub_self, norm_zero, mul_zero, add_zero, add_mul]
          linarith only [hu i]
      have hsum (g : KSubset N 1 → ℝ) :
          setExpect N 1 r g = ∑ i, q.weight i * g (E (some i)) := by
        unfold setExpect
        rw [← E.sum_comp (fun S => r S * g S), Fintype.sum_option]
        simp [hr, Q]
      have t := h N 1 d hn (by decide) hn p H r a U hp hpt hr0 hrt ha0 hlocal
      unfold qt at t
      rw [hsum, hsum, hbar] at t
      simp only [hf, hx, ha, X, A, Option.elim, T, sub_self, norm_zero, mul_zero, add_zero,
        add_mul, mul_add, Finset.sum_add_distrib] at t
      unfold fedExpect
      linarith only [t]
    · let D := fun j => ‖sample j-bar‖
      let M := G+2*L*‖bar-w‖
      have hstep (j : J) : L0 j * D j ≤ M * D j + L * (D j)^2 := by
        have htr : ‖sample j-w‖ ≤ D j + ‖bar-w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        have hb : L0 j ≤ M + L * D j := by
          unfold M
          linarith only [hbound j, mul_le_mul_of_nonneg_left htr hL]
        have hd : 0 ≤ D j := norm_nonneg _
        linarith only [mul_le_mul_of_nonneg_right hb hd]
      change (∑ j, q.weight j * (L0 j * D j)) ≤
        M * (∑ j, q.weight j * D j) + L * (∑ j, q.weight j * (D j)^2)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ q.weight j * (M * D j + L * (D j)^2) :=
          mul_le_mul_of_nonneg_left (hstep j) (q.nonnegative j)
        _ = _ := by ring

end Sub.S3728s32
