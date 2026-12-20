import Mathlib
import Audit.A2686
import Audit.A2686s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2686s5

open MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 100000 in
def pullFiltration {Ω I J : Type} [Preorder I] [Preorder J] {m : MeasurableSpace Ω}
    (F : Filtration I m) (r : J → I) (hr : Monotone r) : Filtration J m :=
  ⟨fun j => F (r j),F.mono'.comp hr,fun j => F.le (r j)⟩

set_option maxHeartbeats 100000 in
theorem pull_martingale {Ω I J : Type} [Preorder I] [Preorder J] [MeasurableSpace Ω]
    {μ : Measure Ω} {F : Filtration I inferInstance} {Z : I → Ω → ℝ}
    (hZ : Martingale Z F μ) (r : J → I) (hr : Monotone r) :
    Martingale (fun j => Z (r j)) (pullFiltration F r hr) μ :=
  ⟨fun j => hZ.stronglyAdapted (r j),fun i j hij => hZ.condExp_ae_eq (hr hij)⟩

set_option maxHeartbeats 100000 in
def clampIndex (k i : ℕ) : Fin (k+1) := ⟨min k i,by omega⟩

set_option maxHeartbeats 100000 in
theorem clamp_mono (k : ℕ) : Monotone (clampIndex k) := by
  intro i j hij
  change min k i ≤ min k j
  exact min_le_min_left k hij

set_option maxHeartbeats 100000 in
theorem clamp_at (k i : ℕ) (hi : i ≤ k) : (clampIndex k i).val = i := min_eq_right hi

set_option maxHeartbeats 100000 in
def extendBound {k : ℕ} (c : Fin k → ℝ) (j : ℕ) : ℝ :=
  if h : 0 < j ∧ j ≤ k then c ⟨j-1,by omega⟩ else 1

set_option maxHeartbeats 100000 in
theorem extend_bound_pos {k : ℕ} (c : Fin k → ℝ) (hc : ∀ i, 0 < c i) (j : ℕ) :
    0 < extendBound c j := by
  unfold extendBound
  split
  · exact hc _
  · exact zero_lt_one

set_option maxHeartbeats 100000 in
theorem extend_bound_at {k : ℕ} (c : Fin k → ℝ) (i : Fin k) : extendBound c (i.val+1) = c i := by
  have h : 0 < i.val+1 ∧ i.val+1 ≤ k := ⟨by omega,by omega⟩
  rw [extendBound,dif_pos h]
  congr 1

set_option maxHeartbeats 100000 in
theorem extend_sum {k : ℕ} (c : Fin k → ℝ) :
    (∑ i ∈ Finset.range k,(extendBound c (i+1))^2) = ∑ i : Fin k,(c i)^2 := by
  have he : (∑ i : Fin k,(extendBound c (i.val+1))^2) = ∑ i : Fin k,(c i)^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [extend_bound_at]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (extendBound c (i+1))^2)] at he
  exact he

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2686.claim_5 ↔ Audit.A2686s5.claim_1 := by
  unfold Audit.A2686.claim_5 Audit.A2686s5.claim_1
  constructor
  · intro H Ω m μ hμ k hk lam hlam c hc Z F hZ h0 hb
    letI : IsProbabilityMeasure μ := hμ
    let W : ℕ → Ω → ℝ := fun i => Z (clampIndex k i)
    let G := pullFiltration F (clampIndex k) (clamp_mono k)
    have hW : Martingale W G μ := pull_martingale hZ (clampIndex k) (clamp_mono k)
    have hstart : clampIndex k 0 = 0 := Fin.ext (clamp_at k 0 (Nat.zero_le _))
    have hend : clampIndex k k = Fin.last k := Fin.ext (clamp_at k k le_rfl)
    have hconst : ∀ x y, W 0 x = W 0 y := by
      intro x y
      change Z (clampIndex k 0) x = Z (clampIndex k 0) y
      rw [hstart,h0 x,h0 y]
    have hstep : ∀ ω i, i < k → |W (i+1) ω-W i ω| ≤ extendBound c (i+1) := by
      intro ω i hi
      let j : Fin k := ⟨i,hi⟩
      have ha : clampIndex k i = j.castSucc := Fin.ext (clamp_at k i hi.le)
      have hsucc : clampIndex k (i+1) = j.succ := Fin.ext (clamp_at k (i+1) (by omega))
      change |Z (clampIndex k (i+1)) ω-Z (clampIndex k i) ω| ≤ extendBound c (j.val+1)
      rw [ha,hsucc,extend_bound_at]
      exact hb j ω
    have he := H μ G W hW hW.integrable hconst lam (extendBound c) k hlam (extend_bound_pos c hc) hstep
    change μ {ω | Z (clampIndex k k) ω-Z (clampIndex k 0) ω ≤ -lam} ≤ _ at he
    rw [hend,hstart,extend_sum] at he
    rw [neg_div]
    exact he
  · intro H Ω m μ hμ F Z hZ hint h0 lam c k hlam hc hb
    letI : IsProbabilityMeasure μ := hμ
    by_cases hk : k = 0
    · subst k
      have hle : μ {ω | Z 0 ω-Z 0 ω ≤ -lam} ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      simpa only [measure_univ,Finset.range_zero,Finset.sum_empty,div_zero,neg_zero,Real.exp_zero,ENNReal.ofReal_one] using hle
    · let r : Fin (k+1) → ℕ := Fin.val
      have hr : Monotone r := fun _ _ h => h
      let W : Fin (k+1) → Ω → ℝ := fun i => Z (r i)
      let G := pullFiltration F r hr
      have hW : Martingale W G μ := pull_martingale hZ r hr
      have hi (ω : Ω) : W 0 ω = ∫ x : Ω,W (Fin.last k) x ∂μ := by
        have e := hW.setIntegral_eq (show (0 : Fin (k+1)) ≤ Fin.last k by exact Fin.zero_le _) (s:=Set.univ) MeasurableSet.univ
        rw [setIntegral_univ,setIntegral_univ] at e
        have hw : W 0 = fun _ => W 0 ω := funext (fun x => h0 x ω)
        rw [hw,integral_const,probReal_univ,one_smul] at e
        exact e
      let c' : Fin k → ℝ := fun i => c (i.val+1)
      have hstep (i : Fin k) (ω : Ω) : |W i.succ ω-W i.castSucc ω| ≤ c' i := hb ω i.val i.isLt
      have he := H Ω μ hμ k (Nat.pos_of_ne_zero hk) lam hlam c' (fun i => hc (i.val+1)) W G hW hi hstep
      change μ {ω | Z k ω-Z 0 ω ≤ -lam} ≤ _ at he
      change _ ≤ ENNReal.ofReal (Real.exp (-(2*lam^2)/(∑ i : Fin k,(c (i.val+1))^2))) at he
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (c (i+1))^2),neg_div] at he
      exact he

end Sub.S2686s5
