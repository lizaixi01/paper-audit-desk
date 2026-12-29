import Audit.A10684
import Audit.A10684s1
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10704

open Audit.A10684 Audit.A10684s1 Finset Real InformationTheory Filter

theorem fkl (x : ℝ) : f57 x = klFun x := by
  unfold f57 klFun
  ring

theorem rootExists {a : ℝ} (ha : 0 < a) :
    ∃ z : ℝ, 1 < z ∧ f57 z = a := by
  obtain ⟨y,hy,he⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (tendsto_klFun_atTop.eventually (eventually_ge_atTop a))).exists
  have g : a ∈ Set.Icc (klFun 1) (klFun y) := ⟨by simpa [klFun] using ha.le,he⟩
  obtain ⟨z,hz,h⟩ := intermediate_value_Icc hy continuous_klFun.continuousOn g
  refine ⟨z,lt_of_le_of_ne hz.1 ?_,(fkl z).trans h⟩
  intro h'
  rw [← h'] at h
  simp [klFun] at h
  linarith

theorem rootUnique {x y : ℝ} (hx : 1 < x) (hy : 1 < y)
    (h : f57 x = f57 y) : x = y := by
  have hm : StrictMonoOn klFun (Set.Ioi 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 1) continuous_klFun.continuousOn
    intro z hz
    have h1 : 1 < z := interior_subset hz
    rw [(hasDerivAt_klFun (show z ≠ 0 by linarith)).deriv]
    exact Real.log_pos h1
  exact hm.injOn hx hy (by simpa only [fkl] using h)

theorem sameRate (g d u : ℝ) : rate57 g d u = rate g d u := by
  unfold rate57 rate
  rw [mul_div_assoc,mul_div_assoc]

theorem sameTotal {K : ℕ} (g : Fin K → ℝ) (s : Slot57 K) :
    total57 g s = throughput g s.1 s.2 := by
  simp only [total57,throughput,sameRate]

theorem tightRate {z g d u : ℝ} (hz : 1 < z) (hg : 0 ≤ g) (hd : 0 ≤ d) (hu : 0 ≤ u) :
    z * Real.log 2 * rate57 g d u ≤ f57 z * u + g * d ∧
    (z * Real.log 2 * rate57 g d u = f57 z * u + g * d ↔ g * d = (z - 1) * u) := by
  have hz0 : 0 < z := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases hu.eq_or_lt with h|hu
  · subst u
    simpa [rate57,eq_comm] using mul_nonneg hg hd
  let w := 1 + g * d / u
  have hw : 0 < w := by unfold w; positivity
  have he : z * Real.log 2 * rate57 g d u = z * u * Real.log w := by
    unfold rate57 w
    field_simp
  rw [he]
  by_cases h : g*d = (z-1)*u
  · have h1 : w = z := by unfold w; rw [h,mul_div_cancel_right₀ _ hu.ne'];ring
    rw [h1, h]
    unfold f57
    constructor
    · exact le_of_eq (by ring)
    · exact iff_of_true (by ring) rfl
  have hn : w / z ≠ 1 := by
    intro w1
    have h1 := (div_eq_one_iff_eq hz0.ne').mp w1
    unfold w at h1
    apply h
    exact (div_eq_iff hu.ne').mp (by linarith)
  have hp := Real.log_lt_sub_one_of_pos (div_pos hw hz0) hn
  rw [Real.log_div hw.ne' hz0.ne'] at hp
  have hq := mul_lt_mul_of_pos_left hp (mul_pos hz0 hu)
  have heq : z * u * (w / z - 1) = u + g*d - z*u := by
    unfold w
    field_simp
  rw [heq] at hq
  have ht : z * u * Real.log w < f57 z * u + g*d := by
    unfold f57
    linarith
  exact ⟨ht.le,iff_of_false ht.ne h⟩

theorem tightSum {K : ℕ} (g : Fin K → ℝ) (z : ℝ) (hg : ∀ i, 0 ≤ g i)
    (ha : 0 < ∑ i, g i) (hz : 1 < z) (he : f57 z = ∑ i, g i) (s : Slot57 K) (hs : feasible57 s) :
    z * Real.log 2 * total57 g s = ∑ i, g i ↔ s = alloc57 g z := by
  let A := ∑ i, g i
  let L (i : Fin K) := z * Real.log 2 * rate57 (g i) s.1 (s.2 i)
  let R (i : Fin K) := A * s.2 i + g i * s.1
  have h (i : Fin K) : L i ≤ R i ∧ (L i = R i ↔ g i * s.1 = (z-1)*s.2 i) := by
    simpa only [L,R,A,he] using tightRate hz (hg i) hs.1 (hs.2.1 i)
  have D : 0 < A + z - 1 := by unfold A; linarith
  have m : (∑ i, R i) = A * (s.1 + ∑ i, s.2 i) := by
    unfold R A
    rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
    ring
  unfold total57
  rw [Finset.mul_sum]
  change (∑ i, L i) = A ↔ _
  constructor
  · intro t
    have r : (∑ i, R i) ≤ A := m.le.trans (mul_le_of_le_one_right ha.le hs.2.2)
    have q : (∑ i, L i) = ∑ i, R i :=
      le_antisymm (Finset.sum_le_sum fun i _ => (h i).1) (r.trans t.ge)
    have e (i : Fin K) := (h i).2.mp
      ((Finset.sum_eq_sum_iff_of_le (fun j _ => (h j).1)).mp q i (Finset.mem_univ i))
    have hsum : s.1 + ∑ i, s.2 i = 1 := by
      apply mul_left_cancel₀ ha.ne'
      rw [mul_one]
      exact m.symm.trans (q.symm.trans t)
    have hd : s.1 = (z-1)/(A+z-1) := by
      have hratio : A*s.1 = (z-1)*(∑ i, s.2 i) := by
        unfold A
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => e i
      apply (eq_div_iff D.ne').mpr
      nlinarith [congrArg (fun y => (z-1)*y) hsum]
    refine Prod.ext hd ?_
    funext i
    change s.2 i = g i / (A + z - 1)
    have hi := e i
    rw [hd] at hi
    field_simp at hi
    apply (eq_div_iff D.ne').mpr
    rw [mul_comm,← hi]
  · intro heq
    have hh : ∀ i, L i = R i := by
      intro i
      apply (h i).2.mpr
      rw [heq]
      dsimp [alloc57]
      ring
    have hs1 : s.1 + ∑ i, s.2 i = 1 := by
      rw [heq]
      dsimp [alloc57]
      rw [← Finset.sum_div]
      change (z-1)/(A+z-1) + A/(A+z-1) = 1
      rw [← add_div]
      exact (div_eq_one_iff_eq D.ne').mpr (by ring)
    rw [Finset.sum_congr rfl (fun i _ => hh i),m,hs1,mul_one]

theorem solution : Audit.A10684.claim_1 ↔ Audit.A10684s1.claim_1 := by
  constructor
  · intro H K g _ hg
    dsimp only
    intro ha z hz he
    obtain ⟨w,hw,hw',hf,hs⟩ := H K g hg ha
    have eq := rootUnique hw hz (hw'.trans he.symm)
    subst w
    refine ⟨hf,?_⟩
    intro d u hd
    have h := (hs (d,u) hd).1
    rw [sameTotal,sameTotal] at h
    exact h
  · intro H K g hg ha
    have hk : 0 < K := by
      by_contra h
      have e : K = 0 := by omega
      subst K
      simp at ha
    obtain ⟨z,hz,he⟩ := rootExists ha
    obtain ⟨hf,hs⟩ := H K g hk hg ha z hz he
    refine ⟨z,hz,he,hf,?_⟩
    intro s h
    constructor
    · rw [sameTotal,sameTotal]
      exact hs s.1 s.2 h
    intro heq
    apply (tightSum g z hg ha hz he s h).mp
    rw [heq]
    exact (tightSum g z hg ha hz he (alloc57 g z) hf).mpr rfl

end Sub.S10704
