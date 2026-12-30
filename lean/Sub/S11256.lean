import Audit.A2678
import Audit.A2678s36
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11256

open Audit.A2678 Audit.A2678s36 Polynomial Finset Real

theorem bin36 (m k : ℕ) : genBinom (m:ℝ) k = (m.choose k : ℝ) := by
  have h : (∏ i ∈ Finset.range k, ((m:ℝ) - i)) = (m.descFactorial k : ℝ) := by
    by_cases hx : k ≤ m
    · rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
      exact prod_congr rfl fun i hi => (Nat.cast_sub ((mem_range.mp hi).le.trans hx)).symm
    · have hm := Nat.lt_of_not_ge hx
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hm,Nat.cast_zero]
      exact prod_eq_zero (mem_range.mpr hm) (sub_self _)
  rw [genBinom,h,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,
    div_eq_iff (by exact_mod_cast (Nat.factorial_pos k).ne'),mul_comm]

theorem roots36 (d m : ℕ) (x : ℝ) :
    (scaledLaguerre d m).eval x = 0 ↔ lag (d:=d) m x = 0 := by
  have he : Complex.ofReal ((scaledLaguerre d m).eval x) = lag (d:=d) m x := by
    rw [scaledLaguerre,eval_comp,assocLaguerre,eval_finsetSum,lag,Complex.ofReal_sum]
    apply sum_congr rfl
    intro k _
    rw [show (d:ℝ) + (m-d:ℝ) = m by ring, bin36]
    simp only [eval_mul,eval_C,eval_X,eval_pow]
    push_cast
    rw [show -(m:ℂ) * x = (-1) * (m*x) by ring,mul_pow (-1:ℂ)]
    ring
  rw [← he,Complex.ofReal_eq_zero]

theorem sup36 {d m : ℕ} {r : ℝ} (hr : maxroot (lag (d:=d) m) r) :
    largestRoot (scaledLaguerre d m) = r :=
  IsGreatest.csSup_eq (s:={x | (scaledLaguerre d m).eval x = 0})
    ⟨(roots36 d m r).mpr hr.1,fun s hs => hr.2 s ((roots36 d m s).mp hs)⟩

theorem realize36 {d m : ℕ} (h : largestRoot (scaledLaguerre d m) ≠ 0) :
    maxroot (lag (d:=d) m) (largestRoot (scaledLaguerre d m)) := by
  let s : Set ℝ := {x | (scaledLaguerre d m).eval x = 0}
  change sSup s ≠ 0 at h
  have he : s.Nonempty := Set.nonempty_iff_ne_empty.mpr fun e => h (by rw [e,Real.sSup_empty])
  have hb : BddAbove s := Classical.byContradiction fun e => h (Real.sSup_of_not_bddAbove e)
  have hc : IsClosed s := isClosed_eq (scaledLaguerre d m).continuous continuous_const
  exact ⟨(roots36 d m _).mp (hc.csSup_mem he hb), fun x hx =>
    le_csSup hb ((roots36 d m x).mpr hx)⟩

theorem mult36 {k a b : ℕ} (hk : 0 < k) :
    ((k*a:ℕ):ℝ) / (↑(k*b:ℕ):ℝ) = (a:ℝ)/b := by
  push_cast
  exact mul_div_mul_left _ _ (by positivity)

theorem reduce36 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ (u:ℝ)/v = (a:ℝ)/b ∧
      ∀ d m : ℕ, 0 < d → 0 < m → (d:ℝ)/m = (a:ℝ)/b →
        ∃ k : ℕ, 0 < k ∧ d = k*u ∧ m = k*v := by
  let g := Nat.gcd a b
  let u := a / g
  let v := b / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hu : 0 < u := Nat.div_gcd_pos_of_pos_left b ha
  have hv : 0 < v := by simpa only [v,g,Nat.gcd_comm] using Nat.div_gcd_pos_of_pos_left a hb
  have hcop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg
  have he : (u:ℝ)/v = (a:ℝ)/b := by
    have ea : g*u = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
    have eb : g*v = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
    simpa only [ea,eb] using (mult36 (a:=u) (b:=v) hg).symm
  refine ⟨u,v,hu,hv,he,?_⟩
  intro d m hd hm hdm
  have eq : d*v = u*m := by
    have t := (div_eq_div_iff (by positivity : (m:ℝ) ≠ 0) (by positivity : (v:ℝ) ≠ 0)).mp (hdm.trans he.symm)
    exact_mod_cast t
  have dv : u ∣ d := hcop.dvd_of_dvd_mul_right (by rw [eq]; exact dvd_mul_right u m)
  obtain ⟨k,hk⟩ := dv
  refine ⟨k,?_,hk.trans (mul_comm _ _),?_⟩
  · by_contra! hh
    rw [hk,Nat.eq_zero_of_le_zero hh,mul_zero] at hd
    exact lt_irrefl _ hd
  · rw [hk,mul_assoc] at eq
    exact mul_left_cancel₀ hu.ne' eq.symm

theorem bound36 (z : ℝ) : 0 < mixedRootBound z := by
  unfold mixedRootBound
  positivity

theorem forward36 {B δ : ℝ} (hB : 0 < B) (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, |r - B| < ε → |B/r - 1| < δ := by
  have h : ContinuousAt (fun x => B / x) B := continuousAt_const.div continuousAt_id hB.ne'
  obtain ⟨e,he,hx⟩ := Metric.continuousAt_iff.mp h δ hd
  refine ⟨e,he,fun r hr => ?_⟩
  simpa only [Real.dist_eq,div_self hB.ne'] using hx (x:=r) (by rwa [Real.dist_eq])

theorem backward36 {B ε : ℝ} (hB : 0 < B) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, |B/r - 1| < δ → r ≠ 0 ∧ |r - B| < ε := by
  have h : ContinuousAt (fun x => B / x) 1 := continuousAt_const.div continuousAt_id one_ne_zero
  obtain ⟨d,hd,hx⟩ := Metric.continuousAt_iff.mp h ε he
  refine ⟨min 1 d,lt_min zero_lt_one hd,?_⟩
  intro r hr
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hr
  have hn : r ≠ 0 := by rintro rfl; simp at h1
  have hu : B / (B/r) = r := by field_simp
  exact ⟨hn,by simpa only [Real.dist_eq,div_one,hu] using hx (x:=B/r) (by rwa [Real.dist_eq])⟩

theorem solution : Audit.A2678.claim_36 ↔ Audit.A2678s36.claim_1 := by
  constructor
  · intro h a b ha hb δ hd
    obtain ⟨u,v,hu,hv,he,red⟩ := reduce36 ha hb
    obtain ⟨ε,hε,hf⟩ := forward36 (bound36 ((u:ℝ)/v)) hd
    obtain ⟨K,hK⟩ := h u v hu hv ε hε
    refine ⟨K*u,?_⟩
    intro d m hd' hdp hmp hm
    rw [hm,← he]
    obtain ⟨k,hk,ek,em⟩ := red d m hdp hmp hm
    subst d m
    have hle : K ≤ k := le_of_mul_le_mul_right hd' hu
    obtain ⟨r,hr,hr'⟩ := hK k hle hk
    rw [sup36 hr]
    exact hf r hr'
  · intro h a b ha hb ε he
    obtain ⟨δ,hδ,hb'⟩ := backward36 (bound36 ((a:ℝ)/b)) he
    obtain ⟨N,hN⟩ := h a b ha hb δ hδ
    refine ⟨N,?_⟩
    intro k hn hk
    have ee := mult36 (a:=a) (b:=b) hk
    have hh := hN (k*a) (k*b) (hn.trans (Nat.le_mul_of_pos_right k ha)) (by positivity) (by positivity) ee
    rw [ee] at hh
    obtain ⟨hnz,hr⟩ := hb' _ hh
    exact ⟨_,realize36 hnz,hr⟩

end Sub.S11256
