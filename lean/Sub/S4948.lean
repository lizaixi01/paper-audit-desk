import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Audit.A4888
import Audit.A4888s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4948

open MeasureTheory

theorem polynomial_on_ray {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (a x : Fin n → ℝ) :
    ∃ q : Polynomial ℝ, ∀ t : ℝ, MvPolynomial.eval (a + t • x) p = q.eval t := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c, fun t => by simp⟩
  | add p r hp hr =>
    obtain ⟨q, hq⟩ := hp
    obtain ⟨s, hs⟩ := hr
    exact ⟨q + s, fun t => by rw [map_add, hq, hs, Polynomial.eval_add]⟩
  | mul_X p i hp =>
    obtain ⟨q, hq⟩ := hp
    refine ⟨q * (Polynomial.C (a i) + Polynomial.X * Polynomial.C (x i)), fun t => ?_⟩
    rw [map_mul, hq, MvPolynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    rfl

theorem polynomial_zero_null {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p ≠ 0) :
    volume {x : Fin n → ℝ | MvPolynomial.eval x p = 0} = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, MvPolynomial.eval a p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun x => by rw [h, map_zero])
  have hmeas : MeasurableSet {z : (Fin n → ℝ) × ℝ | MvPolynomial.eval (a + z.2 • z.1) p ≠ 0} :=
    (isOpen_ne_fun ((MvPolynomial.continuous_eval p).comp
      (continuous_const.add (continuous_snd.smul continuous_fst))) continuous_const).measurableSet
  have hgood : ∀ᵐ t : ℝ ∂volume, ∀ᵐ x : Fin n → ℝ ∂volume,
      MvPolynomial.eval (a + t • x) p ≠ 0 := by
    apply (Measure.ae_ae_comm (p := fun x t => MvPolynomial.eval (a + t • x) p ≠ 0) hmeas).mp
    refine Filter.Eventually.of_forall fun x => ?_
    obtain ⟨q, hq⟩ := polynomial_on_ray p a x
    have hn : q ≠ 0 := by
      intro heq
      exact ha (by simpa [heq] using hq 0)
    filter_upwards [(Polynomial.finite_setOfPred_isRoot hn).countable.ae_notMem volume] with t ht
    rw [hq]
    exact ht
  obtain ⟨t, htx, ht⟩ := (hgood.and (Measure.ae_ne volume 0)).exists
  have hscaled := (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero ht)).ae htx
  have hshifted := (quasiMeasurePreserving_add_left volume (-a)).ae hscaled
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hshifted] with x hx
  simpa [smul_inv_smul₀ ht] using hx


open MeasureTheory

theorem halves {n : ℕ} {U : Set (Fin n → ℝ)} (hu : IsOpen U)
    (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) (b : ℝ)
    (hz : volume {x | f x = b} = 0)
    (he : volume (U ∩ {x | f x < b}) = volume (U ∩ {x | b < f x})) :
    volume (U ∩ {x | f x < b}) = volume U / 2 ∧
    volume (U ∩ {x | b < f x}) = volume U / 2 := by
  let X := U ∩ {x | f x < b}
  let Y := U ∩ {x | b < f x}
  have hd : Disjoint X Y :=
    Set.disjoint_left.mpr fun x hx hy => lt_asymm (show f x < b from hx.2) (show b < f x from hy.2)
  have hm : MeasurableSet Y := hu.measurableSet.inter
    (isOpen_lt continuous_const hf).measurableSet
  have ha : volume U = volume (X ∪ Y) := by
    apply measure_congr
    filter_upwards [show ∀ᵐ x ∂volume, f x ≠ b by simpa only [ae_iff, not_not] using hz] with x hx
    simp only [X, Y, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact or_iff_not_imp_left.mpr fun hn => ⟨h, hx.lt_or_gt.resolve_left (fun l => hn ⟨h,l⟩)⟩
    · exact fun h => h.elim And.left And.left
  change volume X = volume Y at he
  rw [measure_union hd hm, he, ← two_mul] at ha
  change volume X = volume U / 2 ∧ volume Y = volume U / 2
  rw [he, ha, mul_div_assoc, ENNReal.mul_div_cancel (by simp) (by simp)]
  exact ⟨rfl, rfl⟩


theorem solution : Audit.A4888.claim_6 ↔ Audit.A4888s6.claim_1 := by
  constructor
  · intro h n d _ hd U hu
    obtain ⟨p,hp,deg,he⟩ := h n d _ hd rfl U (fun i => (hu i).1) (fun i => (hu i).2)
    exact ⟨p,hp,deg,fun i => halves (hu i).1 (fun x => MvPolynomial.eval x p)
      (MvPolynomial.continuous_eval p) 0 (polynomial_zero_null p hp) (he i)⟩
  · intro h n d M hd hm
    subst M
    intro U ho hv
    by_cases hn : 0 < n
    · obtain ⟨p,hp,deg,he⟩ := h n d hn hd U (fun i => ⟨ho i,hv i⟩)
      exact ⟨p,hp,deg,fun i => (he i).1.trans (he i).2.symm⟩
    · have hz : n = 0 := Nat.eq_zero_of_not_pos hn
      subst n
      refine ⟨1,one_ne_zero,by simp,?_⟩
      intro i
      have := i.isLt
      simp at this

end Sub.S4948
