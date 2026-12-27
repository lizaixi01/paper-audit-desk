import Audit.A2678
import Audit.A2678s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9967

open MeasureTheory Filter
open Audit.A2678 Audit.A2678s17
open scoped ComplexConjugate

theorem recoverColumn (x y z : ℂ) (hz : z ≠ 0) :
    (x * star z / (Real.sqrt ‖z * star z‖ : ℂ)) *
      star (y * star z / (Real.sqrt ‖z * star z‖ : ℂ)) = x * star y := by
  have h : Real.sqrt ‖z * star z‖ = ‖z‖ := by
    rw [norm_mul, norm_star, Real.sqrt_mul_self (norm_nonneg _)]
  rw [h, star_div₀, star_mul, star_star, show star (‖z‖ : ℂ) = (‖z‖ : ℂ) from Complex.conj_ofReal _]
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)))]
  calc
    _ = x * star y * (z * star z) := by ring
    _ = _ := by rw [show z * star z = (‖z‖ : ℂ)^2 from Complex.mul_conj' z, pow_two]

theorem recoverOn {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (m : Ω → Fin n → Fin n → ℂ) (hm : ∀ i j, Measurable fun ω => m ω i j)
    (s : Finset (Fin n)) :
    ∃ w : Ω → Fin n → ℂ, Measurable w ∧
      ∀ ω (v : Fin n → ℂ), (∀ i j, m ω i j = v i * star (v j)) →
        ((∀ k ∈ s, v k = 0) → ∀ i, w ω i = 0) ∧
        ((∃ k ∈ s, v k ≠ 0) → ∀ i j, w ω i * star (w ω j) = v i * star (v j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => 0, measurable_const, ?_⟩
    simp
  | @insert k s _ ih =>
    obtain ⟨w, hw, hg⟩ := ih
    let b (ω : Ω) (i : Fin n) := m ω i k / (Real.sqrt ‖m ω k k‖ : ℂ)
    have hb : Measurable b := by
      apply Measurable.of_eval
      intro i
      exact (hm i k).div (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_sqrt.measurable.comp (hm k k).norm))
    let r := {ω | m ω k k = 0}
    have hr : MeasurableSet r := (hm k k) (measurableSet_singleton 0)
    refine ⟨r.piecewise w b, hw.piecewise hr hb, ?_⟩
    intro ω v h
    by_cases ha : v k = 0
    · have hω : ω ∈ r := by show m ω k k = 0; rw [h, ha, zero_mul]
      rw [Set.piecewise_eq_of_mem _ _ _ hω]
      constructor
      · intro ht
        exact (hg ω v h).1 (fun i hi => ht i (Finset.mem_insert_of_mem hi))
      · rintro ⟨l, hl, hne⟩
        rcases Finset.mem_insert.mp hl with he|he
        · exact (hne (he ▸ ha)).elim
        · exact (hg ω v h).2 ⟨l, he, hne⟩
    · have hω : ω ∉ r := by
        show m ω k k ≠ 0
        rw [h]
        exact mul_ne_zero ha (star_ne_zero.mpr ha)
      rw [Set.piecewise_eq_of_notMem _ _ _ hω]
      refine ⟨fun ht => (ha (ht k (Finset.mem_insert_self _ _))).elim, ?_⟩
      intro _ i j
      dsimp [b]
      rw [h, h, h]
      exact recoverColumn _ _ _ ha

theorem recoverAE {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (v : Ω → Fin n → ℂ)
    (hi : ∀ i j, Integrable (fun ω => v ω i * star (v ω j)) μ) :
    ∃ w : Ω → Fin n → ℂ, Measurable w ∧
        ∀ᵐ ω ∂μ, ∀ i j, w ω i * star (w ω j) = v ω i * star (v ω j) := by
  let m (ω : Ω) (i j : Fin n) :=
    (hi i j).aemeasurable.mk (fun t => v t i * star (v t j)) ω
  obtain ⟨w, hw, hx⟩ := recoverOn m
    (fun i j => (hi i j).aemeasurable.measurable_mk) Finset.univ
  refine ⟨w, hw, ?_⟩
  have h : ∀ᵐ ω ∂μ, ∀ i j, m ω i j = v ω i * star (v ω j) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => (hi i j).aemeasurable.ae_eq_mk.symm
  filter_upwards [h] with ω hω
  by_cases ha : ∃ k, v ω k ≠ 0
  · obtain ⟨k, hk⟩ := ha
    exact (hx ω (v ω) hω).2 ⟨k, Finset.mem_univ _, hk⟩
  · push Not at ha
    have hz := (hx ω (v ω) hω).1 (fun k _ => ha k)
    intro i j
    rw [hz, ha, zero_mul, zero_mul]

theorem solution : Audit.A2678.claim_17 ↔ Audit.A2678s17.claim_1 := by
  constructor
  · intro old n Ω inst μ prob A v hi hd
    obtain ⟨w,hw,h⟩ := recoverAE μ v hi
    have ht : ∀ i j, (fun ω => w ω i * star (w ω j)) =ᵐ[μ]
        (fun ω => v ω i * star (v ω j)) :=
      fun i j => h.mono (fun ω hω => hω i j)
    have hv : (fun ω => (A - outerProd (w ω)).det) =ᵐ[μ]
        (fun ω => (A - outerProd (v ω)).det) := by
      filter_upwards [h] with ω hω
      have he : outerProd (w ω) = outerProd (v ω) := Matrix.ext (fun i j => hω i j)
      rw [he]
    have he : expectedOuter μ w = expectedOuter μ v :=
      Matrix.ext fun i j => integral_congr_ae (ht i j)
    have hh : (∫ ω, (A - outerProd (w ω)).det ∂μ) =
        A.det - deriv (fun t : ℂ => (A + t • expectedOuter μ w).det) 0 :=
      old n A Ω μ w hw (fun i j => (hi i j).congr (ht i j).symm) (hd.congr hv.symm)
    rw [integral_congr_ae hv, he] at hh
    change _ = (A + (0 : ℂ) • expectedOuter μ v).det -
      deriv (fun t : ℂ => (A + t • expectedOuter μ v).det) 0
    rwa [zero_smul, add_zero]
  · intro new n A Ω inst μ prob v _ hi hd
    have hh := new n Ω μ A v hi hd
    change _ = (A + (0 : ℂ) • expectedOuter μ v).det -
      deriv (fun t : ℂ => (A + t • expectedOuter μ v).det) 0 at hh
    rw [zero_smul, add_zero] at hh
    exact hh

end Sub.S9967
