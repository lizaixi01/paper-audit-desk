import Audit.A5435
import Audit.A5435s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5473

open MeasureTheory

theorem zeroSet_null {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (h : p ≠ 0) :
    volume {x : Fin n → ℝ | MvPolynomial.eval x p = 0} = 0 := by
  obtain ⟨q, hq⟩ : ∃ q : Fin n → ℝ, MvPolynomial.eval q p ≠ 0 := by
    by_contra h0
    apply h
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    by_contra hx
    exact h0 ⟨x, hx⟩
  have hr_eval : ∀ (x : Fin n → ℝ) (t : ℝ) (f : MvPolynomial (Fin n) ℝ),
      Polynomial.eval t
        (MvPolynomial.eval₂ Polynomial.C
          (fun i => Polynomial.C (q i) + Polynomial.C (x i) * Polynomial.X) f) =
        MvPolynomial.eval (q + t • x) f := by
    intro x t f
    induction f using MvPolynomial.induction_on
    · simp
    · rename_i f₁ f₂ h₁ h₂
      simp [MvPolynomial.eval₂_add,h₁, h₂]
    · rename_i f₁ i h₁
      simp [MvPolynomial.eval₂_mul, h₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm (x i) t]
  have hmultiset_null : ∀ m : Multiset ℝ, volume {t : ℝ | t ∈ m} = 0 := by
    intro m
    refine Multiset.induction_on m ?_ ?_
    · simp
    · intro a s hs
      have hEq : {t : ℝ | t ∈ Multiset.cons a s} = {a} ∪ {t : ℝ | t ∈ s} := by
        ext t
        simp
      rw [hEq]
      exact measure_union_null (measure_singleton a) hs
  have hslice_null : ∀ x : Fin n → ℝ,
      volume {t : ℝ | MvPolynomial.eval (q + t • x) p = 0} = 0 := by
    intro x
    let r : Polynomial ℝ :=
      MvPolynomial.eval₂ Polynomial.C
        (fun i => Polynomial.C (q i) + Polynomial.C (x i) * Polynomial.X) p
    have hr_ne : r ≠ 0 := by
      intro hr0
      apply hq
      have h0 := hr_eval x 0 p
      change Polynomial.eval 0 r = MvPolynomial.eval (q + (0 : ℝ) • x) p at h0
      rw [hr0, Polynomial.eval_zero, zero_smul, add_zero] at h0
      exact h0.symm
    refine measure_mono_null (fun t ht => ?_) (hmultiset_null r.roots)
    have hrt : Polynomial.eval t r = 0 := by
      dsimp only [r]
      rw [hr_eval x t p]
      exact ht
    exact (Polynomial.mem_roots hr_ne).2 hrt
  let g : ℝ × (Fin n → ℝ) → ℝ := fun y => MvPolynomial.eval (q + y.1 • y.2) p
  have hcont_g : Continuous g :=
    (MvPolynomial.continuous_eval p).comp (continuous_const.add (continuous_fst.smul continuous_snd))
  let S : Set (ℝ × (Fin n → ℝ)) := g ⁻¹' {0}
  have hS : MeasurableSet S := (isClosed_singleton.preimage hcont_g).measurableSet
  have hprod_zero :
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) S = 0 := by
    rw [Measure.prod_apply_symm hS]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    refine Filter.Eventually.of_forall fun x => ?_
    refine (congrArg (fun s : Set ℝ => volume s) ?_).trans (hslice_null x)
    ext t
    simp [S, g]
  have hae_prod :
      ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))), z ∉ S := by
    rw [ae_iff]
    simpa using hprod_zero
  have hae_t :
      ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), (t, x) ∉ S :=
    Measure.ae_ae_of_ae_prod hae_prod
  have hae_ne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by
    rw [ae_iff]
    simp
  obtain ⟨t, ht_ae, ht_ne⟩ := (hae_t.and hae_ne).exists
  let Z : Set (Fin n → ℝ) := {x | MvPolynomial.eval x p = 0}
  let A : Set (Fin n → ℝ) := {x | MvPolynomial.eval (q + t • x) p = 0}
  have ht_null : volume A = 0 := by
    rw [ae_iff] at ht_ae
    simpa [A, S, g] using ht_ae
  let f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := t • LinearMap.id
  have hEq : (q + ·) ⁻¹' Z = f '' A := by
    ext y
    constructor
    · intro hy
      refine ⟨t⁻¹ • y, ?_, ?_⟩
      · simpa [A, Z, smul_inv_smul₀ ht_ne] using hy
      · exact smul_inv_smul₀ ht_ne y
    · rintro ⟨x, hx, rfl⟩
      simpa [f, Z, A] using hx
  have htrans : volume ((q + ·) ⁻¹' Z) = volume Z := by
    simp
  change volume Z = 0
  rw [← htrans, hEq, Measure.addHaar_image_linearMap, ht_null, mul_zero]

open Audit.A5435s5

open scoped ENNReal RealInnerProductSpace Classical
open Set

theorem bisect_bridge {n : ℕ} (U : Set (Space n)) (hu : IsOpen U)
    (p : (Fin n → ℝ) → ℝ) (hp : Continuous p)
    (hz : volume {x | p x = 0} = 0) :
    Bisects (fun x => p (WithLp.ofLp x)) U ↔
      volume ((WithLp.toLp 2 ⁻¹' U) ∩ {x | p x < 0}) =
      volume ((WithLp.toLp 2 ⁻¹' U) ∩ {x | p x > 0}) := by
  let V := WithLp.toLp 2 ⁻¹' U
  let A := V ∩ {x | p x < 0}
  let B := V ∩ {x | p x > 0}
  have m (S : Set (Space n)) : volume (WithLp.toLp 2 ⁻¹' S) = volume S :=
    (PiLp.volume_preserving_toLp (Fin n)).measure_preimage_emb
      (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).symm.toMeasurableEquiv.measurableEmbedding S
  have hV : IsOpen V := hu.preimage (PiLp.continuous_toLp 2 _)
  have hB : MeasurableSet B := (hV.inter (isOpen_lt continuous_const hp)).measurableSet
  have hD : Disjoint A B := Set.disjoint_left.mpr (fun x hx hy => lt_asymm (show p x < 0 from hx.2) hy.2)
  have hs : A ∪ B = V \ {x | p x = 0} := by
    ext x
    simp only [A,B,Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff,Set.mem_ofPred_eq,
      ← and_or_left,ne_iff_lt_or_gt,gt_iff_lt]
  have hU : volume A + volume B = volume V := by
    rw [← measure_union hD hB,hs,measure_sdiff_null hz]
  unfold Bisects
  rw [← m (U ∩ _),← m (U ∩ _),← m U]
  change (volume A = volume V / 2 ∧ volume B = volume V / 2) ↔ volume A = volume B
  refine ⟨fun h => h.1.trans h.2.symm, fun h => ?_⟩
  rw [← hU, h, ENNReal.add_div, ENNReal.add_halves]
  exact ⟨rfl,rfl⟩

theorem openOf {n : ℕ} (V : Set (Fin n → ℝ)) (hv : IsOpen V) :
    IsOpen ((@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' V) := hv.preimage (PiLp.continuous_ofLp 2 _)

theorem vof {n : ℕ} (V : Set (Fin n → ℝ)) :
    volume ((@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' V) = volume V :=
  (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage_emb
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).toMeasurableEquiv.measurableEmbedding V

theorem vto {n : ℕ} (U : Set (Space n)) :
    volume (WithLp.toLp 2 ⁻¹' U) = volume U :=
  (PiLp.volume_preserving_toLp (Fin n)).measure_preimage_emb
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).symm.toMeasurableEquiv.measurableEmbedding U

theorem lin_zero {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (ha : a ≠ 0) :
    volume {x : Fin n → ℝ | (∑ j, a j * x j) - b = 0} = 0 := by
  let p : MvPolynomial (Fin n) ℝ :=
    (∑ j, MvPolynomial.C (a j) * MvPolynomial.X j) - MvPolynomial.C b
  have he (x : Fin n → ℝ) : MvPolynomial.eval x p = (∑ j, a j * x j) - b := by
    simp [p]
  have hp : p ≠ 0 := by
    intro h
    have zero (x) := (he x).symm.trans (show MvPolynomial.eval x p = 0 by rw [h,map_zero])
    have hb := zero 0
    simp at hb
    apply ha
    funext j
    have q := zero (fun i => if i = j then 1 else 0)
    simpa [hb] using q
  simpa only [he] using zeroSet_null p hp

theorem lin_iff {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (ha : a ≠ 0) (U : Set (Space n))
    (hu : IsOpen U) :
    Bisects (fun x => inner ℝ (WithLp.toLp 2 a) x - b) U ↔
      volume ((WithLp.toLp 2 ⁻¹' U) ∩ {x | ∑ j, a j * x j < b}) =
      volume ((WithLp.toLp 2 ⁻¹' U) ∩ {x | ∑ j, a j * x j > b}) := by
  have z := bisect_bridge U hu (fun x => (∑ j, a j * x j) - b)
    (by fun_prop) (lin_zero a b ha)
  simpa only [PiLp.inner_apply,Real.inner_apply,WithLp.ofLp_toLp,sub_neg,sub_pos,gt_iff_lt] using z

theorem solution : Audit.A5435.claim_5 ↔ Audit.A5435s5.claim_1 := by
  constructor
  · intro h n hn U hU
    obtain ⟨a,b,ha,t⟩ := h n hn (fun i => WithLp.toLp 2 ⁻¹' U i)
      (fun i => (hU i).1.preimage (PiLp.continuous_toLp 2 _))
      (fun i => (vto (U i)).trans_lt (hU i).2)
    have hne : WithLp.toLp 2 a ≠ 0 := by
      intro he
      exact ha (congrArg WithLp.ofLp he)
    exact ⟨WithLp.toLp 2 a,b,hne,fun i => (lin_iff a b ha (U i) (hU i).1).mpr (t i)⟩
  · intro h n hn U ho hf
    obtain ⟨a,b,ha,t⟩ := h n hn (fun i => WithLp.ofLp ⁻¹' U i)
      (fun i => ⟨openOf (U i) (ho i),(vof (U i)).trans_lt (hf i)⟩)
    have hne : a.ofLp ≠ 0 := by
      intro he
      exact ha (congrArg (WithLp.toLp 2) he)
    exact ⟨a.ofLp,b,hne,fun i => (lin_iff a.ofLp b hne _ (openOf _ (ho i))).mp (t i)⟩

end Sub.S5473
